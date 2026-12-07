import os
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import review_capacity as capacity

WORKFLOW = 'maintenance-triage'
MIDNIGHT = datetime(2026, 12, 3, tzinfo=timezone.utc)
NOW = MIDNIGHT + timedelta(hours=6)
ENV = {'HAS_KEY': 'true', 'GITHUB_SHA': 'head', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
       'GITHUB_ACTOR': 'maokami-pl-textbook[bot]', 'GITHUB_RUN_ID': '999', 'GITHUB_RUN_ATTEMPT': '1'}


def historical_run(run_id, *, created=MIDNIGHT, event='schedule', actor='maintainer',
                   conclusion='success', attempts=1):
    return {'id': run_id, 'event': event, 'actor': {'login': actor}, 'conclusion': conclusion,
            'created_at': created.isoformat(), 'updated_at': NOW.isoformat(), 'status': 'completed',
            'head_sha': 'previous', 'run_attempt': attempts}


def agent(start=MIDNIGHT, conclusion='success'):
    return {'name': 'agent', 'steps': [{'name': 'Execute Claude Code CLI', 'conclusion': conclusion,
                                         'started_at': start.isoformat() if start else None}]}


class TriageCapacityTests(unittest.TestCase):
    def history(self, runs, jobs, attempt_metadata=None):
        def api(path):
            if '/workflows/' in path:
                return {'workflow_runs': runs}
            if path.endswith('/actions/runs/999'):
                return {'created_at': MIDNIGHT.isoformat()}
            parts = path.split('/')
            run_attempt = (int(parts[5]), int(parts[7].split('?')[0]))
            if '/jobs?' in path:
                return {'jobs': jobs[run_attempt]}
            return attempt_metadata[run_attempt]
        return patch.object(capacity, 'api', side_effect=api)

    def hold(self, **env):
        return capacity.hold_reason(WORKFLOW, ENV | env, NOW)

    def test_twelfth_ai_execution_is_admitted_and_thirteenth_automatic_is_held(self):
        runs = [historical_run(i, event='workflow_dispatch', actor=ENV['GITHUB_ACTOR']) for i in range(1, 13)]
        jobs = {(i, 1): [agent()] for i in range(1, 13)}
        with self.history(runs[:11], jobs):
            self.assertIsNone(self.hold())
        with self.history(runs, jobs):
            self.assertIn('12', self.hold() or '')
            self.assertIn('12', self.hold(GITHUB_ACTOR='maintainer', GITHUB_EVENT_NAME='issues') or '')
            self.assertIsNone(self.hold(GITHUB_ACTOR='maintainer'))

    def test_daily_limit_is_scoped_to_the_workflow(self):
        runs = {
            'korean-translation': [historical_run(i) for i in range(1, 6)],
            'reader-feedback': [historical_run(i) for i in range(6, 12)],
            WORKFLOW: [historical_run(i) for i in range(12, 24)],
        }

        def api(path):
            if '/workflows/' in path:
                workflow_file = path.split('/')[5]
                return {'workflow_runs': runs[workflow_file.removesuffix('.lock.yml')]}
            return {'jobs': [agent()]}

        with patch.object(capacity, 'api', side_effect=api) as read:
            self.assertIsNone(capacity.hold_reason('korean-translation', ENV, NOW))
            for workflow, limit in (('reader-feedback', 6), (WORKFLOW, 12)):
                with self.subTest(workflow=workflow):
                    self.assertIn(f'limit ({limit})', capacity.hold_reason(workflow, ENV, NOW) or '')
            runs['korean-translation'].append(historical_run(24))
            self.assertIn('limit (6)', capacity.hold_reason('korean-translation', ENV, NOW) or '')
            read.reset_mock()
            manual = ENV | {'GITHUB_ACTOR': 'maintainer'}
            for workflow in runs:
                self.assertIsNone(capacity.hold_reason(workflow, manual, NOW))
            read.assert_not_called()

    def test_only_automatic_attempts_that_reach_ai_count(self):
        runs = [historical_run(i) for i in range(1, 12)]
        jobs = {(i, 1): [agent()] for i in range(1, 12)}
        runs += [historical_run(12, event='workflow_dispatch'), historical_run(13),
                 historical_run(14), historical_run(15, conclusion='failure')]
        jobs.update({(12, 1): [agent()], (13, 1): [{'name': 'pre_activation', 'steps': []}],
                     (14, 1): [agent(conclusion='skipped')], (15, 1): [agent(None, None)]})
        with self.history(runs, jobs):
            self.assertIsNone(self.hold())
        # A failed model step still spent an execution, even on another SHA.
        jobs[(15, 1)] = [agent(conclusion='failure')]
        with self.history(runs, jobs):
            self.assertIn('12', self.hold() or '')

    def test_uses_agent_start_at_utc_midnight_even_when_run_started_yesterday(self):
        yesterday = MIDNIGHT - timedelta(seconds=1)
        runs = [historical_run(i, created=yesterday) for i in range(1, 13)]
        jobs = {(i, 1): [agent(yesterday)] for i in range(1, 13)}
        with self.history(runs, jobs):
            self.assertIsNone(self.hold())
            east = timezone(timedelta(hours=9))
            self.assertIsNone(capacity.hold_reason(WORKFLOW, ENV, NOW.astimezone(east)))
        # This offset timestamp is exactly 00:00 UTC.
        boundary = MIDNIGHT.astimezone(timezone(timedelta(hours=9)))
        with self.history(runs, {key: [agent(boundary)] for key in jobs}):
            self.assertIn('12', self.hold() or '')
            west = timezone(-timedelta(hours=8))
            self.assertIn('12', capacity.hold_reason(WORKFLOW, ENV, NOW.astimezone(west)) or '')

    def test_retry_keeps_first_attempt_and_excludes_human_retry(self):
        runs = [historical_run(i) for i in range(1, 11)]
        runs += [historical_run(11, attempts=2), historical_run(12, attempts=2)]
        jobs = {(i, 1): [agent()] for i in range(1, 12)}
        jobs[(11, 2)] = [agent()]
        jobs[(12, 2)] = [agent()]
        meta = {(11, 2): {'triggering_actor': {'login': 'maintainer'}, 'updated_at': NOW.isoformat()},
                (12, 2): {'triggering_actor': {'login': 'app[bot]'}, 'updated_at': NOW.isoformat()}}
        jobs[(12, 1)] = []
        with self.history(runs[:-1], jobs, meta):
            self.assertIsNone(self.hold(), '11 automatic starts plus a human retry fit within the cap')
        with self.history(runs, jobs, meta):
            self.assertIn('12', self.hold() or '')
            self.assertIsNone(self.hold(GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='maintainer'))

    def test_cap_lookup_failure_falls_back_and_manual_mode_and_key_win(self):
        error = subprocess.CalledProcessError(1, ['gh', 'api'])
        with patch.object(capacity, 'recent_failure_hold', return_value=None), patch.object(
                capacity, 'api', side_effect=error) as api:
            self.assertIn('unavailable', self.hold() or '')
            api.reset_mock()
            self.assertIn('off', self.hold(TEXTBOOK_AI_MODE='off') or '')
            self.assertIn('credential', self.hold(HAS_KEY='false') or '')
            self.assertIsNone(capacity.hold_reason('reader-correction', ENV, NOW))
            api.assert_not_called()

    def test_manual_mode_admits_people_and_holds_automatic_events(self):
        with patch.object(capacity, 'api', side_effect=AssertionError('no history for a person')):
            for workflow in ('reader-feedback', 'korean-translation', 'maintenance-triage', 'reader-correction'):
                with self.subTest(workflow=workflow):
                    person = ENV | {'TEXTBOOK_AI_MODE': 'manual', 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                                    'GITHUB_ACTOR': 'Maokami'}
                    self.assertIsNone(capacity.hold_reason(workflow, person, NOW))
                    rerun = person | {'GITHUB_EVENT_NAME': 'schedule', 'GITHUB_RUN_ATTEMPT': '2',
                                      'GITHUB_TRIGGERING_ACTOR': 'Maokami'}
                    self.assertIsNone(capacity.hold_reason(workflow, rerun, NOW))
                    for automatic in ({'GITHUB_EVENT_NAME': 'schedule'},
                                      {'GITHUB_EVENT_NAME': 'issues'},
                                      {'GITHUB_EVENT_NAME': 'workflow_dispatch',
                                       'GITHUB_ACTOR': 'maokami-pl-textbook[bot]'},
                                      {'GITHUB_EVENT_NAME': 'schedule', 'GITHUB_RUN_ATTEMPT': '2',
                                       'GITHUB_TRIGGERING_ACTOR': 'github-actions[bot]'}):
                        self.assertIn('manual', capacity.hold_reason(workflow, person | automatic, NOW) or '')
            self.assertIsNone(capacity.hold_reason('pr-revision', ENV | {'TEXTBOOK_AI_MODE': 'manual',
                                                                       'GITHUB_EVENT_NAME': 'issue_comment'}, NOW))
            for mode in ('off', 'paused'):
                self.assertIn(mode, capacity.hold_reason('reader-feedback', ENV | {'TEXTBOOK_AI_MODE': mode,
                                                                                  'GITHUB_ACTOR': 'Maokami'}, NOW))

    def test_failure_hold_precedes_daily_limit(self):
        run = historical_run(1, conclusion='failure') | {'head_sha': 'head', 'html_url': 'failed-run'}
        with self.history([run], {}), patch.object(capacity, 'infra_start_failure', return_value=False):
            self.assertIn('failed-run', self.hold() or '')

    def test_automatic_retry_reads_prior_attempt_but_not_the_current_one(self):
        runs = [historical_run(i) for i in range(1, 12)]
        runs.append(historical_run(999, attempts=2) | {'status': 'in_progress'})
        jobs = {(i, 1): [agent()] for i in range(1, 12)} | {(999, 1): [agent()]}
        with self.history(runs, jobs):
            self.assertIn('12', self.hold(GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='app[bot]') or '')

    def test_history_pages_search_today_and_yesterday_for_cross_midnight_reruns(self):
        runs = [historical_run(i) | {'status': 'pending'} for i in range(100)]
        old = MIDNIGHT - timedelta(days=1)
        yesterday = '2026-12-02T23:59:59Z'
        repeated = historical_run(101, created=old, attempts=2)
        runs[-1] = repeated
        finished = [repeated,
                    historical_run(102, created=old) | {'updated_at': yesterday}]
        def api(path):
            if 'per_page=50&page=1' in path:
                return {'workflow_runs': []}
            if '/workflows/' in path:
                query = parse_qs(urlsplit(path).query)
                self.assertEqual(set(query), {'per_page', 'page'})
            if 'per_page=100&page=1' in path:
                return {'workflow_runs': runs}
            if 'per_page=100&page=2' in path:
                return {'workflow_runs': finished}
            if '/101/attempts/1/jobs?' in path:
                return {'jobs': []}
            if path.endswith('/101/attempts/2'):
                return {'triggering_actor': {'login': 'app[bot]'}}
            if '/101/attempts/2/jobs?' in path:
                job = agent()
                job['steps'][0]['started_at'] = '2026-12-03T00:00:00Z'
                return {'jobs': [job]}
            self.fail(f'Unexpected history request {path}')
        with patch.object(capacity, 'api', side_effect=api):
            with patch.dict(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {WORKFLOW: 2}):
                self.assertIsNone(self.hold())
            with patch.dict(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {WORKFLOW: 1}):
                self.assertIn('limit (1)', self.hold() or '')

    def test_history_stops_after_the_lookup_window(self):
        old = MIDNIGHT - timedelta(days=1, seconds=1)
        runs = [historical_run(i, created=old) for i in range(100)]
        with patch.object(capacity, 'api', side_effect=[
                {'workflow_runs': []}, {'workflow_runs': runs}, {'workflow_runs': []}]) as read:
            self.assertIsNone(self.hold())
            self.assertEqual(read.call_count, 2)

    def test_stops_after_32_history_requests_even_if_no_agent_runs(self):
        def api(path):
            if '/workflows/' in path:
                return {'workflow_runs': [historical_run(i) for i in range(40)]}
            return {'jobs': []}
        with patch.object(capacity, 'api', side_effect=api) as read:
            self.assertIn('unavailable', self.hold() or '')
            self.assertEqual(read.call_count, 32)

    def test_unfiltered_history_has_no_search_result_cap(self):
        with patch.object(capacity, 'recent_failure_hold', return_value=None), patch.object(
                capacity, 'api', return_value={'workflow_runs': [], 'total_count': 1000}):
            self.assertIsNone(self.hold())

    def test_old_automatic_retry_holds_while_human_retry_is_exempt(self):
        def api(path):
            if '/workflows/' in path:
                return {'workflow_runs': []}
            self.assertTrue(path.endswith('/actions/runs/999'), path)
            return {'created_at': '2026-12-01T23:59:59Z'}
        with patch.object(capacity, 'api', side_effect=api):
            self.assertIn('history window', self.hold(
                GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='app[bot]') or '')
            self.assertIsNone(self.hold(GITHUB_RUN_ATTEMPT='2', GITHUB_TRIGGERING_ACTOR='maintainer'))

    def test_completed_check_suites_skip_only_proven_non_agent_runs(self):
        runs = [historical_run(i) | {'check_suite_node_id': str(i)} for i in range(1, 6)]
        def api(path, payload=None):
            if '/workflows/' in path:
                return {'workflow_runs': runs}
            if path == 'graphql':
                self.assertEqual(payload['variables']['ids'], ['1', '2', '3', '4', '5'])
                suites = [{'id': '1', 'status': 'COMPLETED', 'checkRuns': {'nodes': []}},
                          {'id': '2', 'status': 'COMPLETED', 'checkRuns': {'nodes': [{'conclusion': 'SKIPPED'}]}},
                          {'id': '3', 'status': 'IN_PROGRESS'}, None,
                          {'id': '5', 'status': 'COMPLETED', 'checkRuns': {'nodes': [{'conclusion': 'CANCELLED'}]}}]
                return {'data': {'nodes': suites}}
            self.assertIn(int(path.split('/')[5]), [3, 4, 5])
            return {'jobs': [agent(conclusion='cancelled')]}
        with patch.object(capacity, 'api', side_effect=api) as read:
            with patch.dict(capacity.DAILY_AUTOMATIC_RUN_LIMITS, {WORKFLOW: 3}):
                self.assertIn('limit (3)', self.hold() or '')
            self.assertEqual(read.call_count, 6)

    def test_partial_check_suite_response_does_not_admit_review(self):
        run = historical_run(1) | {'check_suite_node_id': 'suite'}
        with patch.object(capacity, 'api', side_effect=[
                {'workflow_runs': [run]}, {'workflow_runs': [run]},
                {'data': {'nodes': [None]}, 'errors': [{'message': 'partial failure'}]}]):
            self.assertIn('unavailable', self.hold() or '')

    def test_guard_writes_false_and_summary_in_the_workflow_entry_point(self):
        runs = [historical_run(i) for i in range(1, 13)]
        jobs = {(i, 1): [agent()] for i in range(1, 13)}
        with TemporaryDirectory() as tmp:
            output, summary = Path(tmp, 'output'), Path(tmp, 'summary')
            log = StringIO()
            with self.history(runs, jobs), patch.dict(os.environ, ENV | {
                    'GITHUB_OUTPUT': str(output), 'GITHUB_STEP_SUMMARY': str(summary)}), patch.object(
                        capacity, 'datetime', wraps=datetime) as clock, patch.object(
                            sys, 'argv', ['review_capacity.py', WORKFLOW]), redirect_stdout(log):
                clock.now.return_value = NOW
                capacity.main()
            self.assertEqual(output.read_text(), 'ready=false\n')
            self.assertIn('daily automatic run limit (12)', summary.read_text())
            self.assertIn('daily automatic run limit (12)', log.getvalue())
