from datetime import datetime, timedelta, timezone
from itertools import product
from pathlib import Path
import sys
import json
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import feedback_actions as actions
import reader_feedback as reader
import review_capacity as capacity


class RecoveryTests(unittest.TestCase):
    def test_graphql_errors_survive_gh_nonzero_exit(self):
        errors = [{'type': 'FORBIDDEN', 'message': 'Resource not accessible by integration'}]
        failure = actions.subprocess.CalledProcessError(1, ['gh', 'api'], output=json.dumps({'errors': errors}))
        with patch.object(actions, 'api', side_effect=failure):
            with self.assertRaises(actions.GraphQLError) as caught:
                actions.graphql('mutation', {})
            self.assertEqual(caught.exception.errors, errors)

    def test_forbidden_update_adds_one_reply_per_transition(self):
        post = {'id': 'old', 'body': 'marker\nold state', 'author': {'login': 'github-actions', '__typename': 'Bot'}}
        denied = actions.GraphQLError([{'type': 'FORBIDDEN', 'message': 'denied'}])
        body = 'marker\nPublished\n게시 리비전 [abc](commit/abc)'
        with patch.object(actions, 'discussion_comments', return_value=[post]) as posts, \
                patch.object(actions, 'api', return_value={'node_id': 'thread'}), \
                patch.object(actions, 'graphql', side_effect=[denied, {}]) as graphql:
            actions.notify_discussion('1', '', 'marker', body)
            self.assertIn('addDiscussionComment', graphql.call_args.args[0])
            reply = post | {'id': 'new', 'body': graphql.call_args.args[1]['body']}
            posts.return_value = [post, reply]
            graphql.reset_mock()
            actions.notify_discussion('1', '', 'marker', body.replace('abc', 'def'))
            graphql.assert_not_called()
            # A new phase (including reopening) must not be suppressed by an old notice.
            posts.return_value = [post, reply | {'body': 'marker\n변경안이 닫혔습니다.'}]
            graphql.side_effect = [denied, {}]
            actions.notify_discussion('1', '', 'marker', 'marker\nold state')
            self.assertEqual(graphql.call_args_list[0].args[1]['id'], 'new')
            self.assertIn('addDiscussionComment', graphql.call_args.args[0])

    def test_non_permission_graphql_failure_does_not_post_a_reply(self):
        post = {'id': 'old', 'body': 'marker\nold', 'author': {'login': 'github-actions', '__typename': 'Bot'}}
        with patch.object(actions, 'discussion_comments', return_value=[post]), \
                patch.object(actions, 'graphql', side_effect=actions.GraphQLError([{'type': 'RATE_LIMITED'}])) as graphql:
            with self.assertRaises(actions.GraphQLError):
                actions.notify_discussion('1', '', 'marker', 'marker\nnew')
            self.assertEqual(graphql.call_count, 1)

    def test_replayed_merge_event_cannot_downgrade_publication(self):
        post = {'id': 'published', 'body': 'marker\n게시 리비전 [abc](commit/abc)',
                'author': {'login': 'github-actions', '__typename': 'Bot'}}
        with patch.object(actions, 'discussion_comments', return_value=[post]), patch.object(actions, 'graphql') as graphql:
            actions.notify_discussion('1', '', 'marker', 'marker\n관리자가 승인했습니다. 교재 게시를 기다립니다.')
            graphql.assert_not_called()

    def test_missing_key_and_manual_mode_never_probe_or_buy_capacity(self):
        now = datetime.now(timezone.utc)
        with patch.object(capacity, 'api') as api:
            self.assertTrue(capacity.hold_reason('reader-feedback', {}, now))
            self.assertTrue(capacity.hold_reason('reader-feedback', {'HAS_KEY': 'true', 'TEXTBOOK_AI_MODE': 'manual'}, now))
            api.assert_not_called()

    def test_failure_holds_automatic_retries_and_human_dispatch_can_resume(self):
        now = datetime.now(timezone.utc)
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'a' * 40, 'GITHUB_EVENT_NAME': 'workflow_dispatch'}
        with patch.object(capacity, 'api', return_value={'workflow_runs': [{'html_url': 'run-1', 'conclusion': 'failure', 'id': 1, 'created_at': now.isoformat(), 'head_sha': env['GITHUB_SHA']}]}) as api, patch.object(capacity, 'infra_start_failure', return_value=False, create=True):
            self.assertIn('run-1', capacity.hold_reason('reader-feedback', env | {'GITHUB_ACTOR': 'github-actions[bot]'}, now))
            self.assertNotIn('head_sha=', api.call_args.args[0])
            self.assertIsNone(capacity.hold_reason('reader-feedback', env | {'GITHUB_ACTOR': 'maintainer'}, now))
            self.assertEqual(api.call_count, 1)

    def test_only_recent_model_failure_at_the_same_revision_holds(self):
        now = datetime(2026, 12, 2, 18, tzinfo=timezone.utc)
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'head'}
        for same, hours, failure, startup in product((True, False), (23, 24, 25), (True, False), (True, False)):
            run = {'id': 46928217536, 'head_sha': 'head' if same else 'other', 'html_url': 'run',
                   'created_at': (now - timedelta(hours=hours)).isoformat(),
                   'updated_at': now.isoformat(), 'event': 'schedule', 'actor': {'login': 'maintainer'},
                   'status': 'completed', 'run_attempt': 1,
                   'conclusion': 'failure' if failure else 'success'}
            def api(path, run=run):
                return {'jobs': []} if '/jobs?' in path else {'workflow_runs': [run]}
            with self.subTest(run=run, startup=startup), patch.object(capacity, 'api', side_effect=api), patch.object(
                    capacity, 'infra_start_failure', return_value=startup):
                self.assertEqual(bool(capacity.hold_reason('reader-feedback', env, now)), same and hours <= 24 and failure and not startup)

    def test_actions_api_failure_falls_back_without_model_activation(self):
        env = {'HAS_KEY': 'true', 'GITHUB_SHA': 'a'*40}
        with patch.object(capacity, 'api', side_effect=capacity.subprocess.CalledProcessError(1, 'gh')):
            self.assertIn('unavailable', capacity.hold_reason('reader-feedback', env, datetime.now(timezone.utc)))

    def test_manual_summary_preserves_input_after_api_outage(self):
        item = {'kind': 'issue', 'number': 12, 'url': 'issue-12', 'key': 'a'*64}
        with patch.object(capacity, 'collect', return_value=[item]):
            self.assertIn('[issue #12](issue-12)', capacity.manual_queue('reader-feedback'))
        with patch.object(capacity, 'collect', side_effect=capacity.subprocess.CalledProcessError(1, 'gh')):
            self.assertIn('Open corrections on GitHub', capacity.manual_queue('reader-feedback'))

    def test_same_record_for_human_and_agent(self):
        pr = {'user': {'login': 'editor'}, 'labels': [{'name': reader.LABEL}], 'author_association': 'COLLABORATOR',
              'head': {'repo': {'full_name': reader.REPO}}, 'body': '<!-- reader-feedback: ' + 'f'*64 + ' -->'}
        with patch.object(reader, 'proposal_records', return_value=[{'key': 'f'*64}]):
            self.assertEqual(reader.pending([{'key': 'f'*64}], [pr]), [])
        fork = pr | {'head': {'repo': {'full_name': 'reader/fork'}}}
        self.assertFalse(reader.trusted_proposal(fork))
        self.assertTrue(reader.trusted_proposal(fork | {'merged_at': 'today'}))

    def test_no_change_is_distinct_from_published_manuscript(self):
        pr = {'number': 42, 'html_url': 'pr-42', 'merged_at': 'today'}
        for disposition in ('needs-discussion', 'no-change'):
            self.assertNotIn('교재에 반영되었습니다', actions.notification(pr, True, {'disposition': disposition}, 'a'*40))
        body = actions.notification(pr, True, {'disposition': 'change', 'target': 'chapter-01/#ch01-s4'}, 'b'*40)
        self.assertIn('chapter-01/#ch01-s4', body)
        self.assertIn('/commit/'+'b'*40, body)
        self.assertNotIn('Merge', body)

    def test_graphql_bot_comment_is_updated_in_place(self):
        pr = {'number': 24, 'html_url': 'pr-24', 'state': 'open', 'user': {'login': 'github-actions[bot]'}, 'body': '<!-- reader-source: discussion:1 -->'}
        old = {'id': 'comment', 'author': {'login': 'github-actions', '__typename': 'Bot'}, 'body': '<!-- reader-proposal: 24 -->'}
        with patch.object(actions, 'proposal_records', return_value=[]), patch.object(actions, 'discussion_comments',
                return_value=[old]), patch.object(actions, 'graphql') as graphql:
            actions.notify(pr)
            self.assertIn('updateDiscussionComment', graphql.call_args.args[0])
            self.assertEqual(graphql.call_args.args[1]['id'], 'comment')

    def test_approved_comment_gets_a_reply_on_the_original_thread(self):
        source = 'https://github.com/' + reader.REPO + '/discussions/1#discussioncomment-123'
        with patch.object(actions, 'discussion_comments', return_value=[{'id': 'root', 'url': source}]), \
                patch.object(actions, 'api', return_value={'node_id': 'thread'}), patch.object(actions, 'graphql') as graphql:
            actions.notify_discussion('1', source, 'marker', 'decision')
            self.assertEqual(graphql.call_args.args[1], {'id': 'thread', 'parent': 'root', 'body': 'decision'})

    def test_anthropic_oauth_token_and_401_403_preflight_hold_without_leaking_secrets(self):
        import io
        import urllib.error
        now = datetime.now(timezone.utc)
        oauth_secret = 'sk-ant-oat01-SUPER-SECRET-TOKEN-VALUE'
        api_secret = 'sk-ant-api03-SUPER-SECRET-KEY-VALUE'

        with patch('urllib.request.urlopen') as urlopen, patch.object(capacity, 'api') as gh_api:
            reason = capacity.hold_reason(
                'maintenance-triage',
                {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': oauth_secret, 'GITHUB_SHA': 'a' * 40},
                now,
            )
            self.assertIsNotNone(reason)
            self.assertIn('sk-ant-oat*', reason)
            self.assertNotIn('SUPER-SECRET', reason)
            self.assertNotIn(oauth_secret, reason)
            urlopen.assert_not_called()
            gh_api.assert_not_called()

        for malformed in (
            '\u2003sk-ant-api03-SUPER-SECRET-KEY-VALUE',
            ' sk-ant-api03-SUPER-SECRET-KEY-VALUE',
            'sk-ant-api03-SUPER-SECRET-KEY-VALUE\n',
            '   ',
            '키-sk-ant-api03-SUPER-SECRET-KEY-VALUE',
        ):
            with patch('urllib.request.urlopen') as urlopen, patch.object(capacity, 'api') as gh_api:
                reason = capacity.hold_reason(
                    'reader-feedback',
                    {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': malformed, 'GITHUB_SHA': 'a' * 40},
                    now,
                )
                self.assertIsNotNone(reason)
                self.assertIn('whitespace or non-ASCII', reason)
                self.assertNotIn('SUPER-SECRET', reason)
                self.assertNotIn('키', reason)
                urlopen.assert_not_called()
                gh_api.assert_not_called()

        for status_code in (401, 403):
            http_err = urllib.error.HTTPError(
                capacity.ANTHROPIC_MODELS_URL,
                status_code,
                'Unauthorized',
                hdrs=None,
                fp=io.BytesIO(f'{{"error":"invalid key {api_secret}"}}'.encode()),
            )
            with patch('urllib.request.urlopen', side_effect=http_err), patch.object(capacity, 'api') as gh_api:
                reason = capacity.hold_reason(
                    'reader-feedback',
                    {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': api_secret, 'GITHUB_SHA': 'a' * 40},
                    now,
                )
                self.assertIsNotNone(reason)
                self.assertIn(f'HTTP {status_code}', reason)
                self.assertNotIn('SUPER-SECRET', reason)
                self.assertNotIn(api_secret, reason)
                gh_api.assert_not_called()

        class OkResponse:
            status = 200
            def __enter__(self): return self
            def __exit__(self, *args): return False

        with patch('urllib.request.urlopen', return_value=OkResponse()) as urlopen, \
                patch.object(capacity, 'api', return_value={'workflow_runs': []}):
            self.assertIsNone(
                capacity.hold_reason(
                    'reader-feedback',
                    {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': api_secret, 'GITHUB_SHA': 'a' * 40},
                    now,
                )
            )
            self.assertEqual(urlopen.call_count, 1)

        with patch('urllib.request.urlopen', side_effect=urllib.error.URLError('transient dns')), \
                patch.object(capacity, 'api', return_value={'workflow_runs': []}):
            self.assertIsNone(
                capacity.hold_reason(
                    'reader-feedback',
                    {'HAS_KEY': 'true', 'ANTHROPIC_API_KEY': api_secret, 'GITHUB_SHA': 'a' * 40},
                    now,
                )
            )

    def test_reader_feedback_failure_hold_is_scoped_per_issue(self):
        from tempfile import TemporaryDirectory
        failed_at = datetime(2026, 12, 30, 10, 0, tzinfo=timezone.utc)
        now = failed_at + timedelta(hours=2)
        sha = 'b' * 40
        failed_run = {
            'id': 10,
            'head_sha': sha,
            'html_url': 'https://example.invalid/runs/10',
            'created_at': failed_at.isoformat(),
            'updated_at': failed_at.isoformat(),
            'event': 'issues',
            'actor': {'login': 'reader1'},
            'status': 'completed',
            'run_attempt': 1,
            'conclusion': 'failure',
        }
        human_user = {'login': 'reader1', 'type': 'User'}
        older_issue_item = {
            'number': 100,
            'title': '[Chapter 01] Broken older item',
            'body': 'Chapter: 01\nKind: correction',
            'html_url': f'{reader.REPO_URL}issues/100',
            'user': human_user,
            'state': 'open',
            'comments': 0,
            'created_at': (failed_at - timedelta(minutes=10)).isoformat(),
            'updated_at': (failed_at - timedelta(minutes=10)).isoformat(),
            'labels': [{'name': 'textbook feedback'}],
        }
        newer_issue_item = {
            'number': 101,
            'title': '[Chapter 02] Newer item',
            'body': 'Chapter: 02\nKind: correction',
            'html_url': f'{reader.REPO_URL}issues/101',
            'user': human_user,
            'state': 'open',
            'comments': 0,
            'created_at': (failed_at + timedelta(minutes=30)).isoformat(),
            'updated_at': (failed_at + timedelta(minutes=30)).isoformat(),
            'labels': [{'name': 'textbook feedback'}],
        }
        newer_snap = reader.snapshot('issue', newer_issue_item, [])

        with TemporaryDirectory() as tmp:
            older_event = Path(tmp) / 'older.json'
            older_event.write_text(json.dumps({
                'action': 'created',
                'sender': human_user,
                'issue': older_issue_item,
                'comment': {
                    'id': 1,
                    'body': 'Old comment',
                    'user': human_user,
                    'created_at': (failed_at - timedelta(minutes=5)).isoformat(),
                },
            }))
            newer_event = Path(tmp) / 'newer.json'
            newer_event.write_text(json.dumps({
                'action': 'opened',
                'sender': human_user,
                'issue': newer_issue_item,
            }))
            schedule_event = Path(tmp) / 'schedule.json'
            schedule_event.write_text('{}')

            def make_api(open_issues, proposals=None):
                proposals = [] if proposals is None else proposals

                def _api(path, payload=None):
                    if '/workflows/' in path:
                        return {'workflow_runs': [failed_run] if 'per_page=50' in path else []}
                    if '/issues?' in path and 'labels=textbook%20feedback' in path:
                        return open_issues
                    if '/issues/' in path and '/comments' in path:
                        return []
                    if '/pulls?' in path:
                        return proposals
                    return {'jobs': []}
                return _api

            # 1. Older issue (created/commented before failed run) remains held for 24h.
            with patch.object(capacity, 'api', side_effect=make_api([older_issue_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                held = capacity.hold_reason(
                    'reader-feedback',
                    {
                        'HAS_KEY': 'true',
                        'GITHUB_SHA': sha,
                        'GITHUB_EVENT_NAME': 'issue_comment',
                        'GITHUB_EVENT_PATH': str(older_event),
                    },
                    now,
                )
                self.assertIn('runs/10', held or '')

            # 2. Newer unreviewed issue is NOT blocked on issues event and emits hold_since.
            with patch.object(capacity, 'api', side_effect=make_api([newer_issue_item, older_issue_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                reason, hold_since = capacity.hold_decision(
                    'reader-feedback',
                    {
                        'HAS_KEY': 'true',
                        'GITHUB_SHA': sha,
                        'GITHUB_EVENT_NAME': 'issues',
                        'GITHUB_EVENT_PATH': str(newer_event),
                    },
                    now,
                )
                self.assertIsNone(reason)
                self.assertEqual(hold_since, failed_at.isoformat())

            # 3. Schedule sweep admits when an UNREVIEWED newer issue exists, AND reader_feedback.main()
            #    with FAILURE_HOLD_SINCE selects ONLY #101 (never re-selecting held older failed issue #100).
            with patch.object(capacity, 'api', side_effect=make_api([newer_issue_item, older_issue_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                reason, hold_since = capacity.hold_decision(
                    'reader-feedback',
                    {
                        'HAS_KEY': 'true',
                        'GITHUB_SHA': sha,
                        'GITHUB_EVENT_NAME': 'schedule',
                        'GITHUB_EVENT_PATH': str(schedule_event),
                    },
                    now,
                )
                self.assertIsNone(reason)
                self.assertEqual(hold_since, failed_at.isoformat())

            intake_out = Path(tmp) / 'intake_output.txt'
            with patch.object(reader, 'api', side_effect=make_api([newer_issue_item, older_issue_item])), \
                    patch.object(reader, 'blocked_proposals', return_value=[]), \
                    patch.dict(reader.os.environ, {
                        'GITHUB_EVENT_NAME': 'schedule',
                        'GITHUB_EVENT_PATH': str(schedule_event),
                        'GITHUB_OUTPUT': str(intake_out),
                        'HAS_KEY': 'true',
                        'SMOKE_TEST': 'false',
                        'FAILURE_HOLD_SINCE': hold_since,
                    }, clear=False), \
                    patch('builtins.print'):
                reader.main()
            out_lines = dict(
                line.split('=', 1)
                for line in intake_out.read_text(encoding='utf-8').strip().splitlines()
            )
            self.assertEqual(out_lines['run'], 'true')
            selected = json.loads(out_lines['items'])
            self.assertEqual([item['number'] for item in selected], [101])

            # 4. If the newer open issue #101 ALREADY has a review (e.g. proposal PR or review record),
            #    the scheduled run STAYS HELD and does NOT unblock to re-select older failed issue #100!
            reviewed_pr = {
                'number': 88,
                'state': 'closed',
                'user': {'login': 'github-actions[bot]'},
                'labels': [{'name': reader.LABEL}],
                'body': f'<!-- reader-feedback: {newer_snap["key"]} -->',
            }
            with patch.object(
                capacity,
                'api',
                side_effect=make_api([newer_issue_item, older_issue_item], proposals=[reviewed_pr]),
            ), patch.object(capacity, 'infra_start_failure', return_value=False):
                self.assertIn(
                    'runs/10',
                    capacity.hold_reason(
                        'reader-feedback',
                        {
                            'HAS_KEY': 'true',
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'schedule',
                            'GITHUB_EVENT_PATH': str(schedule_event),
                        },
                        now,
                    ) or '',
                )

            with patch.object(capacity, 'api', side_effect=make_api([older_issue_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                self.assertIn(
                    'runs/10',
                    capacity.hold_reason(
                        'reader-feedback',
                        {
                            'HAS_KEY': 'true',
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'schedule',
                            'GITHUB_EVENT_PATH': str(schedule_event),
                        },
                        now,
                    ) or '',
                )

            # 5. Non-reader-feedback workflows keep revision-wide failure hold even with a newer issue payload
            #    or when a stubbed recent_failure_hold record omits created_at.
            with patch.object(capacity, 'api', side_effect=make_api([newer_issue_item])), \
                    patch.object(capacity, 'infra_start_failure', return_value=False):
                self.assertIn(
                    'runs/10',
                    capacity.hold_reason(
                        'maintenance-triage',
                        {
                            'HAS_KEY': 'true',
                            'GITHUB_SHA': sha,
                            'GITHUB_EVENT_NAME': 'issues',
                            'GITHUB_EVENT_PATH': str(newer_event),
                        },
                        now,
                    ) or '',
                )
            with patch.object(capacity, 'recent_failure_hold', return_value=({'html_url': 'run/75'}, now)):
                self.assertEqual(
                    capacity.hold_reason('korean-translation', {'HAS_KEY': 'true', 'GITHUB_SHA': sha}, now),
                    'This workflow failed on this revision during the past 24 hours (run/75).',
                )

    def test_every_workflow_caller_of_review_capacity_passes_anthropic_api_key(self):
        import yaml

        workflows_dir = Path(__file__).resolve().parents[1] / '.github' / 'workflows'
        expected_workflows = {
            'korean-translation',
            'maintenance-triage',
            'pr-revision',
            'reader-correction',
            'reader-feedback',
        }

        def find_capacity_steps(node):
            import re
            found = []
            if isinstance(node, dict):
                run_cmd = node.get('run')
                if isinstance(run_cmd, str) and re.search(r'python3\b.*review_capacity\.py', run_cmd):
                    found.append(node)
                for value in node.values():
                    found.extend(find_capacity_steps(value))
            elif isinstance(node, list):
                for item in node:
                    found.extend(find_capacity_steps(item))
            return found

        md_workflows = set()
        for md_path in sorted(workflows_dir.glob('*.md')):
            frontmatter = md_path.read_text(encoding='utf-8').split('\n---\n', 1)[0].removeprefix('---\n')
            data = yaml.safe_load(frontmatter)
            steps = find_capacity_steps(data)
            self.assertTrue(steps, f'{md_path.name} has no review_capacity.py step')
            md_workflows.add(md_path.stem)
            for step in steps:
                self.assertEqual(
                    (step.get('env') or {}).get('ANTHROPIC_API_KEY'),
                    '${{ secrets.ANTHROPIC_API_KEY }}',
                    f'{md_path.name} step {step.get("name")} must pass ANTHROPIC_API_KEY',
                )
        self.assertEqual(md_workflows, expected_workflows)

        lock_workflows = set()
        for lock_path in sorted(workflows_dir.glob('*.lock.yml')):
            data = yaml.safe_load(lock_path.read_text(encoding='utf-8'))
            steps = find_capacity_steps(data.get('jobs', {}))
            self.assertTrue(steps, f'{lock_path.name} has no review_capacity.py step')
            lock_workflows.add(lock_path.name.removesuffix('.lock.yml'))
            for step in steps:
                self.assertEqual(
                    (step.get('env') or {}).get('ANTHROPIC_API_KEY'),
                    '${{ secrets.ANTHROPIC_API_KEY }}',
                    f'{lock_path.name} step {step.get("name")} must pass ANTHROPIC_API_KEY',
                )
        self.assertEqual(lock_workflows, expected_workflows)
