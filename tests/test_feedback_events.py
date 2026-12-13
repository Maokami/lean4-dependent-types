import json
import sys
from pathlib import Path
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import reader_feedback as f
import feedback_actions as actions


class FeedbackEventTests(unittest.TestCase):
    def issue(self, action='opened'):
        return {'action': action, 'sender': {'login': 'reader', 'type': 'User'},
                'issue': {'state': 'open', 'labels': [{'name': 'textbook feedback'}]},
                'comment': {'user': {'login': 'reader', 'type': 'User'}}}

    def decision(self):
        return {'workflow_run': {'name': 'Reader feedback checks and decisions',
                'path': '.github/workflows/reader-feedback-followup.yml',
                'event': 'workflow_run', 'display_title': f'PR activity ({f.REPO}) - Proposal',
                'conclusion': 'success',
                'repository': {'full_name': f.REPO}, 'head_repository': {'full_name': f.REPO},
                'head_sha': 'a' * 40}}

    def test_issue_lifecycle_and_feedback_label_only(self):
        for action in ('opened', 'reopened'):
            self.assertTrue(f.event_qualifies('issues', self.issue(action)))
        e = self.issue('labeled')
        e['label'] = {'name': 'textbook feedback'}
        self.assertTrue(f.event_qualifies('issues', e))
        e['label']['name'] = 'unrelated'
        self.assertFalse(f.event_qualifies('issues', e))
        e = self.issue('edited')
        e['changes'] = {'body': {'from': 'old'}}
        self.assertTrue(f.event_qualifies('issues', e))
        e['changes'] = {'milestone': {}}
        self.assertFalse(f.event_qualifies('issues', e))

    def test_unrelated_closed_and_pr_issues_are_ignored(self):
        for change in ({'labels': []}, {'state': 'closed'}, {'pull_request': {}}):
            e = self.issue('created')
            e['issue'].update(change)
            self.assertFalse(f.event_qualifies('issue_comment', e))

    def test_comments_and_replies_include_edits_and_deletions(self):
        for action in ('created', 'edited', 'deleted'):
            e = self.issue(action)
            self.assertTrue(f.event_qualifies('issue_comment', e))
            e['discussion'] = {'title': 'Session 01 · Arithmetic Expressions', 'state': 'open'}
            e['comment']['reply_to_id'] = 123
            self.assertFalse(f.event_qualifies('discussion_comment', e))
        e['discussion']['title'] = 'Unrelated discussion'
        self.assertFalse(f.event_qualifies('discussion_comment', e))

    def test_bot_sender_and_bot_notifications_never_trigger(self):
        e = self.issue('created')
        e['sender'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertFalse(f.event_qualifies('issue_comment', e))
        e['sender'] = {'login': 'maintainer', 'type': 'User'}
        e['comment']['user'] = {'login': 'github-actions[bot]', 'type': 'Bot'}
        self.assertFalse(f.event_qualifies('issue_comment', e))

    def test_discussion_edits_stay_in_discussions(self):
        e = self.issue('edited')
        e['discussion'] = {'title': '[Session 02] Question'}
        for key in ('body', 'title'):
            e['changes'] = {key: {'from': 'old'}}
            self.assertFalse(f.event_qualifies('discussion', e))

    def closed_proposal(self, number=42, closed_at='2026-12-08T10:00:00Z'):
        return {'number': number, 'title': 'Reader proposal', 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}],
                'state': 'closed', 'closed_at': closed_at, 'base': {'ref': 'main', 'sha': 'b' * 40},
                'head': {'sha': 'a' * 40, 'ref': f'proposal-{number}', 'repo': {'full_name': f.REPO}}}

    def test_decision_wakeup_cannot_form_a_workflow_loop(self):
        pr = self.closed_proposal()
        eligible_run = {'event': 'workflow_dispatch', 'status': 'completed', 'conclusion': 'success',
                         'head_branch': 'main', 'head_repository': {'full_name': f.REPO}}
        unrelated_comment = {'event': 'issue_comment', 'status': 'completed', 'conclusion': 'success',
                              'head_branch': 'main', 'head_repository': {'full_name': f.REPO}}
        for runs, expected in (([], True), ([unrelated_comment], True), ([eligible_run], False)):
            def fake_api(path, payload=None, _runs=runs):
                if path.endswith('/status'):
                    return {'statuses': []}
                return {'workflow_runs': list(_runs)}
            with self.subTest(runs=runs), patch.object(actions, 'api', side_effect=fake_api):
                self.assertEqual(actions.decision_releases_queue(pr), expected)
        self.assertFalse(f.event_qualifies('workflow_run', self.decision()))

    def test_decision_wakeup_requires_same_repo_closed_bot_proposal(self):
        pr = self.closed_proposal()
        def empty_api(path, payload=None):
            return {'statuses': []} if path.endswith('/status') else {'workflow_runs': []}
        with patch.object(actions, 'api', side_effect=empty_api) as api:
            self.assertTrue(actions.decision_releases_queue(dict(pr, merged_at=None)))
            api.reset_mock()
            for change in ({'state': 'open'}, {'closed_at': None}, {'user': {'login': 'reader'}},
                           {'head': {'repo': {'full_name': 'other/fork'}}}, {'base': {'ref': 'other'}}):
                bad = dict(pr, **change)
                self.assertFalse(actions.decision_releases_queue(bad))
            api.assert_not_called()

    def test_resume_queue_records_receipt_so_delayed_listing_posts_once(self):
        # DT #75: first POST accepted, run list stays empty when second serialized job checks.
        for dispatch_result in (None, {'workflow_run_id': 99001, 'html_url': f'https://github.com/{f.REPO}/actions/runs/99001'}):
            with self.subTest(dispatch_result=type(dispatch_result).__name__):
                pr = self.closed_proposal()
                statuses, posts = [], []
                def fake_api(path, payload=None, _result=dispatch_result):
                    if path == f'repos/{f.REPO}/pulls/42':
                        return pr
                    if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                        return {'statuses': list(statuses)}
                    if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                        statuses[:] = [s for s in statuses if s.get('context') != payload['context']] + [dict(payload)]
                        return payload
                    if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                        return {'workflow_runs': []}
                    if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                        posts.append(dict(payload))
                        return _result
                    raise AssertionError(f'unexpected call: {path} {payload}')
                with patch.object(actions, 'api', side_effect=fake_api), patch.dict(actions.os.environ, {'GITHUB_RUN_ID': '777'}):
                    self.assertTrue(actions.resume_queue('42', sleep=lambda _: None, attempts=2))
                    self.assertFalse(actions.resume_queue('42', sleep=lambda _: None, attempts=2))
                    self.assertEqual(len(posts), 1)
                    # Reopen + later closing gets a new closed_at and can resume once more.
                    pr['closed_at'] = '2026-12-08T12:00:00Z'
                    self.assertTrue(actions.resume_queue('42', sleep=lambda _: None, attempts=2))
                    self.assertEqual(len(posts), 2)

    def test_resume_queue_pending_marker_blocks_double_post_on_receipt_error_and_allows_4xx_retry(self):
        import subprocess
        # Post accepted then success-receipt write fails: pending marker prevents a second POST.
        pr = self.closed_proposal()
        statuses, posts = [], []
        def status_fails_after_post(path, payload=None):
            if path == f'repos/{f.REPO}/pulls/42':
                return pr
            if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                return {'statuses': list(statuses)}
            if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                if payload.get('state') == 'success':
                    raise subprocess.CalledProcessError(1, 'gh', stderr='HTTP 500')
                statuses[:] = [s for s in statuses if s.get('context') != payload['context']] + [dict(payload)]
                return payload
            if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                return {'workflow_runs': []}
            if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                posts.append(dict(payload))
                return {'workflow_run_id': 99004}
            raise AssertionError(f'unexpected call: {path} {payload}')
        with patch.object(actions, 'api', side_effect=status_fails_after_post), patch.dict(actions.os.environ, {'GITHUB_RUN_ID': '778'}):
            with self.assertRaises(subprocess.CalledProcessError):
                actions.resume_queue('42', sleep=lambda _: None, attempts=1)
            self.assertFalse(actions.resume_queue('42', sleep=lambda _: None, attempts=1))
            self.assertEqual(len(posts), 1)

        # Definite HTTP 4xx rejection clears pending marker to error so a retry can succeed.
        statuses2, posts2 = [], []
        def reject_once(path, payload=None):
            if path == f'repos/{f.REPO}/pulls/42':
                return pr
            if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                return {'statuses': list(statuses2)}
            if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                statuses2[:] = [s for s in statuses2 if s.get('context') != payload['context']] + [dict(payload)]
                return payload
            if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                return {'workflow_runs': []}
            if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                posts2.append(dict(payload))
                if len(posts2) == 1:
                    raise subprocess.CalledProcessError(1, 'gh', stderr='HTTP 422 Unprocessable Entity')
                return {'workflow_run_id': 99005}
            raise AssertionError(f'unexpected call: {path} {payload}')
        with patch.object(actions, 'api', side_effect=reject_once), patch.dict(actions.os.environ, {'GITHUB_RUN_ID': '779'}):
            with self.assertRaises(subprocess.CalledProcessError):
                actions.resume_queue('42', sleep=lambda _: None, attempts=1)
            self.assertTrue(actions.resume_queue('42', sleep=lambda _: None, attempts=1))
            self.assertEqual(len(posts2), 2)

    def test_closed_pr_recovery_plan_to_resume_queue_end_to_end(self):
        import json
        import tempfile
        pr = self.closed_proposal(number=42)
        statuses, posts, reads = [], [], []
        def fake_api(path, payload=None):
            reads.append((path, payload is not None))
            if path == f'repos/{f.REPO}/pulls/42':
                return pr
            if path == f'repos/{f.REPO}/commits/{pr["head"]["sha"]}/status':
                return {'statuses': list(statuses)}
            if path == f'repos/{f.REPO}/statuses/{pr["head"]["sha"]}' and payload is not None:
                statuses[:] = [s for s in statuses if s.get('context') != payload['context']] + [dict(payload)]
                return payload
            if path.startswith(f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/runs'):
                return {'workflow_runs': []}
            if path == f'repos/{f.REPO}/actions/workflows/{actions.QUEUE}/dispatches' and payload is not None:
                posts.append(dict(payload))
                return {'workflow_run_id': 99002}
            raise AssertionError(f'unexpected call: {path} {payload}')
        with tempfile.TemporaryDirectory() as tmp:
            event = Path(tmp) / 'event.json'
            out = Path(tmp) / 'output.txt'
            event.write_text(json.dumps({'inputs': {'pull_request': '42', 'retry_failed': 'false', 'pr_head': f'{f.REPO}:proposal-42'}}))
            out.write_text('')
            env = {'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_EVENT_PATH': str(event),
                    'GITHUB_OUTPUT': str(out), 'GITHUB_RUN_ID': '888', 'PR_NUMBER': '42'}
            with patch.object(actions, 'api', side_effect=fake_api), \
                    patch.object(actions, 'pages', side_effect=AssertionError('must not list open PRs')), \
                    patch.object(actions, 'notify'), patch.dict(actions.os.environ, env):
                actions.main()
                parsed = dict(line.split('=', 1) for line in out.read_text().splitlines() if '=' in line)
                self.assertEqual(parsed['wake_queue'], 'true')
                self.assertEqual(parsed['number'], '42')
                with patch.dict(actions.os.environ, {'PR_NUMBER': parsed['number']}):
                    actions.cli(['--resume-queue'])
                self.assertEqual(len(posts), 1)
                # Reopened PR during closed-PR recovery must never be queued for verification.
                pr['state'] = 'open'
                pr['closed_at'] = None
                out.write_text('')
                actions.main()
                reopened_out = dict(line.split('=', 1) for line in out.read_text().splitlines() if '=' in line)
                self.assertEqual(reopened_out['has_prs'], 'false')
                self.assertEqual(reopened_out['wake_queue'], 'false')

    def test_reopened_retry_and_pr_number_validation(self):
        pr = {'number': 7}
        failed = {'state': 'failure', 'updated_at': '2026-12-08T10:00:00Z'}
        events = [{'event': 'reopened', 'created_at': '2026-12-08T09:00:00Z'},
                  {'event': 'labeled', 'created_at': '2026-12-08T11:00:00Z'}]
        with patch.object(actions, 'pages', return_value=events):
            self.assertFalse(actions.reopened_since(pr, failed))
            events.append({'event': 'reopened', 'created_at': '2026-12-08T10:30:00Z'})
            self.assertTrue(actions.reopened_since(pr, failed))
            self.assertFalse(actions.reopened_since(pr, dict(failed, updated_at='2026-12-08T10:31:00Z')))
        for bad in ('0', '012', '-1', '1;x'):
            with patch.dict(actions.os.environ, {'PR_NUMBER': bad}), self.assertRaises(ValueError):
                actions.pull_request_number()

    def test_irrelevant_event_exits_before_any_api_or_ai(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issue_comment', 'GITHUB_EVENT_PATH': 'event.json', 'GITHUB_OUTPUT': ''}), \
             patch.object(f.Path, 'read_text', return_value=json.dumps({'sender': {'type': 'Bot'}})), \
             patch.object(f, 'pages') as pages, patch.object(f, 'collect') as collect, patch('builtins.print') as output:
            f.main()
            pages.assert_not_called()
            collect.assert_not_called()
            self.assertFalse(json.loads(output.call_args.args[0])['run'])

    def test_relevant_event_batches_then_collects_latest_snapshot(self):
        with patch.dict(f.os.environ, {'GITHUB_EVENT_NAME': 'issues', 'GITHUB_EVENT_PATH': 'event.json',
                                     'GITHUB_OUTPUT': '', 'SMOKE_TEST': 'false', 'HAS_KEY': 'true',
                                     'FEEDBACK_DEBOUNCE_SECONDS': '60'}), \
             patch.object(f.Path, 'read_text', return_value=json.dumps(self.issue())), \
             patch.object(f, 'pages', return_value=[]), patch.object(f, 'blocked_proposals', return_value=[]), \
             patch.object(f.time, 'sleep') as sleep, patch.object(f, 'collect', return_value=[{'key': 'latest'}]) as collect, \
             patch('builtins.print') as output:
            f.main()
            sleep.assert_called_once_with(60)
            collect.assert_called_once()
            self.assertTrue(json.loads(output.call_args.args[0])['run'])

    def test_duplicate_builds_and_automatic_failure_retries_are_avoided(self):
        self.assertTrue(actions.needs_book_check(None))
        self.assertFalse(actions.needs_book_check({'state': 'success'}))
        self.assertFalse(actions.needs_book_check({'state': 'failure'}))
        self.assertTrue(actions.needs_book_check({'state': 'failure'}, retry=True))
        status = {'state': 'pending', 'target_url': f'https://github.com/{f.REPO}/actions/runs/123'}
        with patch.object(actions, 'api', return_value={'status': 'in_progress'}):
            self.assertFalse(actions.needs_book_check(status, retry=True))
        with patch.object(actions, 'api', return_value={'status': 'completed'}):
            self.assertTrue(actions.needs_book_check(status))


if __name__ == '__main__':
    unittest.main()
