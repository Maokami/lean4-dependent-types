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

    def closed_proposal(self):
        return {'number': 7, 'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': f.LABEL}],
                'state': 'closed', 'closed_at': '2026-12-08T10:00:00Z', 'base': {'ref': 'main'},
                'head': {'repo': {'full_name': f.REPO}}}

    def test_decision_wakeup_cannot_form_a_workflow_loop(self):
        pr = self.closed_proposal()
        for runs, expected in (([], True), ([{'created_at': '2026-12-08T09:59:59Z'}], True),
                               ([{'created_at': '2026-12-08T10:00:00Z'}], False),
                               ([{'created_at': '2026-12-08T10:05:00Z'}], False)):
            with self.subTest(runs=runs), patch.object(actions, 'api', return_value={'workflow_runs': runs}) as api:
                self.assertEqual(actions.decision_releases_queue(pr), expected)
                api.assert_called_once_with(
                    f'repos/{f.REPO}/actions/workflows/reader-feedback.lock.yml/runs?per_page=1')
        self.assertFalse(f.event_qualifies('workflow_run', self.decision()))

    def test_decision_wakeup_requires_same_repo_closed_bot_proposal(self):
        pr = self.closed_proposal()
        with patch.object(actions, 'api', return_value={'workflow_runs': []}) as api:
            # Closing without a merge also resumes the queue.
            self.assertTrue(actions.decision_releases_queue(dict(pr, merged_at=None)))
            api.reset_mock()
            for change in ({'state': 'open'}, {'closed_at': None}, {'user': {'login': 'reader'}},
                           {'head': {'repo': {'full_name': 'other/fork'}}}, {'base': {'ref': 'other'}}):
                bad = dict(pr, **change)
                self.assertFalse(actions.decision_releases_queue(bad))
            api.assert_not_called()

    def test_reopened_retry_follows_the_latest_reopening(self):
        pr = {'number': 7}
        failed = {'state': 'failure', 'updated_at': '2026-12-08T10:00:00Z'}
        events = [{'event': 'reopened', 'created_at': '2026-12-08T09:00:00Z'},
                  {'event': 'labeled', 'created_at': '2026-12-08T11:00:00Z'},
                  {'event': 'synchronize', 'created_at': '2026-12-08T11:00:00Z'}]
        with patch.object(actions, 'pages', return_value=events) as pages:
            self.assertFalse(actions.reopened_since(pr, failed))  # Label or push after an old reopening.
            events.append({'event': 'reopened', 'created_at': '2026-12-08T10:30:00Z'})
            self.assertTrue(actions.reopened_since(pr, failed))
            self.assertTrue(actions.reopened_since(pr, dict(failed, state='error')))
            # The retry refreshes the status, so the same reopening does not repeat it.
            self.assertFalse(actions.reopened_since(pr, dict(failed, updated_at='2026-12-08T10:31:00Z')))
            pages.reset_mock()
            for existing in (None, dict(failed, state='success'), dict(failed, state='pending')):
                self.assertFalse(actions.reopened_since(pr, existing))
            pages.assert_not_called()

    def test_pull_request_number_is_validated(self):
        for value, expected in (('', None), ('12', '12')):
            with patch.dict(actions.os.environ, {'PR_NUMBER': value}):
                self.assertEqual(actions.pull_request_number(), expected)
        for value in ('0', '012', '1 2', '-1', '1;x', 'abc'):
            with self.subTest(value=value), patch.dict(actions.os.environ, {'PR_NUMBER': value}):
                with self.assertRaises(ValueError):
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
