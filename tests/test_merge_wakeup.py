import os
import sys
import unittest
from datetime import datetime, timezone
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import automation_reconcile as reconcile


class MergeWakeupTests(unittest.TestCase):
    """Only the hourly schedule and a manual run may request merge recovery.

    Refresh repository status also wakes on issue comments, Discussions, PR
    activity (including forks) and same-repository runs that such public events
    started, so those wake-ups never reach the App-token merge job.
    """

    def test_trusted_wakeups(self):
        for name in ('schedule', 'workflow_dispatch'):
            with self.subTest(name):
                self.assertTrue(reconcile.merge_wakeup({'GITHUB_EVENT_NAME': name}))

    def test_public_wakeups(self):
        for name in ('workflow_run', 'issue_comment', 'issues', 'discussion', 'discussion_comment',
                     'pull_request', 'push', ''):
            with self.subTest(name):
                self.assertFalse(reconcile.merge_wakeup({'GITHUB_EVENT_NAME': name}))
        self.assertFalse(reconcile.merge_wakeup({}))

    def test_plan_requests_merge_only_from_trusted_wakeups(self):
        real = datetime
        head = {'sha': 'base', 'commit': {'committer': {'date': '2020-01-01T00:00:00Z'}}}
        pr = {'draft': False, 'number': 70, 'title': '[Korean translation] 2', 'updated_at': '2020-01-01T00:00:00Z',
              'user': {'login': 'github-actions[bot]'}, 'head': {'sha': 'chapter', 'repo': {'full_name': reconcile.REPO}},
              'base': {'sha': 'base', 'ref': reconcile.BASE}}
        with patch.object(reconcile, 'datetime', wraps=real) as clock, \
                patch.object(reconcile, 'api', return_value=head), \
                patch.object(reconcile, 'pages', return_value=[pr]), \
                patch.object(reconcile, 'history', return_value=[]), \
                patch.object(reconcile, 'needs_pages', return_value=False), \
                patch.object(reconcile, 'needs_translation', return_value=False), \
                patch.object(reconcile, 'trusted_translation', return_value=True), \
                patch.object(reconcile, 'needs_followup', return_value=True), \
                patch.object(reconcile, 'closed_proposals', return_value=()), \
                patch.object(reconcile, 'needs_merge', return_value=True):
            clock.now.return_value = real(2026, 12, 8, 12, tzinfo=timezone.utc)
            trusted = [(reconcile.FOLLOWUP, {'retry_failed': 'false'}), (reconcile.MERGE, {})]
            for event, expected in [('workflow_run', []), ('issue_comment', []), ('discussion', []),
                                    ('schedule', trusted), ('workflow_dispatch', trusted)]:
                with self.subTest(event=event), patch.dict(os.environ, TEXTBOOK_AI_MODE='off', GITHUB_EVENT_NAME=event):
                    self.assertEqual(list(reconcile.plan()), expected)


    def test_closed_pr_recovery_dispatches_pr_head_even_on_public_wakeups(self):
        real = datetime
        head = {'sha': 'base', 'commit': {'committer': {'date': '2020-01-01T00:00:00Z'}}}
        closed_same = {
            'number': 42, 'state': 'closed', 'closed_at': '2026-12-08T11:00:00Z',
            'updated_at': '2026-12-08T11:00:00Z', 'merged_at': None,
            'user': {'login': 'github-actions[bot]'}, 'labels': [{'name': 'reader proposal'}],
            'base': {'ref': reconcile.BASE},
            'head': {'ref': 'proposal-42', 'repo': {'full_name': reconcile.REPO}},
        }
        closed_deleted_fork = {
            'number': 43, 'state': 'closed', 'closed_at': '2026-12-08T11:00:00Z',
            'updated_at': '2026-12-08T11:00:00Z', 'merged_at': '2026-12-08T11:00:00Z',
            'user': {'login': 'reader'}, 'labels': [{'name': 'reader proposal'}],
            'base': {'ref': reconcile.BASE},
            'head': {'ref': 'gone', 'repo': None},
        }
        expected = [
            (reconcile.FOLLOWUP, {'pull_request': '42', 'retry_failed': 'false',
                                  'pr_head': f'{reconcile.REPO}:proposal-42'}),
            (reconcile.FOLLOWUP, {'pull_request': '43', 'retry_failed': 'false', 'pr_head': '#43'}),
        ]
        with patch.object(reconcile, 'datetime', wraps=real) as clock, \
                patch.object(reconcile, 'api', return_value=head), \
                patch.object(reconcile, 'pages', return_value=[]), \
                patch.object(reconcile, 'history', return_value=[]), \
                patch.object(reconcile, 'closed_proposals', return_value=[closed_same, closed_deleted_fork]), \
                patch.object(reconcile, 'needs_pages', return_value=False), \
                patch.object(reconcile, 'needs_translation', return_value=False):
            clock.now.return_value = real(2026, 12, 8, 12, tzinfo=timezone.utc)
            for event in ('workflow_run', 'issue_comment', 'schedule'):
                with self.subTest(event=event), patch.dict(os.environ, TEXTBOOK_AI_MODE='off', GITHUB_EVENT_NAME=event):
                    self.assertEqual(list(reconcile.plan()), expected)


if __name__ == '__main__':
    unittest.main()
