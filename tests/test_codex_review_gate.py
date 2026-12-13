import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest.mock import Mock, call, patch

import yaml

WORKFLOW = Path(__file__).resolve().parents[1] / '.github/workflows/codex-review-gate.yml'
CONFIG = yaml.load(WORKFLOW.read_text(), Loader=yaml.BaseLoader)
SOURCE = CONFIG['jobs']['publish']['steps'][0]['run'].split('\n', 1)[1].rsplit('\nPY', 1)[0]
GATE: dict[str, Any] = {}
# Exercise the checked-in workflow implementation using mocked GitHub responses.
exec(compile(SOURCE, '<codex-review-gate>', 'exec'), GATE)  # noqa: S102
EVALUATE = GATE['evaluate']
CODEX = {'login': 'chatgpt-codex-connector[bot]', 'type': 'Bot'}
CODEX_THREAD_AUTHOR = {'login': 'chatgpt-codex-connector', '__typename': 'Bot'}
HUMAN = {'login': 'reader', 'type': 'User'}
ACTIONS = {'login': 'github-actions[bot]', 'type': 'Bot'}
TEXTBOOK = {'login': 'maokami-pl-textbook[bot]', 'type': 'Bot'}
HEAD = 'a' * 40
STALE = 'b' * 40


def pull(*, head=HEAD, draft=False, author=HUMAN, state='open'):
    return {'draft': draft, 'head': {'sha': head}, 'user': author, 'state': state}


def summary(*, head=HEAD, status='completed', unresolved=False, author=CODEX, id_=1):
    state = {'commit_sha': head, 'status': status, 'has_unresolved_findings': unresolved}
    return {
        'body': f'<!-- codex-review-state:v1 {json.dumps({"code_review": state})} -->',
        'user': author, 'updated_at': '2026-12-13T12:00:00Z', 'id': id_,
    }


def thread(*, resolved=False, outdated=False, author=CODEX_THREAD_AUTHOR):
    return {
        'isResolved': resolved, 'isOutdated': outdated,
        'comments': {'nodes': [{'author': author}]},
    }


class CodexReviewGateTests(unittest.TestCase):
    def test_event_configuration_and_permissions(self):
        events = CONFIG['on']
        self.assertEqual(set(events['pull_request']['types']), {
            'opened', 'reopened', 'synchronize', 'ready_for_review', 'converted_to_draft',
        })
        self.assertEqual(set(events['issue_comment']['types']), {'created', 'edited'})
        self.assertEqual(set(events['pull_request_review']['types']), {'submitted', 'edited', 'dismissed'})
        self.assertIn('pr', events['workflow_dispatch']['inputs'])
        self.assertEqual(events['workflow_run']['workflows'], ['PR activity'])
        self.assertNotIn('pull_request_target', events)
        self.assertEqual(CONFIG['permissions'], {})
        for job in CONFIG['jobs'].values():
            self.assertTrue(all('uses' not in step for step in job['steps']))

    def test_identify_handles_direct_and_fork_events(self):
        identify = CONFIG['jobs']['identify']['steps'][0]['run']
        mock_gh = """gh() {
          [[ "$*" == *'head=reader:proposal'* && "$*" == *'.head.repo.id == 42'* ]] || return 1
          printf '%s\\n' "$FORK_PRS"
        }
        """
        for event, number, fork_prs, expected in [
            ('issue_comment', '5', '', 'number=5\n'),
            ('workflow_dispatch', '5.5', '', ''),
            ('workflow_run', '', '5', 'number=5\n'),
            ('workflow_run', '', '', ''),
            ('workflow_run', '', '5\n6', ''),
        ]:
            with self.subTest(event=event, number=number, fork_prs=fork_prs), tempfile.TemporaryDirectory() as work:
                output = Path(work) / 'output'
                subprocess.run(
                    ['bash', '-e', '-c', mock_gh + identify], check=True,
                    env={
                        **os.environ, 'GITHUB_EVENT_NAME': event, 'GITHUB_OUTPUT': str(output),
                        'GITHUB_REPOSITORY': 'owner/book', 'PR_NUMBER': number, 'FORK_PRS': fork_prs,
                        'FORK_REPO_ID': '42', 'FORK_REPO_OWNER': 'reader', 'HEAD_BRANCH': 'proposal',
                    },
                )
                self.assertEqual(output.read_text() if output.exists() else '', expected)

    def test_review_status(self):
        malformed = {**summary(id_=2), 'body': '<!-- codex-review-state:v1 { -->'}
        incomplete = {**summary(id_=2), 'body': '<!-- codex-review-state:v1'}
        cases = [
            ('draft takes precedence', pull(draft=True), [summary(unresolved=True)], [], [thread()], 'pending'),
            ('current completion', pull(), [summary()], [], [], 'success'),
            ('obsolete marker', pull(), [summary(head=STALE)], [], [], 'pending'),
            ('unresolved findings from an older review', pull(), [summary(head=STALE, unresolved=True)], [], [], 'failure'),
            ('review in progress', pull(), [summary(status='in_progress')], [], [], 'pending'),
            ('wrong finding type', pull(), [summary(unresolved=0)], [], [], 'pending'),
            ('current findings', pull(), [summary(unresolved=True)], [], [], 'failure'),
            ('manual lookalike', pull(), [summary(author=HUMAN)], [], [], 'pending'),
            ('latest marker controls', pull(), [summary(id_=2, unresolved=True), summary()], [], [], 'failure'),
            ('latest malformed marker', pull(), [summary(), malformed], [], [], 'pending'),
            ('latest incomplete marker', pull(), [summary(), incomplete], [], [], 'pending'),
            ('active Codex thread', pull(), [summary()], [], [thread()], 'failure'),
            ('thread without summary', pull(), [], [], [thread()], 'failure'),
            ('outdated Codex thread', pull(), [summary()], [], [thread(outdated=True)], 'success'),
            ('resolved Codex thread', pull(), [summary()], [], [thread(resolved=True)], 'success'),
            ('human thread', pull(), [summary()], [], [thread(author={'login': 'reader', '__typename': 'User'})], 'success'),
            ('matching login but not a bot', pull(), [summary()], [],
             [thread(author={**CODEX_THREAD_AUTHOR, '__typename': 'User'})], 'success'),
            ('deleted thread author', pull(), [summary()], [], [thread(author=None)], 'success'),
            ('no activity', pull(), [], [], [], 'pending'),
            ('actions bot', pull(author=ACTIONS), [], [], [], 'success'),
            ('textbook bot', pull(author=TEXTBOOK), [summary(author=HUMAN)], [], [], 'success'),
            ('similarly named bot', pull(author={'login': 'other-pl-textbook[bot]', 'type': 'Bot'}), [], [], [], 'pending'),
            ('different author type', pull(author={**TEXTBOOK, 'type': 'User'}), [], [], [], 'pending'),
            ('bot with stale summary', pull(author=TEXTBOOK), [summary(head=STALE)], [], [], 'pending'),
            ('bot with Codex review', pull(author=TEXTBOOK), [], [{'user': CODEX}], [], 'pending'),
            ('bot with historical thread', pull(author=TEXTBOOK), [], [], [thread(resolved=True)], 'pending'),
        ]
        for label, pr, comments, reviews, threads, expected in cases:
            with self.subTest(label=label):
                self.assertEqual(EVALUATE(pr, comments, reviews, threads)[0], expected)

    def test_unresolved_findings_status_explains_how_to_request_another_review(self):
        state, description = EVALUATE(pull(), [summary(unresolved=True)], [], [])
        self.assertEqual(state, 'failure')
        self.assertIn('@codex review', description)

    def test_publish_reads_paginated_api_and_posts_to_live_head(self):
        repo, number = 'owner/book', 5
        path = f'repos/{repo}/pulls/{number}'
        comments = f'repos/{repo}/issues/{number}/comments?per_page=100'
        reviews = f'{path}/reviews?per_page=100'
        status = f'repos/{repo}/statuses/{HEAD}'

        def check_output(args, *, text):
            self.assertTrue(text)
            self.assertEqual(args[:2], ['gh', 'api'])
            endpoint, *flags = args[2:]
            if endpoint == path:
                return json.dumps(pull())
            if endpoint in (comments, reviews):
                self.assertEqual(flags, ['--paginate', '--slurp'])
                return json.dumps([[], [summary()]] if endpoint == comments else [[]])
            if endpoint == 'graphql':
                self.assertEqual(flags[:2], ['--paginate', '--slurp'])
                self.assertIn('$endCursor', flags[3])
                self.assertIn('author { login __typename }', flags[3])
                self.assertEqual(flags[-2:], ['-F', 'pr=5'])
                return json.dumps([
                    {'data': {'repository': {'pullRequest': {'reviewThreads': {'nodes': nodes}}}}}
                    for nodes in [[thread(outdated=True)], [thread()]]
                ])
            self.assertEqual(endpoint, status)
            self.assertEqual(flags, [
                '--method', 'POST', '-f', 'context=Codex review', '-f', 'state=failure',
                '-f', 'description=Codex review has unresolved threads',
            ])
            return '{}'

        with patch.object(subprocess, 'check_output', side_effect=check_output) as command:
            GATE['publish'](repo, number)
        self.assertEqual(command.call_count, 6)

    def test_no_write_when_pr_closed_or_snapshot_changes(self):
        for initial, latest in [
            (pull(state='closed'), pull()),
            (pull(draft=True), pull(draft=True, state='closed')),
            (pull(draft=True), pull(draft=True, head=STALE)),
            (pull(draft=True), pull()),
        ]:
            api = Mock(side_effect=[initial, latest])
            with self.subTest(initial=initial, latest=latest), patch.dict(GATE, api=api):
                GATE['publish']('owner/book', 5)
                count = 1 if initial['state'] == 'closed' else 2
                self.assertEqual(api.call_args_list, [call('repos/owner/book/pulls/5')] * count)

    def test_draft_and_api_error_publish_pending(self):
        error = subprocess.CalledProcessError(1, 'gh')
        for draft in (True, False):
            with self.subTest(draft=draft):
                pr = pull(draft=draft)
                api = Mock(side_effect=[pr, pr, {}] if draft else [pr, error, pr, {}])
                with patch.dict(GATE, api=api):
                    if draft:
                        GATE['publish']('owner/book', 5)
                    else:
                        with self.assertRaises(subprocess.CalledProcessError):
                            GATE['publish']('owner/book', 5)
                self.assertIn('state=pending', api.call_args.args)
