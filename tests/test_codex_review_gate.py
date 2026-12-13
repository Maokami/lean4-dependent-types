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
CODEX_GRAPHQL_ACTOR = {'login': 'chatgpt-codex-connector', '__typename': 'Bot'}
HUMAN = {'login': 'reader', 'type': 'User'}
ACTIONS = {'login': 'github-actions[bot]', 'type': 'Bot'}
TEXTBOOK = {'login': 'maokami-pl-textbook[bot]', 'type': 'Bot'}
HEAD = 'a' * 40
STALE = 'b' * 40


def pull(*, head=HEAD, draft=False, author=HUMAN, state='open'):
    return {'draft': draft, 'head': {'sha': head}, 'user': author, 'state': state}


def summary(*, head=HEAD, status='completed', findings=False, unresolved=False,
            author=CODEX_GRAPHQL_ACTOR, edit=None, id_=1):
    state = {
        'commit_sha': head, 'status': status, 'has_any_findings': findings,
        'has_unresolved_findings': unresolved,
    }
    return {
        'body': f'<!-- codex-review-state:v1 {json.dumps({"code_review": state})} -->',
        'author': author, 'editor': edit, 'lastEditedAt': None, 'updatedAt': f'2026-12-13T12:00:{id_:02d}Z',
    }


def thread(*, resolved=False, outdated=False, author=CODEX_GRAPHQL_ACTOR,
           original=HEAD, created='2026-12-13T11:00:00Z', replies=(),
           more_comments=False, total=None, id_='thread-1'):
    root = {
        'author': author, 'createdAt': created,
        'originalCommit': {'oid': original} if original is not None else None,
    }
    comments = [root, *({'author': reply} for reply in replies)]
    return {
        'id': id_, 'isResolved': resolved, 'isOutdated': outdated,
        'comments': {
            'nodes': comments, 'totalCount': total if total is not None else len(comments),
            'commentPage': {'hasNextPage': more_comments},
        },
    }


class CodexReviewGateTests(unittest.TestCase):
    def test_event_configuration_and_permissions(self):
        events = CONFIG['on']
        self.assertEqual(set(events['pull_request']['types']), {
            'opened', 'reopened', 'synchronize', 'ready_for_review', 'converted_to_draft',
        })
        self.assertEqual(set(events['issue_comment']['types']), {'created', 'edited'})
        self.assertEqual(set(events['pull_request_review']['types']), {'submitted', 'edited', 'dismissed'})
        self.assertEqual(events['schedule'], [{'cron': '7,37 * * * *'}])
        self.assertIn('github.event_name == \'schedule\'', CONFIG['jobs']['identify']['if'])
        self.assertIn('matrix.number', CONFIG['jobs']['publish']['concurrency']['group'])
        self.assertIn('pr', events['workflow_dispatch']['inputs'])
        self.assertEqual(events['workflow_run']['workflows'], ['PR activity'])
        self.assertNotIn('pull_request_target', events)
        self.assertEqual(CONFIG['permissions'], {})
        self.assertEqual(CONFIG['jobs']['publish']['permissions']['pull-requests'], 'write')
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
            ('issue_comment', '5', '', 'numbers=[5]\n'),
            ('workflow_dispatch', '5.5', '', 'numbers=[]\n'),
            ('workflow_run', '', '5', 'numbers=[5]\n'),
            ('workflow_run', '', '', 'numbers=[]\n'),
            ('workflow_run', '', '5\n6', 'numbers=[]\n'),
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

    def test_scheduled_identify_lists_all_open_pull_requests_across_pages(self):
        identify = CONFIG['jobs']['identify']['steps'][0]['run']
        mock_gh = """gh() {
          [[ "$*" == *'--paginate --slurp'* && "$*" == *'pulls?state=open&per_page=100'* ]] || return 1
          printf '%s\\n' "$OPEN_PRS"
        }
        """
        for pages, expected in [
            ('[[{"number":5}],[{"number":6,"head":{"repo":{"fork":true}}}]]', 'numbers=[5,6]\n'),
            ('[[]]', 'numbers=[]\n'),
        ]:
            with self.subTest(pages=pages), tempfile.TemporaryDirectory() as work:
                output = Path(work) / 'output'
                subprocess.run(
                    ['bash', '-eo', 'pipefail', '-c', mock_gh + identify], check=True,
                    env={
                        **os.environ, 'GITHUB_EVENT_NAME': 'schedule', 'GITHUB_OUTPUT': str(output),
                        'GITHUB_REPOSITORY': 'owner/book', 'PR_NUMBER': '', 'OPEN_PRS': pages,
                    },
                )
                self.assertEqual(output.read_text() if output.exists() else '', expected)

    def test_review_status(self):
        malformed = {**summary(id_=2), 'body': '<!-- codex-review-state:v1 { -->'}
        incomplete = {**summary(id_=2), 'body': '<!-- codex-review-state:v1'}
        cases = [
            ('draft takes precedence', pull(draft=True), [summary(unresolved=True)], [], [thread()], 'pending'),
            ('current completion', pull(), [summary()], [], [], 'success'),
            ('edited by Codex', pull(), [summary(edit=CODEX_GRAPHQL_ACTOR)], [], [], 'success'),
            ('edited by human', pull(), [summary(edit={'__typename': 'User', 'login': 'reader'})], [], [], 'pending'),
            ('edit must not restore old completion', pull(), [
                summary(), summary(id_=2, edit={**CODEX_GRAPHQL_ACTOR, '__typename': 'User'}),
            ], [], [], 'pending'),
            ('other bot editor', pull(), [summary(edit={'__typename': 'Bot', 'login': 'another-bot'})], [], [], 'pending'),
            ('obsolete marker', pull(), [summary(head=STALE)], [], [], 'pending'),
            ('unresolved findings from an older review', pull(), [summary(head=STALE, unresolved=True)], [], [], 'failure'),
            ('review in progress', pull(), [summary(status='in_progress')], [], [], 'pending'),
            ('wrong finding type', pull(), [summary(unresolved=0)], [], [], 'pending'),
            ('current findings', pull(), [summary(unresolved=True)], [], [], 'failure'),
            ('manual lookalike', pull(), [summary(author={'__typename': 'User', 'login': 'reader'})], [], [], 'pending'),
            ('latest marker controls', pull(), [summary(id_=2, unresolved=True), summary()], [], [], 'failure'),
            ('latest malformed marker', pull(), [summary(), malformed], [], [], 'pending'),
            ('latest incomplete marker', pull(), [summary(), incomplete], [], [], 'pending'),
            ('active Codex thread', pull(), [summary()], [], [thread()], 'failure'),
            ('thread without summary', pull(), [], [], [thread()], 'failure'),
            ('outdated Codex thread', pull(), [summary()], [], [thread(outdated=True)], 'success'),
            ('resolved Codex thread', pull(), [summary()], [], [thread(resolved=True)], 'success'),
            ('human thread', pull(), [summary()], [], [thread(author={'login': 'reader', '__typename': 'User'})], 'success'),
            ('matching login but not a bot', pull(), [summary()], [],
             [thread(author={**CODEX_GRAPHQL_ACTOR, '__typename': 'User'})], 'success'),
            ('deleted thread author', pull(), [summary()], [], [thread(author=None)], 'success'),
            ('no activity', pull(), [], [], [], 'pending'),
            ('actions bot', pull(author=ACTIONS), [], [], [], 'success'),
            ('textbook bot', pull(author=TEXTBOOK), [summary(author={'__typename': 'User', 'login': 'reader'})], [], [], 'success'),
            ('textbook bot with foreign-edited Codex comment', pull(author=TEXTBOOK), [
                summary(edit={'__typename': 'User', 'login': 'reader'}),
            ], [], [], 'pending'),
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
        reviews = f'{path}/reviews?per_page=100'
        status = f'repos/{repo}/statuses/{HEAD}'

        def check_output(args, *, text):
            self.assertTrue(text)
            self.assertEqual(args[:2], ['gh', 'api'])
            endpoint, *flags = args[2:]
            if endpoint == path:
                return json.dumps(pull())
            if endpoint == reviews:
                self.assertEqual(flags, ['--paginate', '--slurp'])
                return json.dumps([[]])
            if endpoint == 'graphql':
                self.assertEqual(flags[:2], ['--paginate', '--slurp'])
                self.assertIn('$endCursor', flags[3])
                self.assertEqual(flags[-2:], ['-F', 'pr=5'])
                if 'comments(first: 100, after:' in flags[3]:
                    self.assertIn('editor { __typename login }', flags[3])
                    connection, pages = 'comments', [[], [summary()]]
                else:
                    self.assertIn('author { login __typename }', flags[3])
                    self.assertIn('comments(first: 20)', flags[3])
                    self.assertIn('originalCommit { oid }', flags[3])
                    self.assertIn('totalCount', flags[3])
                    self.assertIn('commentPage: pageInfo { hasNextPage }', flags[3])
                    connection, pages = 'reviewThreads', [[thread(outdated=True)], [thread()]]
                return json.dumps([
                    {'data': {'repository': {'pullRequest': {connection: {'nodes': nodes}}}}}
                    for nodes in pages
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

    def test_scheduled_publish_refreshes_fork_threads_and_skips_identical_statuses(self):
        repo, number = 'owner/book', 6
        pr = pull()
        pr['head']['repo'] = {'full_name': 'reader/book', 'fork': True}
        published: list[dict[str, str]] = []
        threads: list[dict[str, Any]] = []

        def api(endpoint, *args):
            if endpoint == f'repos/{repo}/pulls/{number}':
                return pr
            if endpoint == f'repos/{repo}/pulls/{number}/reviews?per_page=100':
                return [[]]
            if endpoint == f'repos/{repo}/commits/{HEAD}/status?per_page=100':
                self.assertEqual(args, ('--paginate', '--slurp'))
                return [{'statuses': [{'context': 'Other check', 'state': 'failure'}]}, {'statuses': published[-1:]}]
            self.assertEqual(endpoint, f'repos/{repo}/statuses/{HEAD}')
            self.assertEqual(args[:2], ('--method', 'POST'))
            published.append(dict(flag.split('=', 1) for flag in args[3::2]))
            return {}

        def pull_nodes(_repo, _number, _query, connection):
            return [summary()] if connection == 'comments' else threads

        with patch.dict(GATE, api=api, pull_nodes=pull_nodes):
            for resolved in (False, False, True, True, False):
                threads[:] = [thread(resolved=resolved)]
                GATE['publish'](repo, number, scheduled=True)

        self.assertEqual([status['state'] for status in published], ['failure', 'success', 'failure'])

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

    def test_publish_resolves_only_old_codex_only_threads_after_a_clean_review(self):
        for label, comment, evidence, expected, mutations in [
            ('eligible', summary(), thread(original=STALE), 'success', ['thread-1']),
            ('Codex reply', summary(), thread(original=STALE, replies=(CODEX_GRAPHQL_ACTOR,)), 'success', ['thread-1']),
            ('current commit', summary(), thread(), 'failure', []),
            ('human reply', summary(), thread(original=STALE, replies=({'__typename': 'User', 'login': 'reader'},)), 'failure', []),
            ('old summary', summary(head=STALE), thread(original=STALE), 'failure', []),
            ('unresolved findings', summary(unresolved=True), thread(original=STALE), 'failure', []),
            ('any findings', summary(findings=True), thread(original=STALE), 'failure', []),
            ('unknown finding status', summary(findings=None), thread(original=STALE), 'failure', []),
            ('incomplete review', summary(status='in_progress'), thread(original=STALE), 'failure', []),
            ('foreign editor', summary(edit={'__typename': 'User', 'login': 'reader'}), thread(original=STALE), 'failure', []),
            ('missing commit', summary(), thread(original=None), 'failure', []),
            ('empty commit', summary(), thread(original=''), 'failure', []),
            ('empty timestamp', summary(), thread(original=STALE, created=None), 'failure', []),
            ('bad timestamp', summary(), thread(original=STALE, created='bad timestamp'), 'failure', []),
            ('same timestamp', summary(), thread(original=STALE, created='2026-12-13T12:00:01Z'), 'failure', []),
            ('new finding', summary(), thread(original=STALE, created='2026-12-13T13:00:00Z'), 'failure', []),
            ('more replies', summary(), thread(original=STALE, more_comments=True), 'failure', []),
            ('incomplete replies', summary(), thread(original=STALE, total=2), 'failure', []),
            ('outdated', summary(), thread(original=STALE, outdated=True), 'success', []),
            ('resolved', summary(), thread(original=STALE, resolved=True), 'success', []),
        ]:
            with self.subTest(label=label):
                self.assert_auto_resolution(comment, [evidence], expected, mutations)

    def test_permission_failure_and_unconfirmed_resolution_remain_blocking(self):
        for result in [
            subprocess.CalledProcessError(1, 'gh', stderr='HTTP 403'),
            {'data': {'resolveReviewThread': {'thread': {'isResolved': False}}}},
            {'data': {'resolveReviewThread': {'thread': None}}},
        ]:
            with self.subTest(result=result):
                self.assert_auto_resolution(summary(), [thread(original=STALE)], 'failure', ['thread-1'], result=result)

    def test_partial_resolution_preserves_failure_when_a_current_thread_remains(self):
        self.assert_auto_resolution(
            summary(), [thread(original=STALE), thread(id_='thread-2')], 'failure', ['thread-1'],
        )

    def test_all_eligible_threads_resolve_before_posting_success(self):
        self.assert_auto_resolution(
            summary(), [thread(original=STALE), thread(id_='thread-2', original=STALE)],
            'success', ['thread-1', 'thread-2'],
        )

    def test_codex_reply_does_not_auto_resolve_a_human_thread(self):
        evidence = thread(
            original=STALE, author={'__typename': 'User', 'login': 'reader'}, replies=(CODEX_GRAPHQL_ACTOR,),
        )
        self.assert_auto_resolution(summary(), [evidence], 'success', [])

    def test_changed_pull_request_is_not_mutated_or_posted(self):
        for latest in [pull(head=STALE), pull(draft=True), pull(state='closed')]:
            with self.subTest(latest=latest):
                self.assert_auto_resolution(
                    summary(), [thread(original=STALE)], None, [], snapshots=[pull(), latest],
                )

    def assert_auto_resolution(self, comment, threads, status, mutations, *, result=True, snapshots=None):
        snapshots = snapshots or [pull()]
        actual_mutations = []
        actual_statuses = []

        def api(endpoint, *args):
            if endpoint == 'repos/owner/book/pulls/5':
                return snapshots.pop(0) if len(snapshots) > 1 else snapshots[0]
            if endpoint == 'repos/owner/book/pulls/5/reviews?per_page=100':
                return [[]]
            if endpoint == 'graphql':
                self.assertIn('resolveReviewThread(input: {threadId: $id})', args[1])
                actual_mutations.append(args[3].removeprefix('id='))
                if isinstance(result, Exception):
                    raise result
                return {'data': {'resolveReviewThread': {'thread': {'isResolved': True}}}} if result is True else result
            self.assertEqual(endpoint, f'repos/owner/book/statuses/{HEAD}')
            self.assertEqual(actual_mutations, mutations)
            actual_statuses.append(dict(flag.split('=', 1) for flag in args[3::2])['state'])
            return {}

        def pull_nodes(_repo, _number, _query, connection):
            return [comment] if connection == 'comments' else threads

        with patch.dict(GATE, api=api, pull_nodes=pull_nodes):
            GATE['publish']('owner/book', 5)
        self.assertEqual(actual_mutations, mutations)
        self.assertEqual(actual_statuses, [] if status is None else [status])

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
