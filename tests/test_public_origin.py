"""A follow-up woken by a public event must not reach verification recovery or merging.

Continuous reader feedback runs for an Issue or comment from anyone. Review of PR #78
(PM 151) found that its completion on main gave the follow-up the default title, which
translation-merge.yml accepts, and that plan_followup() then started verification of
open automation PRs. The YAML expressions are evaluated here with a small evaluator for
the subset of GitHub's expression language they use.
"""
import json
import os
import re
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import feedback_actions as feedback

REPO = feedback.REPO
OWNER = REPO.split('/')[0]
DEFAULT = 'Reader feedback checks and decisions'
PUBLIC = 'Reader feedback notices (public event)'
FOLLOWUP = '.github/workflows/reader-feedback-followup.yml'


def workflow(name):
    return yaml.load((ROOT / '.github/workflows' / name).read_text(), Loader=yaml.BaseLoader)


TOKEN = re.compile(r"\s*(?:(?P<str>'(?:[^']|'')*')|(?P<num>\d+(?:\.\d+)?)|(?P<op>==|!=|&&|\|\||[!(),])"
                   r"|(?P<name>[A-Za-z_][A-Za-z0-9_-]*(?:\.[A-Za-z_][A-Za-z0-9_-]*)*))")


def truthy(value):
    return value not in (None, False, 0, '')


def equal(a, b):
    if isinstance(a, str) and isinstance(b, str):
        return a.casefold() == b.casefold()
    return a == b


FUNCTIONS = {
    'startswith': lambda s, p: isinstance(s, str) and isinstance(p, str) and s.casefold().startswith(p.casefold()),
    'endswith': lambda s, p: isinstance(s, str) and isinstance(p, str) and s.casefold().endswith(p.casefold()),
    'format': lambda f, *a: re.sub(r'\{(\d+)\}', lambda m: '' if a[int(m[1])] is None else str(a[int(m[1])]), f),
    'cancelled': lambda: False,
}


def evaluate(source, context):
    """Evaluate a GitHub Actions expression (without ${{ }}) over a nested dict."""
    tokens, pos = [], 0
    source = source.strip()
    while pos < len(source):
        match = TOKEN.match(source, pos)
        if not match or match.end() == pos:
            raise ValueError(f'cannot parse at {source[pos:pos + 20]!r}')
        tokens.append((match.lastgroup, match[match.lastgroup]))
        pos = match.end()
    index = 0

    def peek():
        return tokens[index] if index < len(tokens) else (None, None)

    def take(value=None):
        nonlocal index
        token = tokens[index]
        if value is not None and token[1] != value:
            raise ValueError(f'expected {value}, got {token[1]}')
        index += 1
        return token

    def lookup(name):
        if name in ('true', 'false', 'null'):
            return {'true': True, 'false': False, 'null': None}[name]
        value = context
        for part in name.split('.'):
            value = value.get(part) if isinstance(value, dict) else None
        return value

    def primary():
        kind, value = take()
        if kind == 'str':
            return value[1:-1].replace("''", "'")
        if kind == 'num':
            return float(value)
        if value == '!':
            return not truthy(primary())
        if value == '(':
            result = disjunction()
            take(')')
            return result
        if peek()[1] == '(':
            take('(')
            args = []
            while peek()[1] != ')':
                args.append(disjunction())
                if peek()[1] == ',':
                    take(',')
            take(')')
            return FUNCTIONS[value.lower()](*args)
        return lookup(value)

    def comparison():
        left = primary()
        while peek()[1] in ('==', '!='):
            op = take()[1]
            right = primary()
            left = equal(left, right) if op == '==' else not equal(left, right)
        return left

    def conjunction():
        left = comparison()
        while peek()[1] == '&&':
            take()
            right = comparison()
            left = right if truthy(left) else left
        return left

    def disjunction():
        left = conjunction()
        while peek()[1] == '||':
            take()
            right = conjunction()
            left = left if truthy(left) else right
        return left

    result = disjunction()
    if index != len(tokens):
        raise ValueError('trailing tokens')
    return result


def unwrap(text):
    text = text.strip()
    return text[3:-2] if text.startswith('${{') and text.endswith('}}') else text


def producer(event, actor, *, name='Continuous reader feedback', triggering=None, path=None):
    return {'name': name, 'event': event, 'conclusion': 'success', 'head_branch': 'main',
            'path': path or '.github/workflows/reader-feedback.lock.yml',
            'head_repository': {'full_name': REPO}, 'actor': {'login': actor},
            'triggering_actor': {'login': triggering or actor}, 'display_title': 'run'}


# Reviewer's reproduction: an Issue opened and a comment by a reader.
PUBLIC_RUNS = {
    'reader issue': producer('issues', 'reader'),
    'reader comment': producer('issue_comment', 'reader'),
    'owner rerun of a reader comment': producer('issue_comment', 'reader', triggering=OWNER),
    'non-owner revision request': producer('issue_comment', 'reader', name='Continuous PR revision',
                                           path='.github/workflows/pr-revision.lock.yml'),
}
TRUSTED_RUNS = {
    'schedule': producer('schedule', OWNER),
    'manual dispatch': producer('workflow_dispatch', 'collaborator'),
    'owner comment': producer('issue_comment', OWNER),
    'translation push': producer('push', 'github-actions[bot]', name='Continuous Korean translation',
                                 path='.github/workflows/korean-translation.lock.yml'),
}


class PublicOriginWorkflowTests(unittest.TestCase):
    def title(self, run):
        context = {'github': {'event_name': 'workflow_run', 'repository_owner': OWNER, 'repository': REPO,
                              'actor': 'github-actions[bot]', 'event': {'workflow_run': run}}}
        return evaluate(unwrap(workflow('reader-feedback-followup.yml')['run-name']), context)

    def merge_gate(self, title):
        # A completed run's workflow_run.name carries its run-name, like display_title
        # (DT run 49091911774); only path names the workflow file.
        followup = {'name': title, 'path': FOLLOWUP, 'event': 'workflow_run',
                    'conclusion': 'success', 'head_repository': {'full_name': REPO}, 'display_title': title}
        context = {'github': {'event_name': 'workflow_run', 'ref': 'refs/heads/main', 'repository': REPO,
                              'event': {'workflow_run': followup}}, 'needs': {}}
        return truthy(evaluate(workflow('translation-merge.yml')['jobs']['merge']['if'], context))

    def test_evaluator_reads_the_existing_titles(self):
        context = {'github': {'event_name': 'workflow_dispatch', 'actor': 'github-actions[bot]',
                              'event': {'inputs': {'pull_request': '9', 'retry_failed': 'false'}}}}
        run_name = unwrap(workflow('reader-feedback-followup.yml')['run-name'])
        self.assertEqual(evaluate(run_name, context), 'Recover PR #9 follow-up')
        context['github']['event']['inputs'] = {'retry_failed': 'false'}
        self.assertEqual(evaluate(run_name, context), 'Recover missing textbook verification')
        pr = producer('pull_request', 'reader', name='PR activity', path='.github/workflows/pr-activity.yml')
        pr['head_repository'] = {'full_name': 'reader/fork'}
        self.assertEqual(self.title(pr), 'PR activity (reader/fork) - run')
        self.assertFalse(self.merge_gate('PR activity (reader/fork) - run'))
        self.assertTrue(self.merge_gate(f'PR activity ({REPO}) - run'))
        self.assertTrue(self.merge_gate('Recover missing textbook verification'))
        # A closed-PR recovery may stem from a fork; its title must not pass either.
        self.assertFalse(self.merge_gate('Recover PR #9 follow-up'))

    def test_public_producer_gets_a_title_that_cannot_wake_merging(self):
        for label, run in PUBLIC_RUNS.items():
            with self.subTest(label):
                self.assertEqual(self.title(run), PUBLIC)
                self.assertFalse(self.merge_gate(self.title(run)))

    def test_trusted_producer_keeps_the_default_title_and_merge_gate(self):
        for label, run in TRUSTED_RUNS.items():
            with self.subTest(label):
                self.assertEqual(self.title(run), DEFAULT)
                self.assertTrue(self.merge_gate(DEFAULT))


class TriageGroupTests(unittest.TestCase):
    """The finished PR activity follow-up must not replace a queued App triage dispatch."""

    def group(self, source, event_name, **github):
        context = {'github': {'event_name': event_name, 'repository': REPO, 'run_id': '900', 'actor': OWNER,
                              'event': {}} | github}
        return evaluate(unwrap(source), context)

    def sources(self):
        lock = workflow('maintenance-triage.lock.yml')['concurrency']['group']
        text = (ROOT / '.github/workflows/maintenance-triage.md').read_text()
        front = yaml.load(text.split('---')[1], Loader=yaml.BaseLoader)
        self.assertEqual(front['concurrency']['group'], lock)
        return {'lock': lock, 'md': front['concurrency']['group']}

    def followup_run(self, title, **change):
        # Real payload shape (DT run 49091911774): name equals display_title.
        return {'name': title, 'display_title': title, 'path': FOLLOWUP, 'event': 'workflow_run',
                'conclusion': 'success', 'head_branch': 'main', 'head_repository': {'full_name': REPO}} | change

    def test_followup_runs_are_isolated_and_dispatch_keeps_the_shared_group(self):
        activity = f'PR activity ({REPO}) - Apply textbook-template v0.4.1 PR follow-up fixes'
        cases = [
            ('PR activity follow-up', 'workflow_run', self.followup_run(activity), 'maintenance-triage-ignored-900'),
            ('fork PR activity follow-up', 'workflow_run', self.followup_run('PR activity (reader/fork) - x'),
             'maintenance-triage-ignored-900'),
            ('public-event follow-up', 'workflow_run', self.followup_run(PUBLIC), 'maintenance-triage-ignored-900'),
            ('failed follow-up', 'workflow_run', self.followup_run(DEFAULT, conclusion='failure'), 'maintenance-triage-ignored-900'),
            ('other repository head', 'workflow_run', self.followup_run(DEFAULT, head_repository={'full_name': 'reader/fork'}),
             'maintenance-triage-ignored-900'),
            ('default follow-up', 'workflow_run', self.followup_run(DEFAULT), 'maintenance-triage'),
            ('publication', 'workflow_run', self.followup_run('Publish textbook', path='.github/workflows/pages.yml', event='push'),
             'maintenance-triage'),
        ]
        for name, source in self.sources().items():
            for label, event_name, run, expected in cases:
                with self.subTest(source=name, case=label):
                    self.assertEqual(self.group(source, event_name, event={'workflow_run': run}), expected)
            with self.subTest(source=name, case='App dispatch'):
                self.assertEqual(self.group(source, 'workflow_dispatch', actor='maokami-pl-textbook[bot]'),
                                 'maintenance-triage')


class PublicOriginPlanTests(unittest.TestCase):
    def translation(self, number, statuses):
        return {'number': number, 'state': 'open', 'user': {'login': 'github-actions[bot]'},
                'title': '[Korean translation] Chapter 1', 'labels': [], 'updated_at': '2026-12-01T00:00:00Z',
                'head': {'ref': f'translation-{number}', 'sha': f'head{number}', 'repo': {'full_name': REPO}},
                'base': {'ref': feedback.BASE, 'sha': 'base'}, '_statuses': statuses}

    def plan(self, run):
        stale = {'context': feedback.CONTEXT, 'state': 'pending', 'target_url': f'https://github.com/{REPO}/actions/runs/1'}
        prs = [self.translation(41, []), self.translation(42, [stale])]
        writes = []

        def api(path, data=None):
            if data is not None:
                writes.append(path)
                return {}
            if path.endswith('/status'):
                sha = path.split('/commits/')[1].split('/')[0]
                return {'statuses': next(pr['_statuses'] for pr in prs if pr['head']['sha'] == sha)}
            if path.endswith('/actions/runs/1'):
                return {'status': 'completed'}
            raise AssertionError(path)

        with TemporaryDirectory() as tmp:
            event, out = Path(tmp) / 'event', Path(tmp) / 'out'
            event.write_text(json.dumps({'workflow_run': run}))
            env = {'GITHUB_EVENT_NAME': 'workflow_run', 'GITHUB_EVENT_PATH': str(event), 'GITHUB_OUTPUT': str(out),
                   'GITHUB_RUN_ID': '500', 'PR_NUMBER': ''}
            with patch.dict(os.environ, env), patch.object(feedback, 'api', side_effect=api), \
                    patch.object(feedback, 'pages', return_value=prs), \
                    patch.object(feedback, 'blocked_proposals', return_value=[]), patch.object(feedback, 'notify'):
                feedback.main()
            outputs = dict(line.split('=', 1) for line in out.read_text().splitlines())
        return json.loads(outputs['matrix'])['include'], writes

    def test_public_producer_starts_no_verification(self):
        for label, run in PUBLIC_RUNS.items():
            with self.subTest(label):
                self.assertEqual(self.plan(run), ([], []))

    def test_trusted_producer_still_recovers_missing_and_stale_verification(self):
        for label, run in TRUSTED_RUNS.items():
            with self.subTest(label):
                matrix, writes = self.plan(run)
                self.assertEqual([m['number'] for m in matrix], [41, 42])
                self.assertEqual(writes, [f'repos/{REPO}/statuses/head41', f'repos/{REPO}/statuses/head42'])

    def test_public_producer_still_notifies_proposals(self):
        proposal = {'number': 7, 'state': 'open', 'user': {'login': 'github-actions[bot]'},
                    'labels': [{'name': 'reader proposal'}], 'title': 'Fix', 'base': {'ref': feedback.BASE, 'sha': 'b'},
                    'head': {'ref': 'p', 'sha': 'h', 'repo': {'full_name': REPO}}}
        with patch.object(feedback, 'pages', return_value=[proposal]), patch.object(feedback, 'notify') as notify, \
                patch.object(feedback, 'api', side_effect=AssertionError('no verification calls')), \
                patch.dict(os.environ, {'PR_NUMBER': ''}):
            result = feedback.plan_followup('workflow_run', {}, PUBLIC_RUNS['reader comment'],
                                            is_publish=False, revision=None)
        self.assertTrue(feedback.trusted_proposal(proposal))
        notify.assert_called_once_with(proposal)
        self.assertEqual(result['has_prs'], 'false')


if __name__ == '__main__':
    unittest.main()
