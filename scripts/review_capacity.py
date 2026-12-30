"""Choose automated or manual review before starting a metered agent."""
import json
import os
import subprocess
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

from reader_feedback import REPO, api, collect, event_activity_issue, event_qualifies

GUIDE = f'https://github.com/{REPO}/blob/main/docs/review-recovery.ko.md'
FAILURE_HOLD_WINDOW = timedelta(hours=24)
DAILY_AUTOMATIC_RUN_LIMITS = {
    'korean-translation': 6,
    'reader-feedback': 6,
    'maintenance-triage': 12,
}
DAILY_HISTORY_REQUEST_LIMIT = 32
DAILY_HISTORY_LOOKBACK = timedelta(days=1)
CLAUDE_EXECUTION_STEP = 'Execute Claude Code CLI'
HISTORY_UNAVAILABLE = ('Actions run history is unavailable. '
                       'Check GitHub status, API rate limits and actions:read access.')
ANTHROPIC_MODELS_URL = 'https://api.anthropic.com/v1/models?limit=1'
ANTHROPIC_API_VERSION = '2023-06-01'
ANTHROPIC_PREFLIGHT_TIMEOUT_SECONDS = 5
OAUTH_TOKEN_MISMATCH = (
    'ANTHROPIC_API_KEY uses an OAuth token prefix (sk-ant-oat*), which the Anthropic API rejects. '
    'Configure an Anthropic Console API key instead.'
)
MALFORMED_API_KEY = (
    'ANTHROPIC_API_KEY contains whitespace or non-ASCII characters. '
    'Re-save the raw Anthropic Console API key without spaces or newlines.'
)
AGENT_CHECKS = """query($ids: [ID!]!) {
  nodes(ids: $ids) {
    ... on CheckSuite {
      id
      status
      checkRuns(first: 1, filterBy: {checkName: "agent"}) {
        nodes { conclusion }
      }
    }
  }
}"""


def actions_timestamp(value: str) -> datetime:
    return datetime.fromisoformat(value.replace('Z', '+00:00'))


def anthropic_key_problem(env, *, opener=None) -> str | None:
    """Validate ANTHROPIC_API_KEY when present in env without logging any secret bytes."""
    if 'ANTHROPIC_API_KEY' not in env:
        return None
    raw_key = env.get('ANTHROPIC_API_KEY') or ''
    if not raw_key:
        return 'No Claude API credential is configured.'
    if not raw_key.isascii() or any(ch.isspace() for ch in raw_key):
        return MALFORMED_API_KEY
    if raw_key.startswith('sk-ant-oat'):
        return OAUTH_TOKEN_MISMATCH
    open_url = urllib.request.urlopen if opener is None else opener
    request = urllib.request.Request(
        ANTHROPIC_MODELS_URL,
        headers={
            'x-api-key': raw_key,
            'anthropic-version': ANTHROPIC_API_VERSION,
            'accept': 'application/json',
        },
        method='GET',
    )
    try:
        with open_url(request, timeout=ANTHROPIC_PREFLIGHT_TIMEOUT_SECONDS) as response:
            status = getattr(response, 'status', 200)
            if status in (401, 403):
                return (f'Anthropic API key preflight failed with HTTP {status} on /v1/models. '
                        'Rotate or verify ANTHROPIC_API_KEY.')
    except urllib.error.HTTPError as exc:
        code = exc.code
        try:
            exc.close()
        except Exception:
            pass
        if code in (401, 403):
            return (f'Anthropic API key preflight failed with HTTP {code} on /v1/models. '
                    'Rotate or verify ANTHROPIC_API_KEY.')
    except (urllib.error.URLError, TimeoutError, OSError):
        # Transient network issues do not prove an invalid key; let normal retry semantics apply.
        return None
    return None


def infra_start_failure(run_id, *, read=None):
    read = api if read is None else read
    jobs = read(f'repos/{REPO}/actions/runs/{int(run_id)}/jobs?per_page=100')['jobs']
    failures = [(j['name'], s['name']) for j in jobs if j['conclusion'] == 'failure'
                for s in j.get('steps', []) if s['conclusion'] == 'failure']
    startup = {('agent', 'Download container images'), ('agent', 'Set up job')}
    return (any(failure in startup for failure in failures)
            and all(f in startup or f == ('conclusion', 'Handle agent failure') for f in failures)
            and all(j['name'] in ('agent', 'conclusion') for j in jobs if j['conclusion'] == 'failure'))


def feedback_unblocks_failure_hold(run: dict, env, read) -> datetime | None:
    """Return failed_created when unreviewed feedback exists after the failed run, else None."""
    created_raw = run.get('created_at')
    if not created_raw:
        return None
    failed_created = actions_timestamp(created_raw)
    event_path = env.get('GITHUB_EVENT_PATH')
    if not event_path:
        return None
    try:
        event = json.loads(Path(event_path).read_text(encoding='utf-8'))
    except (OSError, ValueError, TypeError):
        return None
    if not isinstance(event, dict):
        return None
    event_name = env.get('GITHUB_EVENT_NAME', '')
    if event_name not in ('issues', 'issue_comment', 'schedule', 'workflow_dispatch'):
        return None
    if not event_qualifies(event_name, event):
        return None
    active_issue = None
    if event_name in ('issues', 'issue_comment'):
        active_issue = event_activity_issue(event_name, event)
        if active_issue is None or active_issue[1] <= failed_created:
            return None
    if collect(after=failed_created, active_event_issue=active_issue, read=read):
        return failed_created
    return None


def recent_failure_hold(
    workflow: str,
    head_sha: str,
    now: datetime,
    *,
    read=None,
) -> tuple[dict, datetime] | None:
    """Return the failed run and hold expiry for this revision, or None."""
    read = api if read is None else read
    # A skipped/noop success must not mask a failed model run.
    since = now - FAILURE_HOLD_WINDOW
    page = 1
    while True:
        runs = read(f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=50&page={page}')['workflow_runs']
        for run in runs:
            created = actions_timestamp(run['created_at'])
            if created < since:
                return None
            if (run['conclusion'] == 'failure' and run['head_sha'] == head_sha
                    and not infra_start_failure(run['id'], read=read)):
                return run, created + FAILURE_HOLD_WINDOW
        if len(runs) < 50:
            return None
        page += 1


def human_dispatch(event: str | None, actor: str) -> bool:
    return event == 'workflow_dispatch' and human_actor(actor)


def human_actor(actor: str) -> bool:
    return bool(actor) and not actor.endswith('[bot]')


def automatic_agent_attempts(run, midnight, read):
    """Yield attempts that reached Claude today, including failed model steps."""
    run_path = f'repos/{REPO}/actions/runs/{int(run["id"])}'
    last_attempt = int(run['run_attempt'])
    # Whole-workflow concurrency keeps an in-progress attempt from racing this gate.
    # Earlier attempts of a re-run may still contain today's model step.
    completed_attempts = last_attempt if run['status'] == 'completed' else last_attempt - 1
    for attempt in range(1, completed_attempts + 1):
        attempt_path = f'{run_path}/attempts/{attempt}'
        if attempt == 1:
            if human_dispatch(run['event'], run['actor']['login']):
                continue
        else:
            record = read(attempt_path)
            actor = record['triggering_actor']['login']
            if human_actor(actor):
                continue
        jobs = read(f'{attempt_path}/jobs?per_page=100')['jobs']
        if any(step['name'] == CLAUDE_EXECUTION_STEP
               and step['conclusion'] != 'skipped'
               and step['started_at']
               and actions_timestamp(step['started_at']) >= midnight
               for job in jobs if job['name'] == 'agent' for step in job['steps']):
            yield attempt


def runs_with_possible_agent(runs, read):
    # A completed single-attempt suite can rule out pending-run cancellations
    # and skipped agents in one request. Re-runs still need per-attempt jobs.
    suites = {run['check_suite_node_id'] for run in runs
              if run['run_attempt'] == 1 and run['status'] == 'completed'
              and run.get('check_suite_node_id')}
    without_agent = set()
    if suites:
        result = read('graphql', {'query': AGENT_CHECKS, 'variables': {'ids': sorted(suites)}})
        if not isinstance(result, dict) or result.get('errors'):
            raise ValueError('Cannot read Actions check suites')
        for suite in result['data']['nodes']:
            if suite and suite['status'] == 'COMPLETED':
                checks = suite['checkRuns']['nodes']
                if not checks or checks[0]['conclusion'] == 'SKIPPED':
                    without_agent.add(suite['id'])
    for run in runs:
        if run.get('check_suite_node_id') not in without_agent:
            yield run


def bounded_daily_history():
    remaining = DAILY_HISTORY_REQUEST_LIMIT

    def read(path, payload=None):
        nonlocal remaining
        if remaining == 0:
            raise ValueError('Daily history request limit reached')
        remaining -= 1
        return api(path) if payload is None else api(path, payload)

    return read


def daily_limit_reached(workflow, midnight, limit, read):
    # Include yesterday's queued runs and the reconciler's cross-midnight
    # retries (it only requests retries of runs created within six hours).
    oldest = midnight - DAILY_HISTORY_LOOKBACK
    count = 0
    page = 1
    seen_runs = set()
    while True:
        # The unfiltered list avoids the search index delay for recent runs.
        path = f'repos/{REPO}/actions/workflows/{workflow}.lock.yml/runs?per_page=100&page={page}'
        runs = read(path)['workflow_runs']
        candidates = []
        reached_oldest = False
        for run in runs:
            if actions_timestamp(run['created_at']) < oldest:
                reached_oldest = True
                break
            if actions_timestamp(run['updated_at']) < midnight:
                continue
            # New queued runs may shift an already-read run onto the next page.
            if run['id'] in seen_runs:
                continue
            seen_runs.add(run['id'])
            candidates.append(run)
        for run in runs_with_possible_agent(candidates, read):
            for _ in automatic_agent_attempts(run, midnight, read):
                count += 1
                if count >= limit:
                    return True
        if reached_oldest or len(runs) < 100:
            return False
        page += 1


def hold_decision(workflow, env, now) -> tuple[str | None, str]:
    """Return (hold_reason, hold_since_iso).

    hold_since_iso is non-empty only when reader-feedback unblocked a recent
    failed run due to newer unreviewed feedback, so reader_feedback.py filters
    out held older items during collection.
    """
    # auto: events, schedules and people may start the model.
    # manual: only a person (Run workflow, a human re-run, an owner /revise request) may.
    # Any other value, such as off, stops every model call.
    mode = env.get('TEXTBOOK_AI_MODE', '') or 'auto'
    if mode not in ('auto', 'manual'):
        return f'TEXTBOOK_AI_MODE={mode}. Use the manual review queue.', ''
    if env.get('HAS_KEY') != 'true':
        return 'No Claude API credential is configured.', ''
    key_problem = anthropic_key_problem(env)
    if key_problem is not None:
        return key_problem, ''
    if workflow == 'pr-revision':
        return None, ''  # Each admitted request is an explicit owner retry, not a timer.
    limit = DAILY_AUTOMATIC_RUN_LIMITS.get(workflow)
    retry = int(env.get('GITHUB_RUN_ATTEMPT', '1')) > 1
    by_person = (human_actor(env.get('GITHUB_TRIGGERING_ACTOR', '')) if retry
                 else human_dispatch(env.get('GITHUB_EVENT_NAME'), env.get('GITHUB_ACTOR', '')))
    if mode == 'manual' and not by_person:
        return 'TEXTBOOK_AI_MODE=manual. Automatic events wait; start the workflow with Run workflow.', ''
    automatic_retry = limit and retry
    if automatic_retry:
        if by_person:
            return None, ''
    elif by_person:
        return None, ''
    read = bounded_daily_history() if limit else api
    hold_since = ''
    try:
        failure = recent_failure_hold(workflow, env['GITHUB_SHA'], now, read=read)
        if failure is not None:
            run, _ = failure
            unblocked_since = (
                feedback_unblocks_failure_hold(run, env, read)
                if workflow == 'reader-feedback'
                else None
            )
            if unblocked_since is not None:
                hold_since = unblocked_since.isoformat()
            else:
                return f'This workflow failed on this revision during the past 24 hours ({run["html_url"]}).', ''
        if limit:
            midnight = now.astimezone(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
            if automatic_retry:
                original = read(f'repos/{REPO}/actions/runs/{int(env["GITHUB_RUN_ID"])}')
                if actions_timestamp(original['created_at']) < midnight - DAILY_HISTORY_LOOKBACK:
                    return 'The original run is outside the automatic history window. Use a manual dispatch.', ''
            if daily_limit_reached(workflow, midnight, limit, read):
                return f'UTC daily automatic run limit ({limit}) reached. Automatic review can resume after 00:00 UTC.', ''
    except subprocess.CalledProcessError:
        return HISTORY_UNAVAILABLE, ''
    except (KeyError, TypeError, ValueError):
        if limit is None:
            raise
        return HISTORY_UNAVAILABLE, ''
    return None, hold_since


def hold_reason(workflow, env, now):
    return hold_decision(workflow, env, now)[0]


def manual_queue(workflow):
    repo = 'https://github.com/' + REPO
    if workflow == 'reader-feedback':
        try:
            items = collect()
        except (subprocess.CalledProcessError, RuntimeError, ValueError):
            return f'Queue lookup unavailable. [Open corrections on GitHub]({repo}/issues?q=is%3Aopen+label%3A%22textbook+feedback%22).'
        links = [f'- [{item["kind"]} #{item["number"]}]({item["url"]}) · revision `{item["key"][:12]}`' for item in items]
        return f'Pending feedback ({len(items)})' + ('\n\n' + '\n'.join(links) if links else '')
    if workflow == 'korean-translation':
        return f'[Translation queue and offline commands]({repo}/blob/main/docs/korean-translation.ko.md)'
    if workflow == 'maintenance-triage':
        return (f'[Maintainer dashboard]({repo}/issues?q=is%3Aissue+is%3Aopen+in%3Atitle+%22%5BMaintenance%5D%22)'
                f' · [Open proposals]({repo}/pulls)')
    return f'[Open corrections]({repo}/issues?q=is%3Aopen+label%3A%22textbook+feedback%22)'


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('workflow', choices=['reader-feedback', 'reader-correction', 'maintenance-triage', 'korean-translation', 'pr-revision'])
    workflow = parser.parse_args().workflow
    reason, hold_since = hold_decision(workflow, os.environ, datetime.now(timezone.utc))
    with Path(os.environ['GITHUB_OUTPUT']).open('a') as out:
        print('ready=' + str(reason is None).lower(), file=out)
        if hold_since:
            print('hold_since=' + hold_since, file=out)
    if reason:
        if workflow in DAILY_AUTOMATIC_RUN_LIMITS:
            print(reason)
        with Path(os.environ['GITHUB_STEP_SUMMARY']).open('a') as summary:
            print(f'**Manual review available** · {reason}\n\n{manual_queue(workflow)}\n\n'
                  f'[Open the queue and recovery options]({GUIDE}). Feedback remains on GitHub.', file=summary)


if __name__ == '__main__':
    main()
