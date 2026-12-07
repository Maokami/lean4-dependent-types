#!/usr/bin/env python3
"""Set the repository secrets, variables, labels and settings that the textbook automation needs.

The owner runs this once with the GitHub CLI logged in as a repository admin:

    python3 scripts/setup_repository.py

Values are read interactively (secrets with hidden input) and passed to `gh` on standard
input, never as command-line arguments, and they are never printed. The script shows the
plan and asks for confirmation before changing anything. `--dry-run` stops after the plan.
`--publication` adds the Pages and Discussions variables; run it only after the repository
is public and Pages (source: GitHub Actions) and Discussions are enabled.

Exit status: 0 when every required setting exists afterwards, 1 when a required write failed
or a required name is missing (also for `--verify`) or the owner cancelled, 2 when a
precondition failed before any change, 130 on interruption. Branch protection is optional.
"""
import argparse
from dataclasses import dataclass, field
import getpass
import json
from pathlib import Path
import re
import subprocess
import sys

REFERENCE = 'Maokami/programming-languages'
DASHBOARD_TITLE = '[Maintenance] Issue·PR 정리 현황'
APP_INSTALL_URL = 'https://github.com/apps/maokami-pl-textbook/installations/new'
GISCUS_INSTALL_URL = 'https://github.com/apps/giscus'
# Shared with the PL book: one intake Worker and one Issues-only App serve every textbook.
INTAKE_APP_SETTINGS = 'https://github.com/settings/installations (maokami-pl-reader-intake → Configure)'
INTAKE_BOOK = 'lean4-dependent-types'
DEFAULT_SITE = 'https://maokami.github.io/lean4-dependent-types/'
# Same patterns as verso/study.py, which refuses to build the site with other values.
INTAKE_ENDPOINT = r'https://[a-z0-9-]+\.[a-z0-9-]+\.workers\.dev/submit'
INTAKE_SITEKEY = r'[A-Za-z0-9_-]{10,100}'
LABELS = {
    'textbook feedback': ('d93f0b', 'Reader correction or question about the textbook'),
    'reader proposal': ('0e8a16', 'Manuscript change proposed from reader feedback'),
    'close after publication': ('fbca04', 'Close after the fix is published on Pages'),
    'translation: retry': ('5319e7', 'Allow the closed Korean translation fingerprint again'),
}
PROTECTION = {
    'required_status_checks': {'strict': False, 'contexts': ['Textbook verification']},
    'enforce_admins': False,
    'required_pull_request_reviews': {'dismiss_stale_reviews': True,
                                      'require_code_owner_reviews': True,
                                      'required_approving_review_count': 0},
    'restrictions': None,
}


class SetupError(Exception):
    pass


def gh(*args, stdin=None, check=True):
    """Run gh; a value to store goes through stdin so it never appears in argv or logs."""
    result = subprocess.run(['gh', *args], input=stdin, capture_output=True, text=True)
    if check and result.returncode != 0:
        raise SetupError(f"gh {args[0]} {args[1] if len(args) > 1 else ''} failed: {result.stderr.strip()}")
    return result


@dataclass
class Action:
    kind: str            # secret, variable, label, issue, actions, protection
    name: str
    source: str          # where the value comes from (shown to the owner instead of the value)
    value: str = field(default='', repr=False)

    def describe(self):
        return f'{self.kind:<10} {self.name:<40} {self.source}'


def default_repo():
    try:
        url = subprocess.check_output(['git', 'remote', 'get-url', 'origin'], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return ''
    match = re.search(r'github\.com[:/]([^/]+/[^/.]+)', url)
    return match[1] if match else ''


def existing_names(kind, repo):
    out = gh(kind, 'list', '--repo', repo, '--json', 'name').stdout
    return {item['name'] for item in json.loads(out or '[]')}


def reference_variable(name, repo=REFERENCE):
    result = gh('variable', 'get', name, '--repo', repo, check=False)
    return result.stdout.strip() if result.returncode == 0 else ''


def ask_hidden(prompt, ask=None):
    return (ask or getpass.getpass)(prompt + ' (입력은 화면에 표시되지 않음, 건너뛰려면 Enter): ').strip()


def ask_text(prompt, default='', ask=None, shown=None):
    ask = ask or input
    label = default if shown is None else shown
    suffix = f' [기본값: {label}]' if default else ''
    answer = ask(f'{prompt}{suffix} (건너뛰려면 -): ').strip()
    if answer == '-':
        return ''
    return answer or default


def plan_automation(repo, secrets, variables, ask=None, ask_secret=None):
    actions = []
    print('\n[1/4] Secrets · 값은 저장소 Actions secret으로만 저장한다.')
    if 'ANTHROPIC_API_KEY' in secrets:
        print('  ANTHROPIC_API_KEY: 이미 있음. 바꾸려면 새 키를 입력한다.')
    key = ask_hidden('  Anthropic API 키 (console.anthropic.com → API Keys, sk-ant-…)', ask_secret)
    if key:
        if not key.startswith('sk-ant-'):
            raise SetupError('Anthropic API 키는 sk-ant- 로 시작해야 한다.')
        actions.append(Action('secret', 'ANTHROPIC_API_KEY', '직접 입력', key))
    pem_path = ask_text('  GitHub App 개인 키 PEM 파일 경로 (App 설정 → Private keys에서 내려받은 .pem)', ask=ask)
    if pem_path:
        pem = Path(pem_path).expanduser().read_text()
        if '-----BEGIN' not in pem or 'PRIVATE KEY-----' not in pem:
            raise SetupError(f'{pem_path}: PEM 개인 키 형식이 아니다.')
        actions.append(Action('secret', 'TEXTBOOK_APP_PRIVATE_KEY', f'파일 {Path(pem_path).name}', pem))

    print('\n[2/4] Variables')
    client = reference_variable('TEXTBOOK_APP_CLIENT_ID')
    client = ask_text('  GitHub App Client ID (Enter면 PL 저장소 값을 그대로 복사)', client, ask, shown='PL 저장소 값')
    if client:
        actions.append(Action('variable', 'TEXTBOOK_APP_CLIENT_ID', 'PL 저장소와 같은 App', client))
    credits = reference_variable('GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS') or '500'
    credits = ask_text('  gh-aw 하루 AI 크레딧 상한 (1 AIC = USD 0.01)', credits, ask)
    if credits:
        if not credits.isdecimal():
            raise SetupError('하루 크레딧 상한은 숫자여야 한다.')
        actions.append(Action('variable', 'GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS', 'PL과 같은 상한', credits))
    # Keep an existing mode unless the owner types a different one: a later --publication run
    # must not turn manual or off back into auto by an Enter.
    current = ''
    if 'TEXTBOOK_AI_MODE' in variables:
        current = reference_variable('TEXTBOOK_AI_MODE', repo)
        if not current:
            # Never treat an unreadable existing setting as unset: Enter would then write auto.
            raise SetupError('기존 TEXTBOOK_AI_MODE 값을 읽지 못했다. 아무것도 바꾸지 않았다. '
                             f'gh variable get TEXTBOOK_AI_MODE --repo {repo}로 권한과 네트워크를 확인한 뒤 다시 실행한다.')
    mode = ask_text('  AI 실행 방식 TEXTBOOK_AI_MODE (auto=자동, manual=사람이 시작한 실행만, off=모두 정지)'
                    + (f', 현재 {current}' if current else ''), current or 'auto', ask)
    if mode not in ('', 'auto', 'manual', 'off'):
        raise SetupError('TEXTBOOK_AI_MODE는 auto, manual, off 중 하나다.')
    if mode and mode != current:
        actions.append(Action('variable', 'TEXTBOOK_AI_MODE', f'{current or "(없음)"} → {mode}', mode))
    elif current:
        print(f'  TEXTBOOK_AI_MODE는 현재 값 {current}를 유지한다.')
    if 'MAINTENANCE_ISSUE' not in variables:
        actions.append(Action('issue', DASHBOARD_TITLE, '대시보드 Issue를 찾거나 새로 만든다 → MAINTENANCE_ISSUE'))

    print('\n[3/4] Labels와 Actions 설정')
    present = {item['name'] for item in json.loads(gh('label', 'list', '--repo', repo, '--limit', '200',
                                                      '--json', 'name').stdout or '[]')}
    for name in LABELS:
        if name not in present:
            actions.append(Action('label', name, '새 라벨'))
    actions.append(Action('actions', 'workflow permissions', '기본 read, Actions의 PR 생성·승인 허용 (PL과 같음)'))
    if ask_text('  main 브랜치 보호를 PL과 같게 설정할까? (y/n, 비공개 저장소는 GitHub Pro 이상 필요)', 'y', ask) == 'y':
        actions.append(Action('protection', 'main', '필수 검사 Textbook verification, Code Owners 리뷰, 오래된 승인 무효화'))
    return actions


def plan_publication(repo, variables=(), ask=None):
    print('\n[4/4] 게시와 Discussions (저장소 공개, Pages·Discussions 활성 이후)')
    actions = [Action('variable', 'PAGES_ENABLED', 'Pages 배포 켜기', 'true')]
    site = ask_text('  게시 주소 BOOK_SITE_URL (기본 주소면 Enter)', '', ask)
    if site:
        if not site.startswith('https://'):
            raise SetupError('BOOK_SITE_URL은 https:// 주소여야 한다.')
        site = site.rstrip('/') + '/'
        actions.append(Action('variable', 'BOOK_SITE_URL', '직접 입력', site))
    else:
        site = reference_variable('BOOK_SITE_URL', repo) if 'BOOK_SITE_URL' in variables else ''
    # The shared Worker accepts only the maokami.github.io origin and this book's fixed path.
    custom_domain = bool(site) and site.rstrip('/') + '/' != DEFAULT_SITE
    if custom_domain and {'READER_INTAKE_ENDPOINT', 'READER_INTAKE_SITEKEY'} & set(variables):
        raise SetupError(f'게시 주소 {site}는 공유 접수 Worker가 받지 않는 Origin이다. 먼저 '
                         f'gh variable delete READER_INTAKE_ENDPOINT --repo {repo}와 '
                         f'gh variable delete READER_INTAKE_SITEKEY --repo {repo}로 접수 변수를 하나씩 지운다.')
    owner, name = repo.split('/')
    query = ('query($o:String!,$n:String!){repository(owner:$o,name:$n){id hasDiscussionsEnabled '
             'discussionCategories(first:25){nodes{id name slug}}}}')
    data = json.loads(gh('api', 'graphql', '-f', f'query={query}', '-f', f'o={owner}', '-f', f'n={name}').stdout)
    repository = data['data']['repository']
    if not repository['hasDiscussionsEnabled']:
        raise SetupError('Discussions가 꺼져 있다. Settings → General → Features → Discussions를 켠 뒤 다시 실행한다.')
    nodes = repository['discussionCategories']['nodes']
    questions = next((n['id'] for n in nodes if n.get('slug') == 'q-a'), None)
    chapters = next((n['id'] for n in nodes if n['name'] == 'General'), None)
    if not (questions and chapters):
        raise SetupError('Discussions에 Q&A(slug q-a)와 General 범주가 모두 있어야 한다. '
                         'Discussions → Categories에서 확인한 뒤 다시 실행한다.')
    actions.append(Action('variable', 'DISCUSSIONS_REPO_ID', 'GraphQL에서 읽은 저장소 ID', repository['id']))
    actions.append(Action('variable', 'DISCUSSIONS_CATEGORY_ID', 'GraphQL에서 읽은 Q&A 범주 ID', questions))
    actions.append(Action('variable', 'DISCUSSIONS_CHAPTER_CATEGORY_ID', 'GraphQL에서 읽은 General 범주 ID', chapters))
    ready = ask_text(f'  공유 접수 Worker의 BOOKS에 {INTAKE_BOOK}가 배포됐고 maokami-pl-reader-intake App에 '
                     '이 저장소를 추가했나? (y/n)', 'n', ask)
    if ready == 'y' and custom_domain:
        print(f'  경고: 공유 접수 Worker는 {DEFAULT_SITE}에서 온 요청만 받는다. 사용자 도메인({site})에서는 '
              '접수가 거절되므로 접수 변수를 등록하지 않는다. 작성 창은 GitHub 작성 화면으로 연결된다.')
    elif ready == 'y':
        endpoint, sitekey = (reference_variable(name) for name in ('READER_INTAKE_ENDPOINT', 'READER_INTAKE_SITEKEY'))
        if not (re.fullmatch(INTAKE_ENDPOINT, endpoint) and re.fullmatch(INTAKE_SITEKEY, sitekey)):
            raise SetupError(f'{REFERENCE}의 READER_INTAKE_ENDPOINT·READER_INTAKE_SITEKEY가 없거나 '
                             '사이트 빌드가 받는 형식(…workers.dev/submit, site key)이 아니다.')
        actions.append(Action('variable', 'READER_INTAKE_ENDPOINT', 'PL 저장소와 같은 공유 Worker', endpoint))
        actions.append(Action('variable', 'READER_INTAKE_SITEKEY', 'PL 저장소와 같은 Turnstile 위젯', sitekey))
    return actions


def find_dashboard(repo):
    out = gh('issue', 'list', '--repo', repo, '--state', 'open', '--search', f'"{DASHBOARD_TITLE}" in:title',
             '--json', 'number,title').stdout
    return next((item['number'] for item in json.loads(out or '[]') if item['title'] == DASHBOARD_TITLE), None)


def apply(action, repo):
    if action.kind == 'secret':
        gh('secret', 'set', action.name, '--repo', repo, stdin=action.value)
    elif action.kind == 'variable':
        gh('variable', 'set', action.name, '--repo', repo, stdin=action.value)
    elif action.kind == 'label':
        color, description = LABELS[action.name]
        gh('label', 'create', action.name, '--repo', repo, '--color', color, '--description', description)
    elif action.kind == 'issue':
        number = find_dashboard(repo)
        if number is None:
            url = gh('issue', 'create', '--repo', repo, '--title', DASHBOARD_TITLE, '--body-file', '-',
                     stdin='Continuous issue and PR triage가 이 본문을 갱신한다. 제목을 바꾸지 않는다.\n').stdout
            number = int(url.strip().rsplit('/', 1)[1])
        gh('variable', 'set', 'MAINTENANCE_ISSUE', '--repo', repo, stdin=str(number))
        return f'MAINTENANCE_ISSUE = #{number}'
    elif action.kind == 'actions':
        gh('api', '-X', 'PUT', f'repos/{repo}/actions/permissions/workflow', '--input', '-',
           stdin=json.dumps({'default_workflow_permissions': 'read', 'can_approve_pull_request_reviews': True}))
    elif action.kind == 'protection':
        gh('api', '-X', 'PUT', f'repos/{repo}/branches/main/protection', '--input', '-',
           stdin=json.dumps(PROTECTION))
    return 'done'


REQUIRED_SECRETS = ('ANTHROPIC_API_KEY', 'TEXTBOOK_APP_PRIVATE_KEY')
REQUIRED_VARIABLES = ('TEXTBOOK_APP_CLIENT_ID', 'MAINTENANCE_ISSUE', 'GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS')
PUBLICATION_VARIABLES = ('PAGES_ENABLED', 'DISCUSSIONS_REPO_ID', 'DISCUSSIONS_CATEGORY_ID',
                         'DISCUSSIONS_CHAPTER_CATEGORY_ID')
OPTIONAL_KINDS = {'protection'}  # Branch protection needs GitHub Pro on a private repository.


def verify(repo, publication=False):
    """Print the names that exist and return the required names that are missing."""
    secrets, variables = existing_names('secret', repo), existing_names('variable', repo)
    print('\n확인 · 이름만 표시한다.')
    print('  secrets  :', ', '.join(sorted(secrets)) or '(없음)')
    print('  variables:', ', '.join(sorted(variables)) or '(없음)')
    missing = []
    for kind, names, present in (('secret', REQUIRED_SECRETS, secrets), ('variable', REQUIRED_VARIABLES, variables),
                                 ('variable', PUBLICATION_VARIABLES if publication else (), variables)):
        for name in names:
            print(f'  {"✓" if name in present else "✗"} {kind} {name}')
            if name not in present:
                missing.append(name)
    return missing


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--repo', help='owner/name (기본: origin 원격)')
    parser.add_argument('--dry-run', action='store_true', help='계획만 보여 주고 바꾸지 않는다')
    parser.add_argument('--publication', action='store_true', help='Pages·Discussions 변수까지 설정한다')
    parser.add_argument('--verify', action='store_true', help='설정된 이름만 확인한다')
    args = parser.parse_args(argv)
    args.repo = args.repo or default_repo()
    if not re.fullmatch(r'[\w.-]+/[\w.-]+', args.repo or ''):
        parser.error('--repo owner/name을 지정한다')
    try:
        permission = json.loads(gh('repo', 'view', args.repo, '--json', 'viewerPermission').stdout)['viewerPermission']
        if permission != 'ADMIN':
            raise SetupError(f'{args.repo}의 관리자 권한이 필요하다(현재 {permission}). gh auth login을 확인한다.')
        if args.verify:
            missing = verify(args.repo, args.publication)
            if missing:
                print('\n필수 설정이 빠졌다: ' + ', '.join(missing), file=sys.stderr)
                return 1
            return 0
        print(f'저장소 {args.repo} 설정 계획을 만든다. 아무것도 바꾸기 전에 확인을 받는다.')
        actions = plan_automation(args.repo, existing_names('secret', args.repo), existing_names('variable', args.repo))
        if args.publication:
            actions += plan_publication(args.repo, existing_names('variable', args.repo))
        print('\n설정할 항목 (값은 표시하지 않는다)')
        for action in actions:
            print('  ' + action.describe())
        print('\n브라우저에서 할 일 (owner 계정, 새 App·Worker는 만들지 않는다)')
        print(f'  - 공유 자동화 App maokami-pl-textbook의 설치 범위에 {args.repo}를 추가한다 → {APP_INSTALL_URL}')
        if args.publication:
            print(f'  - 장 토론 댓글용 giscus App을 {args.repo}에 설치한다 → {GISCUS_INSTALL_URL}')
            print(f'  - 사이트 안 접수를 켤 때: 공유 접수 App maokami-pl-reader-intake의 Repository access에 '
                  f'{args.repo}를 추가한다 → {INTAKE_APP_SETTINGS}')
        if args.dry_run or not actions:
            print('\n변경하지 않았다.')
            return 0
        if input('\n위 항목을 적용할까? 정확히 yes를 입력한다: ').strip() != 'yes':
            print('취소했다. 변경하지 않았다.')
            return 1
        failed = []
        for action in actions:
            try:
                print(f'  ✓ {action.kind} {action.name}: {apply(action, args.repo)}')
            except SetupError as error:
                optional = action.kind in OPTIONAL_KINDS
                print(f'  {"!" if optional else "✗"} {action.kind} {action.name}: {error}'
                      + (' (선택 항목, 계속한다)' if optional else ''))
                if not optional:
                    failed.append(action.name)
        missing = verify(args.repo, args.publication)
        if failed or missing:
            print('\n필수 설정이 끝나지 않았다. 실패: ' + (', '.join(failed) or '없음')
                  + ' · 빠짐: ' + (', '.join(missing) or '없음'), file=sys.stderr)
            return 1
    except SetupError as error:
        print(f'중단: {error}', file=sys.stderr)
        return 2
    except (KeyboardInterrupt, EOFError):
        print('\n중단했다. 이미 적용한 항목은 위에 표시했다.', file=sys.stderr)
        return 130
    print('\n다음: docs/repository-setup.ko.md의 「설정 후 확인」을 따른다.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
