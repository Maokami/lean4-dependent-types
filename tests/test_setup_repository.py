from pathlib import Path
import io
import json
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import setup_repository as setup

KEY = 'sk-ant-api03-SECRETVALUE'
PEM = '-----BEGIN RSA PRIVATE KEY-----\nPEMSECRET\n-----END RSA PRIVATE KEY-----\n'
CLIENT = 'Iv23TESTCLIENT'
ENDPOINT = 'https://shared-intake.example.workers.dev/submit'
SITEKEY = '0x4AAAASHAREDSITEKEY'


class FakeGh:
    """Records every gh call; answers the read-only queries the script makes."""

    def __init__(self, permission='ADMIN', secrets=(), variables=(), labels=(), discussions=True, fail=(), values=None):
        self.values = values or {}  # this repository's current variable values
        self.calls = []
        self.permission, self.secrets, self.variables = permission, set(secrets), set(variables)
        self.labels, self.discussions, self.fail = labels, discussions, set(fail)

    def __call__(self, argv, input=None, capture_output=True, text=True):
        self.calls.append((argv, input))
        args = argv[1:]
        out = ''
        if args[:2] in (['secret', 'set'], ['variable', 'set']):
            if args[2] in self.fail:
                return subprocess.CompletedProcess(argv, 1, '', 'HTTP 500')
            (self.secrets if args[0] == 'secret' else self.variables).add(args[2])
        elif args[:3] == ['api', '-X', 'PUT'] and args[3].endswith('/protection') and 'protection' in self.fail:
            return subprocess.CompletedProcess(argv, 1, '', 'Upgrade to GitHub Pro')
        if args[:2] == ['repo', 'view']:
            out = json.dumps({'viewerPermission': self.permission})
        elif args[:2] in (['secret', 'list'], ['variable', 'list']):
            names = self.secrets if args[0] == 'secret' else self.variables
            out = json.dumps([{'name': n} for n in names])
        elif args[:2] == ['variable', 'get'] and args[-1] == 'o/r':
            if args[2] in self.fail:
                return subprocess.CompletedProcess(argv, 1, '', 'HTTP 502')
            out = self.values.get(args[2], '')
        elif args[:2] == ['variable', 'get']:
            out = {'TEXTBOOK_APP_CLIENT_ID': CLIENT, 'GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS': '500',
                   'READER_INTAKE_ENDPOINT': ENDPOINT, 'READER_INTAKE_SITEKEY': SITEKEY}.get(args[2], '')
        elif args[:2] == ['label', 'list']:
            out = json.dumps([{'name': n} for n in self.labels])
        elif args[:2] == ['issue', 'list']:
            out = '[]'
        elif args[:2] == ['issue', 'create']:
            out = 'https://github.com/o/r/issues/7\n'
        elif args[:2] == ['api', 'graphql']:
            out = json.dumps({'data': {'repository': {'id': 'R_1', 'hasDiscussionsEnabled': self.discussions,
                              'discussionCategories': {'nodes': [{'id': 'DIC_qa', 'name': 'Q&A', 'slug': 'q-a'}, {'id': 'DIC_gen', 'name': 'General', 'slug': 'general'}]}}}})
        return subprocess.CompletedProcess(argv, 0, out, '')

    def writes(self):
        return [(argv, value) for argv, value in self.calls
                if argv[1] in ('secret', 'variable', 'label', 'issue') and argv[2] in ('set', 'create')
                or argv[1:3] == ['api', '-X']]


def run(fake, answers, secret_answers=(), args=()):
    answers, secret_answers = iter(answers), iter(secret_answers)
    out = io.StringIO()
    with patch.object(setup.subprocess, 'run', fake), \
            patch('builtins.input', lambda prompt='': next(answers)), \
            patch.object(setup.getpass, 'getpass', lambda prompt='': next(secret_answers)), \
            redirect_stdout(out):
        code = setup.main(['--repo', 'o/r', *args])
    return code, out.getvalue()


class SetupRepositoryTests(unittest.TestCase):
    def setUp(self):
        self.pem = tempfile.NamedTemporaryFile('w', suffix='.pem', delete=False)
        self.pem.write(PEM)
        self.pem.close()

    def tearDown(self):
        Path(self.pem.name).unlink()

    def test_values_go_through_stdin_and_are_never_printed(self):
        fake = FakeGh()
        # PEM path, client id, credits, mode, protection, confirmation
        code, out = run(fake, [self.pem.name, '', '', '', 'y', 'yes'], [KEY])
        self.assertEqual(code, 0)
        for argv, _ in fake.calls:
            for value in (KEY, 'PEMSECRET', CLIENT):
                self.assertNotIn(value, ' '.join(argv))
        for value in (KEY, 'PEMSECRET', CLIENT):
            self.assertNotIn(value, out)
        stored = {argv[3]: value for argv, value in fake.writes() if argv[1] in ('secret', 'variable')}
        self.assertEqual(stored['ANTHROPIC_API_KEY'], KEY)
        self.assertEqual(stored['TEXTBOOK_APP_PRIVATE_KEY'], PEM)
        self.assertEqual(stored['TEXTBOOK_APP_CLIENT_ID'], CLIENT)
        self.assertEqual(stored['MAINTENANCE_ISSUE'], '7')
        created = [argv[3] for argv, _ in fake.writes() if argv[1:3] == ['label', 'create']]
        self.assertEqual(created, list(setup.LABELS))
        puts = [argv[4] for argv, _ in fake.writes() if argv[1:3] == ['api', '-X']]
        self.assertEqual(puts, ['repos/o/r/actions/permissions/workflow', 'repos/o/r/branches/main/protection'])

    def test_nothing_changes_without_yes(self):
        fake = FakeGh()
        code, out = run(fake, [self.pem.name, '', '', '', 'n', 'y'], [KEY])
        self.assertEqual(code, 1)
        self.assertEqual(fake.writes(), [])
        self.assertIn('변경하지 않았다', out)

    def test_dry_run_only_plans(self):
        fake = FakeGh(labels=list(setup.LABELS), variables=setup.REQUIRED_VARIABLES, secrets=setup.REQUIRED_SECRETS)
        code, out = run(fake, ['', '', '', '', 'n'], [''], ['--dry-run'])
        self.assertEqual(code, 0)
        self.assertEqual(fake.writes(), [])
        self.assertIn('TEXTBOOK_APP_CLIENT_ID', out)
        self.assertNotIn('label ', out)

    def test_requires_admin_and_valid_inputs(self):
        code, _ = run(FakeGh(permission='WRITE'), [], [])
        self.assertEqual(code, 2)
        code, _ = run(FakeGh(), ['-', '', '', '', 'n', 'yes'], ['not-a-key'])
        self.assertEqual(code, 2)

    def test_publication_reads_discussion_ids_and_requires_discussions(self):
        fake = FakeGh(labels=list(setup.LABELS), variables=setup.REQUIRED_VARIABLES, secrets=setup.REQUIRED_SECRETS)
        code, _ = run(fake, ['-', '-', '-', '-', 'n', '', '-', 'yes'], [''], ['--publication'])
        self.assertEqual(code, 0)
        stored = {argv[3]: value for argv, value in fake.writes() if argv[1] == 'variable'}
        self.assertEqual(stored['PAGES_ENABLED'], 'true')
        self.assertEqual(stored['DISCUSSIONS_REPO_ID'], 'R_1')
        self.assertEqual(stored['DISCUSSIONS_CATEGORY_ID'], 'DIC_qa')
        self.assertEqual(stored['DISCUSSIONS_CHAPTER_CATEGORY_ID'], 'DIC_gen')
        self.assertNotIn('READER_INTAKE_ENDPOINT', stored)

    def test_shared_intake_values_are_copied_from_the_pl_repository(self):
        fake = FakeGh(labels=list(setup.LABELS), variables=setup.REQUIRED_VARIABLES, secrets=setup.REQUIRED_SECRETS)
        code, out = run(fake, ['-', '-', '-', '-', 'n', '', 'y', 'yes'], [''], ['--publication'])
        self.assertEqual(code, 0)
        stored = {argv[3]: value for argv, value in fake.writes() if argv[1] == 'variable'}
        self.assertEqual((stored['READER_INTAKE_ENDPOINT'], stored['READER_INTAKE_SITEKEY']), (ENDPOINT, SITEKEY))
        reads = [argv for argv, _ in fake.calls if argv[1:3] == ['variable', 'get']]
        self.assertTrue(all(argv[-1] == setup.REFERENCE for argv in reads))
        self.assertNotIn(SITEKEY, out)
        self.assertIn('maokami-pl-reader-intake', out)

    def test_required_write_failure_and_missing_names_exit_nonzero(self):
        fake = FakeGh(fail={'ANTHROPIC_API_KEY'})
        code, out = run(fake, [self.pem.name, '', '', '', 'n', 'yes'], [KEY])
        self.assertEqual(code, 1)
        self.assertIn('✗ secret ANTHROPIC_API_KEY', out)
        self.assertNotIn('다음: docs/repository-setup.ko.md', out)
        # A skipped required secret is reported as missing after an otherwise clean run.
        code, _ = run(FakeGh(), ['-', '', '', '', 'n', 'yes'], [KEY])
        self.assertEqual(code, 1)

    def test_optional_branch_protection_failure_keeps_success(self):
        fake = FakeGh(fail={'protection'})
        code, out = run(fake, [self.pem.name, '', '', '', 'y', 'yes'], [KEY])
        self.assertEqual(code, 0)
        self.assertIn('선택 항목', out)

    def test_verify_exits_nonzero_when_required_names_are_missing(self):
        code, _ = run(FakeGh(), [], [], ['--verify'])
        self.assertEqual(code, 1)
        complete = FakeGh(secrets=setup.REQUIRED_SECRETS, variables=setup.REQUIRED_VARIABLES)
        self.assertEqual(run(complete, [], [], ['--verify'])[0], 0)
        self.assertEqual(run(complete, [], [], ['--verify', '--publication'])[0], 1)

    def test_intake_values_use_the_site_build_patterns(self):
        sys.path.insert(0, str(ROOT / 'verso'))
        import study
        self.assertEqual((setup.INTAKE_ENDPOINT, setup.INTAKE_SITEKEY), (study.INTAKE_ENDPOINT, study.INTAKE_SITEKEY))
        fake = FakeGh(labels=list(setup.LABELS), variables=setup.REQUIRED_VARIABLES, secrets=setup.REQUIRED_SECRETS)
        with patch.object(setup, 'reference_variable',
                          lambda name: {'READER_INTAKE_ENDPOINT': 'https://example.org/submit'}.get(name, SITEKEY)):
            code, _ = run(fake, ['-', '-', '-', '-', 'n', '', 'y'], [''], ['--publication'])
        self.assertEqual(code, 2)
        self.assertEqual(fake.writes(), [])

    def test_publication_keeps_an_existing_ai_mode_unless_changed(self):
        for current in ('manual', 'off'):
            fake = FakeGh(labels=list(setup.LABELS), secrets=setup.REQUIRED_SECRETS,
                          variables=(*setup.REQUIRED_VARIABLES, 'TEXTBOOK_AI_MODE'), values={'TEXTBOOK_AI_MODE': current})
            code, out = run(fake, ['-', '-', '-', '', 'n', '', 'n', 'yes'], [''], ['--publication'])
            self.assertEqual(code, 0)
            self.assertNotIn('TEXTBOOK_AI_MODE', [argv[3] for argv, _ in fake.writes() if argv[1] == 'variable'])
            self.assertIn(f'현재 값 {current}를 유지', out)
        fake = FakeGh(labels=list(setup.LABELS), secrets=setup.REQUIRED_SECRETS,
                      variables=(*setup.REQUIRED_VARIABLES, 'TEXTBOOK_AI_MODE'), values={'TEXTBOOK_AI_MODE': 'manual'})
        code, out = run(fake, ['-', '-', '-', 'auto', 'n', '', 'n', 'yes'], [''], ['--publication'])
        self.assertEqual(code, 0)
        self.assertIn(('TEXTBOOK_AI_MODE', 'auto'),
                      [(argv[3], value) for argv, value in fake.writes() if argv[1] == 'variable'])
        self.assertIn('manual → auto', out)

    def test_unreadable_existing_ai_mode_stops_before_writing(self):
        fake = FakeGh(labels=list(setup.LABELS), secrets=setup.REQUIRED_SECRETS,
                      variables=(*setup.REQUIRED_VARIABLES, 'TEXTBOOK_AI_MODE'), values={'TEXTBOOK_AI_MODE': 'off'},
                      fail={'TEXTBOOK_AI_MODE'})
        # The review's input: Enter for the mode and yes at the end.
        code, out = run(fake, ['-', '-', '-', '', 'n', '', 'n', 'yes'], [''], ['--publication'])
        self.assertEqual(code, 2)
        self.assertEqual(fake.writes(), [])
        self.assertNotIn('→ auto', out)

    def test_custom_domain_does_not_register_the_shared_intake(self):
        fake = FakeGh(labels=list(setup.LABELS), secrets=setup.REQUIRED_SECRETS, variables=setup.REQUIRED_VARIABLES)
        code, out = run(fake, ['-', '-', '-', '-', 'n', 'https://book.example', 'y', 'yes'], [''], ['--publication'])
        self.assertEqual(code, 0)
        stored = {argv[3]: value for argv, value in fake.writes() if argv[1] == 'variable'}
        self.assertEqual(stored['BOOK_SITE_URL'], 'https://book.example/')
        self.assertNotIn('READER_INTAKE_ENDPOINT', stored)
        self.assertIn('등록하지 않는다', out)
        # The default address keeps the shared intake available.
        fake = FakeGh(labels=list(setup.LABELS), secrets=setup.REQUIRED_SECRETS, variables=setup.REQUIRED_VARIABLES)
        code, _ = run(fake, ['-', '-', '-', '-', 'n', 'https://maokami.github.io/lean4-dependent-types', 'y', 'yes'],
                      [''], ['--publication'])
        self.assertEqual(code, 0)
        self.assertIn('READER_INTAKE_ENDPOINT', [argv[3] for argv, _ in fake.writes() if argv[1] == 'variable'])

    def test_site_build_turns_the_shared_intake_off_on_a_custom_domain(self):
        sys.path.insert(0, str(ROOT / 'verso'))
        import study
        env = {'READER_INTAKE_ENDPOINT': ENDPOINT, 'READER_INTAKE_SITEKEY': SITEKEY}
        with patch.dict(study.os.environ, env, clear=True):
            self.assertEqual(study.reader_intake_config(), (ENDPOINT, SITEKEY))
        with patch.dict(study.os.environ, env | {'BOOK_SITE_URL': 'https://book.example/'}, clear=True), \
                redirect_stderr(io.StringIO()):
            self.assertIsNone(study.reader_intake_config())

    def test_site_address_host_is_case_insensitive(self):
        # Issue #71: GitHub spells the owner Maokami, so the Pages default had a capital M and
        # the case-sensitive comparison switched the in-site intake off.
        sys.path.insert(0, str(ROOT / 'verso'))
        import study
        self.assertEqual(study.site_url('https://Maokami.GitHub.io/lean4-dependent-types'),
                         'https://maokami.github.io/lean4-dependent-types/')
        self.assertEqual(study.site_url('https://maokami.github.io/Lean4/'), 'https://maokami.github.io/Lean4/')
        env = {'READER_INTAKE_ENDPOINT': ENDPOINT, 'READER_INTAKE_SITEKEY': SITEKEY}
        for site in ('https://Maokami.github.io/lean4-dependent-types/',
                     'HTTPS://MAOKAMI.GITHUB.IO/lean4-dependent-types'):
            with self.subTest(site=site), patch.dict(study.os.environ, env | {'BOOK_SITE_URL': site}, clear=True):
                self.assertEqual(study.reader_intake_config(), (ENDPOINT, SITEKEY))
        # The path stays case-sensitive: a different repository path is a different site.
        with patch.dict(study.os.environ, env | {'BOOK_SITE_URL': 'https://maokami.github.io/Lean4-Dependent-Types/'},
                        clear=True), redirect_stderr(io.StringIO()):
            self.assertIsNone(study.reader_intake_config())
        # Without the variable the workflow passes an empty value and the build uses the default.
        pages = (ROOT / '.github/workflows/pages.yml').read_text()
        self.assertIn('BOOK_SITE_URL: ${{ vars.BOOK_SITE_URL }}', pages)
        self.assertNotIn('repository_owner', pages)

    def test_custom_domain_with_existing_intake_variables_stops_before_writing(self):
        fake = FakeGh(labels=list(setup.LABELS), secrets=setup.REQUIRED_SECRETS,
                      variables=(*setup.REQUIRED_VARIABLES, 'READER_INTAKE_ENDPOINT', 'READER_INTAKE_SITEKEY'))
        code, _ = run(fake, ['-', '-', '-', '-', 'n', 'https://book.example'], [''], ['--publication'])
        self.assertEqual(code, 2)
        self.assertEqual(fake.writes(), [])

    def test_publication_requires_discussions(self):
        code, _ = run(FakeGh(discussions=False), ['-', '-', '-', '-', 'n', ''], [''], ['--publication'])
        self.assertEqual(code, 2)


if __name__ == '__main__':
    unittest.main()
