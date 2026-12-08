"""Reject `sorry` and non-standard axioms in every declaration the chapters export.

Exercise statements live in ```lean -keep blocks, so their `sorry` never reaches the module
environment. Everything else in a chapter (definitions, solutions, contract examples' helpers)
is exported and later chapters import it, so it must be closed using only the standard axioms
propext, Classical.choice and Quot.sound, as tools/Audit.lean and tools/grade.py required
before the Verso migration.

    python3 axiom_audit.py                  # audit the English and Korean chapter modules
    python3 axiom_audit.py --mutation-test  # show that a solution replaced by sorry is rejected
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
BOOK = ROOT / 'DTBook'
ALLOWED = ('propext', 'Classical.choice', 'Quot.sound')

AUDIT = '''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[{allowed}]
  let audited : Array Name := #[{modules}]
  let mut checked : Nat := 0
  let mut bad : Array String := #[]
  for (name, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless audited.contains m do continue
    checked := checked + 1
    for ax in (← liftCoreM (Lean.collectAxioms name)) do
      unless allowed.contains ax do
        bad := bad.push s!"{{m}}: {{name}} depends on {{ax}}"
  unless bad.isEmpty do
    throwError "AXIOM AUDIT FAILED\\n{{String.intercalate "\\n" (bad.qsort (· < ·)).toList}}"
  logInfo m!"AXIOM AUDIT OK: {{checked}} declarations in {{audited.size}} modules"
'''


def shared_modules():
    """The shared language modules of the new edition and the chapters' companion files."""
    return ([f'DTBook.Lang.{p.stem}' for p in sorted((BOOK / 'Lang').glob('*.lean'))]
            + [f'DTBook.Demo.{p.stem}' for p in sorted((BOOK / 'Demo').glob('*.lean'))])


def chapter_modules(edition):
    from sheets import sheet_chapters, sheet_path
    if edition == 'en':
        chapters = [f'DTBook.{p.stem}' for p in sorted(BOOK.glob('Ch[0-9][0-9].lean'))]
        solutions = [f'DTBook.Sheets.Ch{n:02}.Solutions' for n in sheet_chapters()]
        return shared_modules() + chapters + solutions
    # Only Korean chapters that the site publishes; a waiting translation may still use old Lean.
    from translation import CHAPTERS, chapter_paths, publishable, state
    states = {n: state(n) for n in CHAPTERS if chapter_paths(n)[0].exists()}
    published = sorted(publishable(states))
    solutions = [f'DTBook.Translations.Sheets.Ch{n:02}.Solutions' for n in sheet_chapters()
                 if n in published and sheet_path(n, 'Solutions', True).exists()]
    return [f'DTBook.Translations.Ch{n:02}' for n in published] + solutions


def audit_source(modules):
    names = ', '.join(f'`{m}' for m in modules)
    allowed = ', '.join(f'``{a}' for a in ALLOWED)
    return ''.join(f'import {m}\n' for m in modules) + AUDIT.format(allowed=allowed, modules=names)


def run_lean(path, extra_path=None):
    env = dict(os.environ)
    command = ['lake', 'env', 'lean', str(path)]
    if extra_path:
        search = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()
        command = ['lake', 'env', 'env', f'LEAN_PATH={extra_path}:{search}', 'lean', str(path)]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, env=env, timeout=1800)
    return result.returncode, (result.stdout + result.stderr).strip()


def audit(modules, extra_path=None):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'AxiomAudit.lean'
        path.write_text(audit_source(modules), encoding='utf-8')
        return run_lean(path, extra_path)


def compile_module(source, name, root):
    path = Path(root) / f'{name}.lean'
    path.write_text(source, encoding='utf-8')
    result = subprocess.run(['lake', 'env', 'lean', f'--root={root}', '-o', str(Path(root) / f'{name}.olean'),
                             str(path)], cwd=ROOT, capture_output=True, text=True, timeout=1800)
    if result.returncode:
        raise SystemExit(f'Mutant {name} does not elaborate:\n{(result.stdout + result.stderr)[:3000]}')


def mutation_test():
    """Replace an exported solution of Chapter 1's sheet by sorry; the audit must name it."""
    source = (BOOK / 'Sheets' / 'Ch01' / 'Solutions.lean').read_text(encoding='utf-8')
    solution = '(g : B → C) (f : A → B) (a : A) : C :=\n  g (f a)'
    if source.count(solution) != 1:
        raise SystemExit('Mutation target missing: update axiom_audit.mutation_test with a Chapter 1 solution term')
    mutants = {
        'AuditMutantSolution': source.replace(solution, '(g : B → C) (f : A → B) (a : A) : C :=\n  sorry', 1),
        'AuditMutantExtra': source.rstrip('\n') + '\n\nnamespace AuditMutant\ntheorem auditMutant : True := sorry\nend AuditMutant\n',
        'AuditMutantAxiom': source.rstrip('\n') + '\n\nnamespace AuditMutant\naxiom auditPostulate : False\ntheorem auditMutant : 1 = 2 := auditPostulate.elim\nend AuditMutant\n',
    }
    with TemporaryDirectory() as tmp:
        for name, text in mutants.items():
            compile_module(text, name, tmp)
            code, output = audit([name], extra_path=tmp)
            expected = 'sorryAx' if name != 'AuditMutantAxiom' else 'auditPostulate'
            if code == 0 or 'AXIOM AUDIT FAILED' not in output or expected not in output:
                raise SystemExit(f'{name}: the audit accepted a mutated solution\n{output[:3000]}')
            print(f'{name}: rejected ({expected})')
        if 'composeTerm depends on sorryAx' not in audit(['AuditMutantSolution'], extra_path=tmp)[1]:
            raise SystemExit('AuditMutantSolution: the failure does not name composeTerm')
    print('Mutation test passed: solutions replaced by sorry or new axioms fail the audit.')


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--mutation-test', action='store_true')
    parser.add_argument('--edition', choices=['en', 'ko', 'both'], default='both')
    args = parser.parse_args()
    if args.mutation_test:
        mutation_test()
        return
    editions = ['en', 'ko'] if args.edition == 'both' else [args.edition]
    for edition in editions:
        modules = chapter_modules(edition)
        if not modules:
            print(f'{edition}: no published chapters to audit')
            continue
        subprocess.run(['lake', 'build', *('+' + m for m in modules)], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)
        code, output = audit(modules)
        line = next((l for l in output.splitlines() if 'AXIOM AUDIT' in l), output[-3000:])
        if code:
            raise SystemExit(f'{edition}: {output[-6000:]}')
        print(f'{edition}: {re.sub(r"^.*?AXIOM", "AXIOM", line)}')


if __name__ == '__main__':
    sys.exit(main())
