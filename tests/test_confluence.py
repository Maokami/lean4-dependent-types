"""Exercise the Chapter 11 proofs, including changes that must break them.

Run with python3 -m unittest discover -s tests -p test_confluence.py
"""
import os
import shutil
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
VERSO = ROOT / 'verso'
DEMO = VERSO / 'DTBook/Demo'


def lean(output: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ['lean', *args], cwd=VERSO, env=dict(os.environ, LEAN_PATH=str(output)),
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300,
    )


@unittest.skipUnless(shutil.which('lean'), 'Lean is unavailable in automation-only jobs')
class ConfluenceTests(unittest.TestCase):
    output: Path

    @classmethod
    def setUpClass(cls) -> None:
        # Compile the actual imports once, without fetching dependencies or using stale oleans.
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.output = Path(tmp.name)
        for module in ('Lang/Dep', 'Lang/DepMeta', 'Demo/Ch08', 'Demo/Ch09', 'Demo/Ch10',
                       'Demo/Ch11Parallel', 'Demo/Ch11', 'Demo/Ch11Safety', 'Demo/Ch11Comparison'):
            target = cls.output / f'DTBook/{module}.olean'
            target.parent.mkdir(parents=True, exist_ok=True)
            result = lean(cls.output, '-DwarningAsError=true', '-o', str(target), f'DTBook/{module}.lean')
            if result.returncode:
                raise AssertionError(result.stdout)

    def test_examples(self) -> None:
        for name in ('Confluence', 'Safety'):
            with self.subTest(name=name):
                result = lean(self.output, '-DwarningAsError=true', str(ROOT / f'tests/lean/{name}.lean'))
                self.assertEqual(result.returncode, 0, result.stdout)

    def change(self, source: str, before: str, after: str) -> str:
        self.assertEqual(source.count(before), 1, f'Update mutation target: {before}')
        return source.replace(before, after)

    def reject(self, source: str, diagnostic: str) -> None:
        path = self.output / 'Mutant.lean'
        path.write_text(source, encoding='utf-8')
        result = lean(self.output, str(path))
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(diagnostic, result.stdout)

    def test_parallel_substitution(self) -> None:
        source = (DEMO / 'Ch11Parallel.lean').read_text(encoding='utf-8')
        self.reject(self.change(source,
            "exact .natrecSucc (iP (Par.lift hs)) (iz hs) (is' (Par.lift (Par.lift hs)))",
            "exact .natrecSucc (iP (Par.lift hs)) (iz hs) (is' (Par.lift hs))"), 'Dep.lift σ')

    def test_complete_development(self) -> None:
        source = (DEMO / 'Ch11Parallel.lean').read_text(encoding='utf-8')
        call = '(.natrec (cd P) (cd z) (cd s) (cd n))'
        for before, after, diagnostic in [
            (f'inst2 (cd s) (cd n) {call}', f'inst2 (cd s) {call} (cd n)', 'inst2'),
            ('| .transport _ (.refl _) r => cd r', '| .transport _ (.refl _) r => r', 'transportRefl'),
        ]:
            with self.subTest(rule=before):
                self.reject(self.change(source, before, after), diagnostic)

    def test_preservation(self) -> None:
        source = (DEMO / 'Ch11Safety.lean').read_text(encoding='utf-8')
        self.reject(self.change(source, 'k.instantiateStep (.natrec p z b k)',
                                'n.instantiateStep (.natrec p z b n)'), 'inst2')
        self.reject(self.change(source, 'ca.symm.trans cb', 'ca.symm.trans ca'), 'Conv.inst_arg')

    def check_traversal(self, checker: str, witness: str, diagnostic: str) -> None:
        # First reproduce the wrong answer on a concrete term with the altered checker.
        path = self.output / 'Witness.lean'
        path.write_text(checker + '\nnamespace Dep.Check\n' + witness + '\nend Dep.Check\n', encoding='utf-8')
        result = lean(self.output, str(path))
        self.assertEqual(result.returncode, 0, result.stdout)
        # Then check that the general proof no longer elaborates.
        proof = (DEMO / 'Ch11Comparison.lean').read_text(encoding='utf-8')
        self.reject(self.change(proof, 'import DTBook.Demo.Ch08', checker), diagnostic)

    def test_skipping_the_step_body(self) -> None:
        source = (DEMO / 'Ch08.lean').read_text(encoding='utf-8')
        checker = self.change(source, """(next deep s).map (fun ⟨s', hs⟩ =>
                    ⟨.natrec P z s' n, .natrec .refl .refl hs .refl⟩)""", 'none')
        self.check_traversal(checker, """
def blocked : E := .natrec .nat .zero (.ann (.var 1) .nat) (.var 0)
example : next true blocked = none := rfl
""", '⊢ Normal')

    def test_shallow_comparison(self) -> None:
        checker = (DEMO / 'Ch08.lean').read_text(encoding='utf-8')
        for side in ('A', 'B'):
            checker = self.change(checker, f'reduce true fuel {side}', f'reduce false fuel {side}')
        self.check_traversal(checker, """
def before : E := .lam (.ann .zero .nat)
def after : E := .lam .zero
example : Conv before after := .lam .annErase
example : compare 1 before after = .mismatch := rfl
""", 'reduce true fuel A')
