"""Run the dependent-language regressions without a Lake build or a network fetch.

    python3 -m unittest discover -s tests -p test_dependent_core.py
"""
import hashlib
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
VERSO = ROOT / 'verso'
sys.path.insert(0, str(VERSO))
from sheets import without_imports

# Last revision before induction. A source archive may lack the Git history.
BASE = 'b2dc1fe838d4fc2634beb75e329c4d14bfbab0ae'
BASE_DIGEST = '5b2339838466fde43aed921ba8977395da36be7e2b0b0287c57fa5694e9c9715'


@unittest.skipUnless(shutil.which('lean'), 'Lean is unavailable in automation-only jobs')
class DependentCoreTests(unittest.TestCase):
    def run_lean(self, *examples: str, baseline: bool = False, execute: bool = False) -> bytes:
        # Follow the standalone sheets: put imports in dependency order.
        parts = []
        for module in ('Lang/Dep', 'Lang/DepMeta', 'Demo/Ch08', 'Demo/Ch09'):
            path = Path(f'verso/DTBook/{module}.lean')
            if baseline:
                source = subprocess.check_output(
                    ['git', 'show', f'{BASE}:{path.as_posix()}'], cwd=ROOT, text=True)
            else:
                source = (ROOT / path).read_text(encoding='utf-8')
            parts.append(without_imports(source))
        for example in examples:
            source = (ROOT / 'tests/lean' / example).read_text(encoding='utf-8')
            parts.append(without_imports(source))
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / 'CheckerTests.lean'
            file.write_text('\n\n'.join(parts), encoding='utf-8')
            command = ['lean', '-DwarningAsError=true']
            if execute:
                command.append('--run')
            result = subprocess.run(
                [*command, file], cwd=VERSO, capture_output=True, check=False, timeout=300)
            if result.returncode:
                self.fail((result.stdout + result.stderr).decode()[-4000:])
            return result.stdout

    def test_dependent_recursion(self) -> None:
        self.run_lean('NatExamples.lean', 'Recursion.lean')

    def test_old_fragment(self) -> None:
        actual = self.run_lean('OldFragment.lean', execute=True)
        rows = actual.splitlines()
        self.assertEqual(len(rows), 57728)
        if not shutil.which('git') or subprocess.run(
                ['git', 'cat-file', '-e', BASE], cwd=ROOT, capture_output=True, check=False).returncode:
            self.assertEqual(hashlib.sha256(actual).hexdigest(), BASE_DIGEST)
            return
        expected = self.run_lean('OldFragment.lean', baseline=True, execute=True).splitlines()
        self.assertEqual(len(expected), len(rows))
        for line, (before, after) in enumerate(zip(expected, rows), 1):
            self.assertEqual(before, after, f'checker observation {line}')
