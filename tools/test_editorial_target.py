from pathlib import Path
import unittest
from editorial_target import target, declarations


class TargetTest(unittest.TestCase):
    def test_changed_test_derivations_select_determinism(self):
        files = {path: Path(path).read_text() for path in
                 ("docs/solutions/signals.md", "docs/solutions/Signals.lean")}
        path = "docs/solutions/signals.md"
        changed = next(line for line in files[path].splitlines() if "두 유도의 마지막 규칙" in line)
        result = target(files, {path: {changed}})
        self.assertEqual(result["quote"], changed)
        self.assertTrue(result["declaration"].startswith("theorem deterministic "))
        self.assertIsNone(target(files, {path: {"없는 문장"}}))

    def test_mutual_checker_signatures(self):
        found = declarations(Path("docs/solutions/Checker.lean").read_text())
        self.assertTrue({"synth", "checks", "classify"}.issubset(found))
