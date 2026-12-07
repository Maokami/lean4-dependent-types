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

    def test_cases_both_branches_and_unrelated_use(self):
        files = {p: Path(p).read_text() for p in ("docs/solutions/cases.md", "docs/solutions/Cases.lean")}
        path = "docs/solutions/cases.md"
        changed = next(line for line in files[path].splitlines() if "그 가지에서는 바코드" in line)
        self.assertTrue(target(files, {path: {changed}})["declaration"].startswith("theorem acceptRecord "))
        files[path] = "바코드 또는 서명 접수라는 제목을 먼저 읽는다."
        self.assertIsNone(target(files, {path: {files[path]}}))
        files[path] = "용어 표기에서 record와 stamp는 코드체로, 바코드와 서명은 본문체로 쓴다."
        self.assertIsNone(target(files, {path: {files[path]}}))
