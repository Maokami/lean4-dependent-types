import hashlib
import json
import os
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verso"))

import check_licenses
import review_index
import sheets
import term_popovers
import ui_enhancements


class PlatformVNextTests(unittest.TestCase):
    def test_glossary_index_and_bilingual_term_annotation(self):
        idx = term_popovers.glossary_index()
        terms = idx["terms"]
        self.assertGreaterEqual(len(terms), 45)
        self.assertIn("dependent-product", terms)
        self.assertEqual(
            terms["dependent-product"]["glossary_href_ko"],
            "ko/glossary/index.html#term-dependent-product",
        )
        en_sample = "<main><section><p>Every derivation builds a judgment from an inference rule.</p></section></main>"
        en_out = term_popovers.annotate_page(en_sample, terms, 1, ko=False)
        self.assertIn('class="term-ref term-ref--new" data-term-id="derivation"', en_out)
        self.assertIn('class="term-ref term-ref--new" data-term-id="judgment"', en_out)

        ko_sample = "<main><section><p>모든 유도 트리는 추론 규칙으로 판단을 증명한다.</p></section></main>"
        ko_out = term_popovers.annotate_page(ko_sample, terms, 1, ko=True)
        self.assertIn('data-term-id="inference-rule"', ko_out)
        self.assertIn('data-term-id="judgment"', ko_out)

    def test_reader_notes_four_state_cards_and_chapter_feed(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            reviews_dir = root / "reviews"
            reviews_dir.mkdir()
            open_notes_path = root / "open-notes.json"
            discussions_path = root / "discussion-notes.json"
            note_hash = hashlib.sha256(b"q1").hexdigest()

            (reviews_dir / "issues-101.json").write_text(
                json.dumps({
                    "key": "issues-101",
                    "source_url": "https://github.com/Maokami/lean4-dependent-types/issues/101",
                    "target": "chapter-08/#ch08-v2-s2-p-1",
                    "disposition": "change",
                    "contributor": "Ada",
                    "public_question": {
                        "note_hash": note_hash,
                        "title": "Why does synthesis stop before Conv?",
                        "excerpt": "Can synthesis guess the target type?",
                        "pr": 105,
                    },
                    "answer_en": "Synthesis computes one type from the term without guessing a target. Conversion runs only when switching into checking mode.",
                    "answer_ko": "합성은 목표 타입을 추측하지 않고 항에서 타입 하나를 계산합니다. 변환 비교는 검사 모드로 전환할 때만 실행됩니다.",
                }),
                encoding="utf-8",
            )
            open_notes_path.write_text(
                json.dumps({
                    "schema_version": 1,
                    "resolved": {"issues-101": 105},
                    "notes": [{
                        "number": 102,
                        "url": "https://github.com/Maokami/lean4-dependent-types/issues/102",
                        "chapter": 8,
                        "edition": "ko",
                        "anchor": "ch08-v2-s2-p-1",
                        "contributor": None,
                        "title": "연료 소진과 거절의 차이",
                        "excerpt": "outOfFuel과 no는 어떻게 다른가요?",
                        "created_at": "2026-12-29T12:00:00Z",
                    }],
                }),
                encoding="utf-8",
            )
            discussions_path.write_text(
                json.dumps({
                    "schema_version": 1,
                    "repository": "Maokami/lean4-dependent-types",
                    "discussions": [{
                        "number": 55,
                        "url": "https://github.com/Maokami/lean4-dependent-types/discussions/55",
                        "chapter": 8,
                        "edition": "ko",
                        "anchor": "ch08-v2-s2-p-1",
                        "revision": "a" * 40,
                        "title": "양방향 전환 규칙 질문",
                        "excerpt": "검사 모드에서 합성 모드로 언제 넘어가나요?",
                        "contributor": "@reader1",
                        "created_at": "2026-12-28T09:00:00Z",
                        "verifiedAnswer": {
                            "sourceCommentId": 9001,
                            "url": "https://github.com/Maokami/lean4-dependent-types/discussions/55#discussioncomment-9001",
                            "text": "전용 검사 규칙이 없는 항은 Conv를 통해 합성 후 비교합니다.",
                            "contributor": "@Maokami",
                            "created_at": "2026-12-28T10:00:00Z",
                        },
                    }],
                }),
                encoding="utf-8",
            )

            sample_page = (
                '<html><head><base href="../../"></head><body><main>'
                '<section><h1 id="ch08">8</h1><p id="ch08-v2-s2-p-1" data-passage>Rule text.</p></section>'
                '<aside class="study"><div id="chapter-discussion"><!-- approved-reader-questions --></div></aside>'
                '</main></body></html>'
            )
            rendered = review_index.chapter_open_notes(
                sample_page,
                8,
                ko=True,
                notes_path=open_notes_path,
                discussions_path=discussions_path,
                reviews_directory=reviews_dir,
            )
            self.assertIn('data-notes-for="ch08-v2-s2-p-1"', rendered)
            self.assertIn('data-note-count="3"', rendered)
            self.assertIn("완료됨", rendered)
            self.assertIn("검토 중", rendered)
            self.assertIn("답변 완료", rendered)
            self.assertIn("이 장의 공개 질문 3", rendered)

    def test_sheet_workbooks_emit_valid_descriptors_in_both_modes(self):
        for pg_url, expected_editor, expected_proj in (
            ("", "https://live.lean-lang.org/", "lean-v4.36.0"),
            ("https://dt-lean.example.org", "https://dt-lean.example.org/", "DTBook"),
        ):
            with self.subTest(pg_url=pg_url), TemporaryDirectory() as tmp:
                site = Path(tmp)
                with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": pg_url}, clear=False):
                    sheets.write_sheets(site, revision="abcdef1234567890")
                desc_file = site / "workbooks/chapter-08-exercise-ko.json"
                self.assertTrue(desc_file.is_file())
                data = json.loads(desc_file.read_text(encoding="utf-8"))
                self.assertEqual(data["book"], "lean4-dependent-types")
                self.assertEqual(data["edition"], "ko")
                self.assertEqual(data["editor"], expected_editor)
                self.assertEqual(data["project"], expected_proj)
                self.assertEqual(data["fallbackProject"], "lean-v4.36.0")
                self.assertTrue((desc_file.parent / data["starter"]).resolve().is_file())

    def test_ui_enhancements_sets_book_metadata_and_lean_dark_theme(self):
        with TemporaryDirectory() as tmp:
            stage = Path(tmp)
            (stage / "chapter-01").mkdir()
            (stage / "chapter-01/index.html").write_text(
                '<html lang="en"><head><script defer="defer" src="static/reader.js"></script></head>'
                '<body><main><section><h1 id="ch01">Ch 1</h1>'
                '<p id="ch01-v2-s1-p-theorem-1-3" data-passage><strong>Theorem 1.3 (Determinism).</strong> Unique step.</p>'
                '</section></main></body></html>',
                encoding="utf-8",
            )
            (stage / "lean").mkdir()
            (stage / "lean/Ch01.html").write_text(
                '<html lang="en"><head></head><body><pre><span id="step_det">theorem</span></pre></body></html>',
                encoding="utf-8",
            )
            ui_enhancements.enhance_reader(stage)
            ch_html = (stage / "chapter-01/index.html").read_text(encoding="utf-8")
            self.assertIn('data-book-id="lean4-dependent-types"', ch_html)
            self.assertIn('src="static/ui-next.js"', ch_html)
            lean_html = (stage / "lean/Ch01.html").read_text(encoding="utf-8")
            self.assertIn("data-textbook-dark", lean_html)
            xref = json.loads((stage / "static/xref-index.json").read_text(encoding="utf-8"))
            self.assertIn("chapter-01/index.html#ch01-v2-s1-p-theorem-1-3", xref)
            commands = json.loads((stage / "static/command-index.json").read_text(encoding="utf-8"))
            self.assertTrue(any(row["kind"] == "lean" and row["en"] == "step_det" for row in commands))

    def test_license_checker_rejects_untracked_file(self):
        built_site = ROOT / "verso/site/html-multi"
        if not built_site.is_dir():
            self.skipTest("Built site not present")
        self.assertEqual(check_licenses.check(built_site), [])


if __name__ == "__main__":
    unittest.main()
