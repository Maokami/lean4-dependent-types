from html import unescape
import os
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import check_study
import lean_playground
import lean_sources
import polish
import sheets
import study
import workbook


class UiPlaygroundIntegrationTests(unittest.TestCase):
    def test_polish_page_handles_guide_meta_details_math_and_tables(self):
        sample = (
            '<!doctype html><html lang="en"><body><main>'
            '<h1 id="ch02">Functions</h1>'
            '<nav class="edition-switch"><span lang="en" aria-current="true">English</span></nav>'
            '<aside class="chapter-guide"><p><strong>In this chapter.</strong> Scope.</p></aside>'
            '<p><strong>Lean 4</strong> · <a href="lean/Ch02.html">DTBook.Demo.Ch02</a></p>'
            '<p><strong>Theorem 2.4 (Determinism).</strong> Steps are unique.</p>'
            '<p><code class="math display">t \\to_v u</code></p>'
            '<p><strong>Definition 2.1 (Substitution).</strong> Simultaneous substitution.</p>'
            '<p><strong>Example 2.1.</strong> A small run.</p>'
            '<details class="reading-detail"><summary>Lean 4 formalization · step_deterministic</summary>'
            '<p>See <a href="lean/Ch02.html#step_deterministic">View full proof</a>.</p></details>'
            '<table class="tabular"><thead><tr><th>A</th><th>B</th></tr></thead><tbody><tr><td>1</td><td>2</td></tr></tbody></table>'
            '</main></body></html>'
        )
        polished = polish.polish_page(sample, is_chapter=True)
        self.assertIn('class="lean-meta"', polished)
        self.assertIn('data-detail-kind="lean"', polished)
        self.assertIn('<div class="math-block math-block--theorem">', polished)
        self.assertIn('<div class="math-block math-block--definition">', polished)
        self.assertIn('<div class="math-block math-block--example">', polished)
        self.assertIn('<div class="table-scroll"><table class="tabular">', polished)
        self.assertEqual(polish.check_redundant_lean_labels(polished), [])

    def test_redundant_lean_label_checker_catches_en_and_ko(self):
        en = '<main><p><strong>Theorem 1.1</strong> (Checked in Lean).</p></main>'
        ko = '<main><p><strong>정리 1.1</strong> (Lean으로 검사됨).</p></main>'
        self.assertEqual(polish.check_redundant_lean_labels(en), ['(Checked in Lean)'])
        self.assertEqual(polish.check_redundant_lean_labels(ko), ['(Lean으로 검사됨)'])

    def test_reading_materials_keeps_exercises_open_and_others_collapsed(self):
        page = (
            '<main><section><h2 id="ex">Exercises<span class="permalink-widget"></span></h2><p>P1</p></section>\n'
            '<section><h2 id="sol">Solutions and Further Reading<span class="permalink-widget"></span></h2><p>S1</p></section>\n'
            '<section><h2 id="src">Sources and Formalization<span class="permalink-widget"></span></h2><p>R1</p></section></main>'
        )
        with patch.object(study, 'exercise_names', return_value=[]), patch.object(study, 'dependencies', return_value=[]):
            rendered = study.reading_materials(page, 1, ko=False)
        self.assertIn('<details class="chapter-appendix" data-kind="exercises" open>', rendered)
        self.assertIn('<details class="chapter-appendix" data-kind="solutions">', rendered)
        self.assertIn('<details class="chapter-appendix" data-kind="sources">', rendered)

    def test_write_lean_sources_preserves_27_sheets_and_playground_modes(self):
        for playground_url in ("", "https://plbook-lean.duckdns.org"):
            with self.subTest(playground_url=playground_url), TemporaryDirectory() as tmp:
                site = Path(tmp)
                (site / "index.html").write_text(
                    '<!doctype html><html lang="en"><head></head><body><main>'
                    '<div class="titlepage"><h1>Book</h1></div><h2>Contents</h2><div class="course-toc"></div>'
                    '</main></body></html>',
                    encoding="utf-8",
                )
                (site / "ko").mkdir()
                (site / "ko/index.html").write_text(
                    '<!doctype html><html lang="ko"><head></head><body><main>'
                    '<div class="titlepage"><h1>책</h1></div><h2>차례</h2><div class="course-toc"></div>'
                    '</main></body></html>',
                    encoding="utf-8",
                )
                ch2 = site / "chapter-02"
                ch2.mkdir()
                (ch2 / "index.html").write_text(
                    '<!doctype html><html lang="en"><head></head><body><main>'
                    '<details class="reading-detail" data-detail-kind="lean">'
                    '<summary>Lean 4 formalization · step_deterministic</summary>'
                    '<p>Proof. <a href="lean/Ch02.html#step_deterministic">View full proof</a>.</p>'
                    '</details></main></body></html>',
                    encoding="utf-8",
                )

                workbook.write_starters(site)
                lean_sources.write_lean_sources(site)
                with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": playground_url}, clear=False):
                    lean_playground.enhance_lean_playground(site)

                index_html = (site / "lean/index.html").read_text(encoding="utf-8")
                self.assertIn('id="group-downloads"', index_html)
                downloads = index_html.split('id="group-downloads"', 1)[1].split("</section>", 1)[0]
                self.assertEqual(downloads.count(" download>"), 27)
                self.assertIn('href="chapter-01-exercise.lean"', downloads)
                self.assertIn('href="chapter-09-solutions.lean"', downloads)
                self.assertIn('id="group-part-1"', index_html)
                self.assertIn('id="group-part-2"', index_html)
                self.assertIn('id="group-part-3"', index_html)

                ch2_html = (ch2 / "index.html").read_text(encoding="utf-8")
                home_en = (site / "index.html").read_text(encoding="utf-8")
                home_ko = (site / "ko/index.html").read_text(encoding="utf-8")
                if playground_url:
                    self.assertIn('href="https://plbook-lean.duckdns.org/#project=DTBook"', index_html)
                    self.assertEqual(index_html.count('class="lean-row-playground"'), 12)
                    self.assertIn('class="lean-card-actions"', ch2_html)
                    self.assertIn('#project=DTBook&amp;url=', ch2_html)
                    self.assertIn('lean-playground-btn', home_en)
                    self.assertIn('lean-playground-btn', home_ko)
                else:
                    self.assertNotIn('lean-playground-btn', index_html)
                    self.assertNotIn('lean-row-playground', index_html)
                    self.assertNotIn('lean-card-actions', ch2_html)
                    self.assertNotIn('lean-playground-btn', home_en)
                    self.assertNotIn('lean-playground-btn', home_ko)

    def test_chapter_sheets_keep_downloads_and_offer_playground_only_when_configured(self):
        playground = "https://playground.example"
        book_site = "https://book.example/dependent-types/"
        for ko in (False, True):
            for playground_url in ("", playground):
                with self.subTest(ko=ko, playground_url=playground_url), TemporaryDirectory() as tmp:
                    site = Path(tmp)
                    chapter = site / ("ko/chapter-01" if ko else "chapter-01")
                    chapter.mkdir(parents=True)
                    page = chapter / "index.html"
                    page.write_text('<html><body><main>' + sheets.panel(1, ko) + '</main></body></html>')
                    for kind in sheets.KINDS:
                        download = site / "lean" / sheets.published_name(1, kind, ko)
                        download.parent.mkdir(parents=True, exist_ok=True)
                        download.write_text("#check Nat")
                    with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": playground_url, "BOOK_SITE_URL": book_site}):
                        lean_playground.enhance_lean_playground(site)
                    rendered = page.read_text()
                    self.assertEqual(rendered.count(" download data-sheet="), 3)
                    links = [
                        unescape(value.split('"', 1)[0])
                        for value in rendered.split('href="' + playground)[1:]
                    ]
                    expected = {book_site + "lean/" + sheets.published_name(1, kind, ko) for kind in sheets.KINDS}
                    self.assertEqual(len(links), len(expected) if playground_url else 0)
                    if playground_url:
                        self.assertEqual(
                            {parse_qs(urlsplit(link).fragment)["url"][0] for link in links}, expected
                        )

    def test_check_lean_formalization_cards_end_to_end_and_mutations(self):
        for playground_url in ("", "https://plbook-lean.duckdns.org"):
            with self.subTest(playground_url=playground_url), TemporaryDirectory() as tmp:
                site = Path(tmp)
                ch2_raw = (
                    '<!doctype html><html lang="en"><head></head><body><main>'
                    '<details class="reading-detail">'
                    '<summary>Lean 4 formalization · <code>Simple.step_deterministic</code></summary>'
                    '<p>Proof. <a href="lean/Ch02.html#step_deterministic">View full proof</a>.</p>'
                    '</details></main></body></html>'
                )
                ch2_ko_raw = (
                    '<!doctype html><html lang="ko"><head></head><body><main>'
                    '<details class="reading-detail">'
                    '<summary>Lean 4 형식화 · <code>Simple.step_deterministic</code></summary>'
                    '<p>증명. <a href="lean/Ch02.html#step_deterministic">전체 증명 보기</a>.</p>'
                    '</details></main></body></html>'
                )
                (site / "chapter-02").mkdir()
                (site / "ko/chapter-02").mkdir(parents=True)
                (site / "chapter-02/index.html").write_text(polish.polish_page(ch2_raw, is_chapter=True), encoding="utf-8")
                (site / "ko/chapter-02/index.html").write_text(polish.polish_page(ch2_ko_raw, is_chapter=True), encoding="utf-8")

                workbook.write_starters(site)
                lean_sources.write_lean_sources(site)
                with patch.dict(os.environ, {"LEAN_PLAYGROUND_URL": playground_url}, clear=False):
                    lean_playground.enhance_lean_playground(site)
                    en_html = (site / "chapter-02/index.html").read_text(encoding="utf-8")
                    ko_html = (site / "ko/chapter-02/index.html").read_text(encoding="utf-8")
                    check_study.check_lean_formalization_cards(2, en_html, False, site=site)
                    check_study.check_lean_formalization_cards(2, ko_html, True, site=site)

                    # Removing data-detail-kind="lean" must fail in both modes.
                    with self.assertRaises(AssertionError):
                        check_study.check_lean_formalization_cards(
                            2, en_html.replace(' data-detail-kind="lean"', "", 1), False, site=site
                        )

                    # Opening a Lean card by default must fail.
                    with self.assertRaises(AssertionError):
                        check_study.check_lean_formalization_cards(
                            2, en_html.replace('<details class="reading-detail"', '<details open class="reading-detail"', 1),
                            False, site=site,
                        )

                    # Pointing to a nonexistent declaration anchor must fail.
                    with self.assertRaises(AssertionError):
                        check_study.check_lean_formalization_cards(
                            2, en_html.replace("#step_deterministic", "#nonexistent_decl", 1), False, site=site
                        )

                    if playground_url:
                        # Removing the Playground action bar must fail when active.
                        stripped = en_html.split('<div class="lean-card-actions">', 1)[0] + "</details></main></body></html>"
                        with self.assertRaises(AssertionError):
                            check_study.check_lean_formalization_cards(2, stripped, False, site=site)

                        # Wrong project in fragment must fail independent decoding.
                        with self.assertRaises(AssertionError):
                            check_study.check_lean_formalization_cards(
                                2, en_html.replace("#project=DTBook", "#project=PLBook", 1), False, site=site
                            )

                        # Wrong file path in raw URL must fail independent decoding.
                        with self.assertRaises(AssertionError):
                            check_study.check_lean_formalization_cards(
                                2, en_html.replace("Demo%2FCh02.lean", "Demo%2FCh03.lean", 1), False, site=site
                            )
                    else:
                        # Injecting a Playground link when disabled must fail.
                        with self.assertRaises(AssertionError):
                            check_study.check_lean_formalization_cards(
                                2,
                                en_html.replace(
                                    "</details>",
                                    '<a class="lean-playground-btn" href="https://plbook-lean.duckdns.org/#project=DTBook">Run</a></details>',
                                    1,
                                ),
                                False,
                                site=site,
                            )


if __name__ == "__main__":
    unittest.main()
