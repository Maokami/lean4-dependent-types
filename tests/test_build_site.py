import contextlib
import io
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))
import build_site


class BuildSiteReleaseTests(unittest.TestCase):
    def test_release_metadata(self):
        run = subprocess.run

        def run_with_fixture(command, **kwargs):
            if command[0] != "lake":
                return run(command, **kwargs)

        def render_fixture(_main, output, modules=None):
            stage = Path(output) / "html-multi"
            stage.mkdir()
            (stage / "index.html").write_text(
                '<html><head><base href="./"></head><body><main><p>Book</p></main></body></html>')

        def publish_korean(stage, _work):
            chapter = stage / "ko" / "chapter-01"
            chapter.mkdir(parents=True)
            (chapter / "index.html").write_text(
                '<html><head><base href="../../"></head><body><main><p>장</p></main></body></html>')
            (chapter / "waiting.html").write_text(
                '<!doctype html><html lang="ko"><meta charset="utf-8"><title>Waiting</title>'
                '<h1>Waiting</h1></html>'
            )

        for has_commit in (True, False):
            with self.subTest(has_commit=has_commit), TemporaryDirectory() as directory:
                root = Path(directory)
                expected = "unknown"
                if has_commit:
                    subprocess.run(["git", "init", "-q", str(root)], check=True)
                    subprocess.run(
                        ["git", "-C", str(root), "-c", "user.name=Test",
                         "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false",
                         "commit", "-qm", "manuscript", "--allow-empty"],
                        check=True,
                    )
                    expected = subprocess.check_output(
                        ["git", "-C", str(root), "rev-parse", "HEAD"], text=True
                    ).strip()

                warnings = io.StringIO()
                with (
                    patch.object(build_site, "ROOT", root),
                    patch.object(build_site.subprocess, "run", side_effect=run_with_fixture),
                    patch.object(build_site, "render", side_effect=render_fixture),
                    patch.object(build_site, "update_pages"),
                    patch.object(build_site, "publish", side_effect=publish_korean),
                    patch.object(build_site, "titles"),
                    patch.object(build_site, "finish_chapters"),
                    patch.object(build_site, "write_starters"),
                    contextlib.redirect_stderr(warnings),
                ):
                    build_site.build()

                site = root / "site" / "html-multi"
                self.assertEqual(json.loads((site / "release.json").read_text()),
                                 {"source_commit": expected})
                for page in (site / "index.html", site / "ko/chapter-01/index.html"):
                    self.assertIn(
                        f'<meta name="book-source-commit" content="{expected}"></head>',
                        page.read_text(),
                    )
                self.assertIn(
                    f'<meta charset="utf-8"><meta name="book-source-commit" content="{expected}">'
                    '<title>Waiting</title>',
                    (site / "ko/chapter-01/waiting.html").read_text(),
                )
                english = (site / "index.html").read_text()
                korean = (site / "ko/chapter-01/index.html").read_text()
                self.assertIn('<p>Book</p><footer class="license-notice" lang="en">', english)
                self.assertIn('<a href="LICENSE.txt">Apache-2.0</a>', english)
                self.assertIn('<p>장</p><footer class="license-notice" lang="ko">', korean)
                self.assertIn('<a href="LICENSE-CONTENT.txt">CC BY 4.0</a>', korean)
                for page in (english, korean):
                    self.assertIn(build_site.LICENSE_URL, page)
                    self.assertIn("</footer></main>", page)
                self.assertNotIn("license-notice", (site / "ko/chapter-01/waiting.html").read_text())
                for name in ("LICENSE", "LICENSE.txt"):
                    self.assertIn("Apache License", (site / name).read_text())
                for name in ("LICENSE-CONTENT", "LICENSE-CONTENT.txt"):
                    self.assertIn("Attribution 4.0 International", (site / name).read_text())
                if has_commit:
                    self.assertEqual(warnings.getvalue(), "")
                else:
                    self.assertIn("unknown", warnings.getvalue())


class PartialPreviewTests(unittest.TestCase):
    def test_partial_root_keeps_only_written_chapters(self):
        with TemporaryDirectory() as directory:
            root, work = Path(directory) / "verso", Path(directory) / "work"
            root.mkdir()
            work.mkdir()
            book = "".join(f"import DTBook.Ch{n:02}\n" for n in range(1, 10)) + "#doc (Manual) \"B\" =>\n\n" + \
                "".join(f"{{include 1 DTBook.Ch{n:02}}}\n\n" for n in range(1, 10))
            (root / "DTBook.lean").write_text(book)
            (root / "Main.lean").write_text("import DTBook\ndef main := manualMain (%doc DTBook)\n")
            with patch.object(build_site, "ROOT", root), patch.object(build_site.subprocess, "run") as run, \
                    contextlib.redirect_stderr(io.StringIO()):
                main = build_site.partial_root(work, {1, 2, 9})
            partial = (work / "PartialBook.lean").read_text()
            for n in range(1, 10):
                self.assertEqual(f"DTBook.Ch{n:02}" in partial, n in (1, 2, 9), n)
            self.assertIn("(%doc PartialBook)", main.read_text())
            self.assertIn("+DTBook.Ch09", run.call_args_list[0].args[0])


class LegacyChapterNoticeTests(unittest.TestCase):
    def test_removed_chapter_addresses_name_the_chapter_that_took_over(self):
        import editions
        with TemporaryDirectory() as directory:
            site = Path(directory)
            editions.write_legacy_chapter_notices(site)
            self.assertEqual(sorted(int(p.parent.name[-2:]) for p in site.glob("chapter-*/index.html")),
                             list(range(12, 22)))
            english = (site / "chapter-19/index.html").read_text()
            korean = (site / "ko/chapter-19/index.html").read_text()
            self.assertIn('href="../chapter-08/index.html"', english)
            self.assertIn('id="moved" href="../chapter-08/index.html"', korean)
            for page in (english, korean):
                self.assertIn("blob/3ffd30621a07d4f7cbfdf3cc2119e9a7057fb0db/verso/DTBook/", page)
                self.assertIn('<meta name="robots" content="noindex">', page)
                self.assertNotIn("<main", page)
                self.assertNotRegex(page, r"(?i)first edition|second edition|1판|2판")
        # The manuscript uses the addresses of Chapters 1-9 and keeps no notice there.
        self.assertTrue(set(editions.FIRST_EDITION_MOVED).isdisjoint(editions.CHAPTERS))


class ChapterDiscussionTests(unittest.TestCase):
    """Questions use Q&A Discussions exactly when the repository and category IDs are configured."""
    REVISION = "a" * 40
    IDS = {"DISCUSSIONS_REPO_ID": "R_kgDOTest01", "DISCUSSIONS_CATEGORY_ID": "DIC_kwDOQandA1",
           "DISCUSSIONS_CHAPTER_CATEGORY_ID": "DIC_kwDOGeneral"}

    def panel(self, env, ko=False):
        import study
        with patch.dict("os.environ", env, clear=True):
            discussions = study.discussions_config()
            return study.chapter_tools(6, "Typing Contexts", self.REVISION, "", ko, None, discussions)

    def test_configured_ids_render_discussions(self):
        for ko in (False, True):
            with self.subTest(ko=ko):
                page = self.panel(self.IDS, ko)
                self.assertIn(' data-discussion-repo-id="R_kgDOTest01"', page)
                self.assertIn(' data-question-category-id="DIC_kwDOQandA1"', page)
                self.assertIn(' data-discussion-category-id="DIC_kwDOGeneral"', page)
                self.assertIn(' data-discussion-category="General"', page)
                self.assertEqual(page.count('class="giscus"'), 1)
                self.assertEqual(page.count('id="chapter-discussion"'), 1)
                self.assertIn('data-compose="question" href="https://github.com/Maokami/lean4-dependent-types/'
                              'discussions/new?category=q-a&amp;title=%5BChapter+06%5D+', page)
                self.assertIn('is%3Aunanswered+%22Chapter+06%22', page)
                self.assertIn('data-compose="correction" href="https://github.com/Maokami/lean4-dependent-types/'
                              'issues/new?title=%5BChapter+06%5D+&amp;template=correction.md', page)
                self.assertIn('label%3A%22textbook+feedback%22', page)

    def test_missing_ids_keep_issue_questions(self):
        partial = {k: v for k, v in self.IDS.items() if k != "DISCUSSIONS_CHAPTER_CATEGORY_ID"}
        for env in ({}, {"DISCUSSIONS_REPO_ID": "R_kgDOTest01"}, partial):
            with self.subTest(env=env), contextlib.redirect_stderr(io.StringIO()) as warning:
                page = self.panel(env)
                self.assertEqual("DISCUSSIONS_CHAPTER_CATEGORY_ID" in warning.getvalue(), bool(env))
                self.assertNotIn("data-discussion", page)
                self.assertNotIn("giscus", page)
                self.assertNotIn("/discussions", page)
                self.assertIn('data-compose="question" href="https://github.com/Maokami/lean4-dependent-types/'
                              'issues/new?title=%5BChapter+06%5D+', page)

    def test_malformed_ids_fail_the_build(self):
        import study
        for env in ({**self.IDS, "DISCUSSIONS_REPO_ID": "Maokami/lean4-dependent-types"},
                    {**self.IDS, "DISCUSSIONS_CATEGORY_ID": "Q&A"},
                    {**self.IDS, "DISCUSSIONS_CHAPTER_CATEGORY_ID": "R_kgDOTest01"},
                    {**self.IDS, "DISCUSSIONS_REPO_ID": 'R_x" onload="x'}):
            with self.subTest(env=env), patch.dict("os.environ", env, clear=True), self.assertRaises(ValueError):
                study.discussions_config()


def synthetic_ttf(family):
    """A minimal TrueType file whose name table records KaTeX's copyright and OFL notice."""
    import struct
    copyright = "Copyright (c) 2009-2010 Design Science, Inc.\nCopyright (c) 2014-2018 Khan Academy"
    licence = ("Copyright (c) 2009-2010, Design Science, Inc. (<www.mathjax.org>)\n"
               f"Copyright (c) 2014-2018 Khan Academy (<www.khanacademy.org>),\nwith Reserved Font Name {family}.\n\n"
               "This Font Software is licensed under the SIL Open Font License, Version 1.1.")
    strings, records = b"", b""
    for name_id, text in ((0, copyright), (1, family), (13, licence)):
        data = text.encode("utf-16-be")
        records += struct.pack(">6H", 3, 1, 0x409, name_id, len(data), len(strings))
        strings += data
    table = struct.pack(">HHH", 0, 3, 6 + len(records)) + records + strings
    return struct.pack(">IHHHH", 0x00010000, 1, 16, 0, 0) + struct.pack(">4sIII", b"name", 0, 28, len(table)) + table


class ThirdPartyNoticeTests(unittest.TestCase):
    """The site must carry complete notices for the components Verso copies into it."""

    def site(self, root):
        import check_study
        from build_site import copy_licenses
        fonts = root / "-verso-data/katex/fonts"
        fonts.mkdir(parents=True)
        (root / "-verso-search").mkdir()
        for name in check_study.KATEX_FONTS:
            family = name.split("-")[0]
            (fonts / name).write_bytes(synthetic_ttf(family) if name.endswith(".ttf") else b"wOFF")
        for path in ("-verso-data/katex/katex.js", "-verso-search/elasticlunr.min.js", "-verso-search/searchIndex.js",
                     "-verso-search/search-box.js"):
            (root / path).write_text("x")
        copy_licenses(root)
        return root

    def rejects(self, mutate, message=None):
        import check_study
        with TemporaryDirectory() as directory:
            site = self.site(Path(directory))
            check_study.check_third_party(site)  # the unmodified fixture passes
            mutate(site)
            with self.assertRaisesRegex(AssertionError, message or ""):
                check_study.check_third_party(site)

    @staticmethod
    def cut(path, start, end, include_end=True):
        text = path.read_text()
        i = text.index(start)
        j = text.index(end, i) + (len(end) if include_end else 0)
        path.write_text(text[:i] + text[j:])

    def test_notices_ship_with_the_site(self):
        with TemporaryDirectory() as directory:
            site = self.site(Path(directory))
            self.assertEqual((site / "-verso-data/katex/fonts/OFL.txt").read_text(),
                             (site / "OFL-1.1-KaTeX-fonts.txt").read_text())
            self.assertIn("Title to copyright in this work will at all times remain", (site / "THIRD-PARTY-NOTICES.txt").read_text())

    def test_missing_holder_or_unknown_asset_fails(self):
        notices = lambda site: site / "THIRD-PARTY-NOTICES.txt"
        self.rejects(lambda site: self.cut(notices(site), "Copyright (C) 2015 by Wei Song\n", "\n"), "Wei Song")
        self.rejects(lambda site: (site / "-verso-data/newlib.min.js").write_text("x"), "newlib")

    def test_review_mutations_fail(self):
        def ofl_clause_two(site):
            for path in (site / "OFL-1.1-KaTeX-fonts.txt", site / "-verso-data/katex/fonts/OFL.txt"):
                self.cut(path, "2) Original or Modified", "3) No Modified", include_end=False)

        def elasticlunr_permission(site):
            path = site / "THIRD-PARTY-NOTICES.txt"
            text = path.read_text()
            i = text.index("Permission is hereby granted", text.index("Copyright (C) 2015 by Wei Song"))
            j = text.index("SOFTWARE.", i) + len("SOFTWARE.")
            path.write_text(text[:i] + text[j:])

        def unregistered_font(site):
            fonts = site / "-verso-data/katex/fonts"
            (fonts / "Unregistered.woff2").write_bytes((fonts / "KaTeX_Main-Regular.woff2").read_bytes())

        def no_ttf(site):
            for path in (site / "-verso-data/katex/fonts").glob("*.ttf"):
                path.unlink()

        def w3c_disclaimer(site):
            self.cut(site / "THIRD-PARTY-NOTICES.txt", "THIS WORK IS PROVIDED",
                     "ARISING OUT OF ANY USE OF THE SOFTWARE OR DOCUMENT.")

        self.rejects(ofl_clause_two, "OFL 1.1")
        self.rejects(elasticlunr_permission, "elasticlunr.*MIT")
        self.rejects(unregistered_font, "Unregistered.woff2")
        self.rejects(no_ttf, "KaTeX_Main-Regular.ttf")
        self.rejects(w3c_disclaimer, "W3C-20150513")
