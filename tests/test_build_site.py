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
            (stage / "index.html").write_text("<html><head></head><body></body></html>")

        def publish_korean(stage, _work):
            chapter = stage / "ko" / "chapter-01"
            chapter.mkdir(parents=True)
            (chapter / "index.html").write_text("<html><head></head><body></body></html>")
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
            book = "".join(f"import DTBook.Ch{n:02}\n" for n in range(1, 22)) + "#doc (Manual) \"B\" =>\n\n" + \
                "".join(f"{{include 1 DTBook.Ch{n:02}}}\n\n" for n in range(1, 22))
            (root / "DTBook.lean").write_text(book)
            (root / "Main.lean").write_text("import DTBook\ndef main := manualMain (%doc DTBook)\n")
            with patch.object(build_site, "ROOT", root), patch.object(build_site.subprocess, "run") as run, \
                    contextlib.redirect_stderr(io.StringIO()):
                main = build_site.partial_root(work, {1, 2, 21})
            partial = (work / "PartialBook.lean").read_text()
            for n in range(1, 22):
                self.assertEqual(f"DTBook.Ch{n:02}" in partial, n in (1, 2, 21), n)
            self.assertIn("(%doc PartialBook)", main.read_text())
            self.assertIn("+DTBook.Ch21", run.call_args_list[0].args[0])
