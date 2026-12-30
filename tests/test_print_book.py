import json
import os
import shutil
import subprocess
import sys
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from textwrap import dedent

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verso"))

from editions import chapter_link, units
from print_book import (
    PUBLIC_SITE,
    TRANSLATION_NOTICE,
    VOLUMES,
    Article,
    Source,
    print_link,
    publication_groups,
)


class PublicationUnitsTest(unittest.TestCase):
    def test_korean_and_english_share_all_publication_units(self):
        expected = list(range(1, 12))
        for ko in (False, True):
            with self.subTest(ko=ko):
                self.assertEqual([n for *_, members in units(ko) for n in members], expected)

    def test_korean_chapter_links_follow_the_published_slugs(self):
        self.assertEqual(chapter_link(1, True), "chapter-01/index.html")
        self.assertEqual(chapter_link(11, True), "chapter-11/index.html")
        self.assertEqual(chapter_link("part-2", True), "part-2/index.html")


class PrintLinkTest(unittest.TestCase):
    def test_pdf_links_resolve_against_the_selected_edition_and_parts(self):
        item = Article(
            Source("/ko/chapter-02/index.html", "chapter-02"),
            "",
            "",
            {"ch02-v2-s1": "section-2"},
            [],
            [],
            [],
        )
        glossary = Article(
            Source("/ko/glossary/index.html", "glossary"),
            "",
            "",
            {"term-judgment": "term-1"},
            [],
            [],
            [],
        )
        articles = {article.source.path: article for article in (item, glossary)}
        base = "http://127.0.0.1:12345"
        examples = {
            "/ko/chapter-02/": "#print-chapter-02",
            "/ko/chapter-02/index.html#ch02-v2-s1": "#section-2",
            "/ko/glossary/index.html#term-judgment": "#term-1",
            "/find/?domain=Verso.Genre.Manual.section&name=ch02-v2-s1": "#section-2",
            "/find/?domain=other&name=ch02-v2-s1": PUBLIC_SITE + "/find/?domain=other&name=ch02-v2-s1",
            "/ko/chapter-02/?foo=1#ch02-v2-s1": PUBLIC_SITE + "/ko/chapter-02/?foo=1#ch02-v2-s1",
            "/ko/chapter-02/#missing": PUBLIC_SITE + "/ko/chapter-02/#missing",
            "/chapter-02/#ch02-v2-s1": PUBLIC_SITE + "/chapter-02/#ch02-v2-s1",
            "/ko/chapter-03/#ch03": PUBLIC_SITE + "/ko/chapter-03/#ch03",
        }
        for href, expected in examples.items():
            with self.subTest(href=href):
                self.assertEqual(print_link(base + href, base, articles), expected)
        self.assertEqual(
            print_link(PUBLIC_SITE + "/ko/chapter-02/#ch02-v2-s1", base, articles),
            "#section-2",
        )
        self.assertEqual(
            print_link("https://maokami.github.io/programming-languages/", base, articles),
            "https://maokami.github.io/programming-languages/",
        )


class VolumeTest(unittest.TestCase):
    def test_all_part_boundaries_and_supplements(self):
        parts = (
            ["part-1", "chapter-01", "chapter-02", "chapter-03"],
            ["part-2", "chapter-04", "chapter-05", "chapter-06", "chapter-07"],
            ["part-3", "chapter-08", "chapter-09"],
            ["part-4", "chapter-10", "chapter-11"],
        )
        for ko in (False, True):
            for volume, expected in zip(VOLUMES[1:], parts):
                with self.subTest(volume=volume, ko=ko):
                    [(_, sources)] = publication_groups(volume, ko)
                    prefix = "/ko" if ko else ""
                    self.assertEqual(
                        [item.path for item in sources],
                        [f"{prefix}/{slug}/index.html" for slug in expected],
                    )
            full = [source.key for _, sources in publication_groups("full", ko) for source in sources]
            self.assertEqual(full, [*parts[0], *parts[1], *parts[2], *parts[3], "glossary", "sources"])
            for chapter in range(1, 12):
                [(_, [source])] = publication_groups("full", ko, smoke=chapter)
                self.assertEqual(source.key, f"chapter-{chapter:02}")


@unittest.skipUnless(shutil.which("jq") and shutil.which("bash"), "requires jq and Bash")
class ReleaseWorkflowTest(unittest.TestCase):
    def test_manifest_is_published_only_after_remote_pdfs_match(self):
        workflow = Path(__file__).resolve().parents[1] / ".github/workflows/build-pdfs.yml"
        self.assertNotIn("pull_request_target", workflow.read_text())
        step = workflow.read_text().split("      - name: Update the rolling PDF release\n", 1)[1]
        shell = dedent(step.split("        run: |\n", 1)[1])
        for scenario in ("retry", "first", "pdf-size", "pdf-digest", "manifest-digest"):
            with self.subTest(scenario=scenario), TemporaryDirectory() as folder:
                root = Path(folder)
                artifacts = root / "pdf-release"
                artifacts.mkdir()
                files = {}
                for n in range(10):
                    data = f"PDF {n}".encode()
                    name = f"dt-asset-{n}.pdf"
                    (artifacts / name).write_bytes(data)
                    files[name] = {"bytes": len(data), "sha256": sha256(data).hexdigest()}
                (artifacts / "manifest.json").write_text(json.dumps({
                    "source_commit": "fixture", "files": files,
                }))
                (root / "gh").write_text(f"#!{sys.executable}\n" + dedent(r"""
                    import hashlib
                    import json
                    import os
                    import sys
                    from pathlib import Path

                    scenario = os.environ["SCENARIO"]
                    args = sys.argv[1:]
                    state_file = Path("state.json")
                    existing = state_file.exists()
                    state = json.loads(state_file.read_text()) if existing else {
                        "assets": [{"name": "manifest.json", "digest": "sha256:old", "size": 3}],
                        "isDraft": False,
                    }
                    with Path("calls").open("a") as calls:
                        print(" ".join(args), file=calls)
                    if args[:2] == ["release", "view"]:
                        if scenario == "first" and not existing:
                            sys.exit(1)
                        print(json.dumps(state))
                    elif args[:2] == ["release", "create"]:
                        state = {"assets": [], "isDraft": True}
                    elif args[:2] == ["release", "delete-asset"]:
                        state["assets"] = [a for a in state["assets"] if a["name"] != args[3]]
                    elif args[:2] == ["release", "upload"]:
                        asset = Path(args[3])
                        if scenario == "retry" and asset.name == "dt-asset-0.pdf" and not Path("failed").exists():
                            Path("failed").touch()
                            sys.exit(1)
                        data = asset.read_bytes()
                        digest = "sha256:" + hashlib.sha256(data).hexdigest()
                        if (scenario == "pdf-digest" and asset.name == "dt-asset-9.pdf"
                                or scenario == "manifest-digest" and asset.name == "manifest.json"):
                            digest = "sha256:wrong"
                        size = len(data) + (scenario == "pdf-size" and asset.name == "dt-asset-9.pdf")
                        state["assets"] = [a for a in state["assets"] if a["name"] != asset.name]
                        state["assets"].append({"name": asset.name, "size": size, "digest": digest})
                    elif args[:2] == ["release", "edit"] or args[0] == "api":
                        state["isDraft"] = False
                    else:
                        sys.exit(2)
                    state_file.write_text(json.dumps(state))
                """).lstrip())
                (root / "sleep").write_text("#!/bin/sh\nexit 0\n")
                for executable in ("gh", "sleep"):
                    (root / executable).chmod(0o755)
                env = dict(os.environ, PATH=f"{root}:{os.environ['PATH']}", SCENARIO=scenario,
                           SOURCE_COMMIT="fixture", GITHUB_REPOSITORY="Maokami/lean4-dependent-types")
                result = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", shell],
                                        check=False, cwd=root, env=env, capture_output=True, text=True)
                calls = (root / "calls").read_text().splitlines()
                uploads = [line.split()[3] for line in calls if line.startswith("release upload")]
                manifest = "pdf-release/manifest.json"
                state = json.loads((root / "state.json").read_text())
                has_manifest = any(a["name"] == "manifest.json" for a in state["assets"])
                if scenario in ("first", "retry"):
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(set(uploads[:-1]), {f"pdf-release/{name}" for name in files})
                    self.assertEqual(uploads[-1], manifest)
                    self.assertTrue(has_manifest)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(has_manifest)


def verify_smoke(folder=None):
    from pypdf import PdfReader

    folder = Path(folder or Path(os.environ["RUNNER_TEMP"]) / "pdf-smoke")
    for edition, phrase in (("en", "Functions"), ("ko", "함수")):
        reader = PdfReader(folder / f"dt-chapter-02-{edition}.pdf")
        text = " ".join(" ".join(page.extract_text().split()) for page in reader.pages)
        if edition == "ko" and "".join(TRANSLATION_NOTICE.split()) in "".join(text.split()):
            phrase = "Functions"
        assert len(reader.pages) >= 2 and phrase in text, edition
        assert "\ufffd" not in text, edition
        assert len(reader.outline[0]) >= 1, edition


def verify_release(folder=None, source_commit=None):
    from pypdf import PdfReader

    folder = Path(folder or Path(os.environ["RUNNER_TEMP"]) / "pdf-release")
    manifest = json.loads((folder / "manifest.json").read_text())
    assert manifest["source_commit"] == (source_commit or os.environ["GITHUB_SHA"])
    expected = {f"dt-{part}-{edition}.pdf" for part in ("book", *VOLUMES[1:]) for edition in ("en", "ko")}
    assert set(manifest["files"]) == expected
    for name, metadata in manifest["files"].items():
        path = folder / name
        assert path.stat().st_size == metadata["bytes"], name
        assert sha256(path.read_bytes()).hexdigest() == metadata["sha256"], name
        reader = PdfReader(path)
        assert len(reader.pages) == metadata["pages"] and reader.outline, name


if __name__ == "__main__":
    unittest.main()
