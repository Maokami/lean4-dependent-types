"""Build both editions of the textbook and their navigation in site/html-multi."""
import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from editions import render, titles, update_pages, write_legacy_chapter_notices
from korean_site import publish
from lean_playground import enhance_lean_playground
from lean_sources import write_lean_sources
from polish import apply_moved_anchors, polish_page
from review_index import (
    write_contributions,
    write_open_notes_snapshot,
    write_reader_notes_snapshot,
)
from study import finish_chapters
from term_popovers import annotate_first_terms
from translation import CHAPTERS
from ui_enhancements import enhance_reader
from workbook import write_starters

ROOT = Path(__file__).resolve().parent
LICENSE_URL = "https://github.com/Maokami/lean4-dependent-types#%EB%9D%BC%EC%9D%B4%EC%84%A0%EC%8A%A4"
LICENSE_SOURCE = Path(__file__).resolve().parents[1]
LICENSE_FILES = {"LICENSE": "LICENSE.txt", "LICENSE-CONTENT": "LICENSE-CONTENT.txt"}
LICENSE_NOTICE = {
    "en": ("Text: <a href=\"{root}LICENSE-CONTENT.txt\">CC BY 4.0</a> · Code, including every Lean block and "
           "starter file: <a href=\"{root}LICENSE.txt\">Apache-2.0</a> · Third-party components keep their own "
           "licences. By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code."),
    "ko": ("본문: <a href=\"{root}LICENSE-CONTENT.txt\">CC BY 4.0</a> · 모든 Lean 블록과 시작 파일을 포함한 코드: "
           "<a href=\"{root}LICENSE.txt\">Apache-2.0</a> · 제3자 구성 요소는 원래 라이선스를 따릅니다. "
           "기여(PR, 정정 Issue, 사이트 의견 창 제출)를 제출하면 저장소 조건(본문 CC BY 4.0, 코드 Apache-2.0)으로 쓰이는 데 동의한 것으로 봅니다."),
}
LICENSE_LINK = {"en": "Licence details", "ko": "라이선스 안내"}


def license_footer(language, depth):
    """A notice at the end of <main>; depth is the page's directory depth below the site root."""
    notice = LICENSE_NOTICE[language].format(root="../" * depth)
    return (f'<footer class="license-notice" lang="{language}"><p>{notice}'
            f' <a href="{LICENSE_URL}">{LICENSE_LINK[language]}</a></p></footer>')


THIRD_PARTY = ROOT / "third-party"


def verify_typescript(repo_root=None, *, strict=False):
    root = Path(repo_root) if repo_root is not None else ROOT.parent
    ts_build = root / "ts" / "build.ts"
    if not ts_build.is_file():
        if strict:
            raise FileNotFoundError(f"Missing TypeScript build script: {ts_build}")
        return
    if not (shutil.which("node") and shutil.which("tsc") and shutil.which("esbuild")):
        if strict:
            raise RuntimeError("node, tsc, and esbuild are required for strict TypeScript verification")
        return
    subprocess.run(["node", str(ts_build), "--check"], cwd=root, check=True)


def copy_licenses(stage):
    for source, published in LICENSE_FILES.items():
        text = (LICENSE_SOURCE / source).read_text(encoding="utf-8")
        (stage / source).write_text(text, encoding="utf-8")
        (stage / published).write_text(text, encoding="utf-8")
    notices = Path(__file__).resolve().parent / "third-party"
    for name in ("THIRD-PARTY-NOTICES.txt", "OFL-1.1-KaTeX-fonts.txt"):
        (stage / name).write_text((notices / name).read_text(encoding="utf-8"), encoding="utf-8")
    if (stage / "static").is_dir():
        (stage / "static" / "THIRD-PARTY-NOTICES.txt").write_text(
            (notices / "THIRD-PARTY-NOTICES.txt").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
    fonts = stage / "-verso-data" / "katex" / "fonts"
    if fonts.is_dir():
        (fonts / "OFL.txt").write_text((notices / "OFL-1.1-KaTeX-fonts.txt").read_text(encoding="utf-8"),
                                       encoding="utf-8")


def source_commit():
    try:
        commit = subprocess.check_output(
            ["git", "rev-parse", "--verify", "HEAD^{commit}"],
            cwd=ROOT, stderr=subprocess.DEVNULL, text=True,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        commit = ""
    if re.fullmatch(r"[0-9a-f]{40}", commit):
        return commit
    print("Warning: book source commit unavailable; recording unknown", file=sys.stderr)
    return "unknown"


def partial_root(work, present):
    """A copy of the root manuscript without the chapters that are not written yet."""
    missing = [n for n in CHAPTERS if n not in present]
    print("Preview without chapters:", *missing, file=sys.stderr)
    source = (ROOT / "DTBook.lean").read_text()
    for n in missing:
        source = source.replace(f"import DTBook.Ch{n:02}\n", "").replace(f"{{include 1 DTBook.Ch{n:02}}}\n", "")
    (work / "PartialBook.lean").write_text(source)
    modules = [f"+DTBook.Ch{n:02}" for n in sorted(present)]
    subprocess.run(["lake", "build", *modules, "+DTBook.Glossary", "+DTBook.Sources"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--root=" + str(work), "-o", str(work / "PartialBook.olean"),
                    str(work / "PartialBook.lean")], cwd=ROOT, check=True)
    main = (ROOT / "Main.lean").read_text().replace("import DTBook", "import PartialBook").replace(
        "(%doc DTBook)", "(%doc PartialBook)")
    (work / "RenderPartial.lean").write_text(main)
    return work / "RenderPartial.lean"


def apply_edition_moves(stage, mapping, untranslated):
    if not untranslated or not mapping.exists():
        apply_moved_anchors(stage, mapping)
        return

    def apply_one_edition(root, mapping_file, view):
        view.mkdir()
        for entry in root.iterdir():
            if entry.name != "ko":
                (view / entry.name).symlink_to(entry.resolve())
        (view / "ko").symlink_to(".", target_is_directory=True)
        apply_moved_anchors(view, mapping_file)

    with TemporaryDirectory(dir=stage.parent) as temporary:
        work = Path(temporary)
        apply_one_edition(stage, mapping, work / "english")
        unavailable = {f"chapter-{n:02}" for n in untranslated}
        unavailable_pages = {path for chapter in unavailable
                             for path in (f"{chapter}/", f"{chapter}/index.html")}
        moves = json.loads(mapping.read_text(encoding="utf-8"))
        korean_moves = {
            chapter: {anchor: target for anchor, target in targets.items()
                      if target.partition("#")[0] not in unavailable_pages}
            for chapter, targets in moves.items() if chapter not in unavailable
        }
        korean_mapping = work / "korean-moves.json"
        korean_mapping.write_text(json.dumps(korean_moves), encoding="utf-8")
        apply_one_edition(stage / "ko", korean_mapping, work / "korean")


def build(partial=False):
    verify_typescript()
    commit = source_commit()
    site = ROOT / "site"
    site.mkdir(exist_ok=True)
    present = set(titles()) if partial else set(CHAPTERS)
    with TemporaryDirectory(dir=site) as work:
        out = Path(work)
        if present == set(CHAPTERS):
            subprocess.run(["lake", "build", "+DTBook"], cwd=ROOT, check=True)
            render(ROOT / "Main.lean", out)
        else:
            render(partial_root(out, present), out, modules=out)
        stage = out / "html-multi"
        for page in [stage / "index.html", *stage.glob("*/index.html")]:
            page.write_text(page.read_text().replace(', minimum-scale=1, maximum-scale=1', ''))
        update_pages(stage)
        untranslated = publish(stage, out) or set()
        write_contributions(stage)
        finish_chapters(stage, titles(), commit)
        for page in [stage / "index.html", stage / "ko/index.html", *stage.glob("*/index.html"), *stage.glob("ko/*/index.html")]:
            if not page.is_file():
                continue
            rel = page.relative_to(stage)
            if rel.parts[0] == "lean" or re.fullmatch(r"chapter-\d\d", page.parent.name):
                continue
            text = page.read_text(encoding="utf-8")
            if "<main" in text:
                page.write_text(polish_page(text, is_chapter=False), encoding="utf-8")
        try:
            write_starters(stage, revision=commit)
        except TypeError:
            write_starters(stage)
        if (ROOT / "DTBook").is_dir():
            write_lean_sources(stage, root=ROOT)
            enhance_lean_playground(stage)
            write_open_notes_snapshot(stage)
            write_reader_notes_snapshot(stage)
            annotate_first_terms(stage)
            enhance_reader(stage)
        copy_licenses(stage)
        write_legacy_chapter_notices(stage)
        (stage / "release.json").write_text(
            json.dumps({"source_commit": commit}) + "\n", encoding="utf-8"
        )
        meta = f'<meta name="book-source-commit" content="{commit}">'
        for page in stage.rglob("*.html"):
            html = page.read_text(encoding="utf-8")
            relative = page.relative_to(stage)
            if (
                "</main>" in html
                and "data-workbook-fullscreen" not in html
                and (relative.parts[0] != "lean" or relative.as_posix() == "lean/index.html")
            ):
                language = "ko" if relative.parts[0] == "ko" else "en"
                head, tail = html.rsplit("</main>", 1)
                depth = 0 if "<base href" in html else len(relative.parts) - 1
                html = head + license_footer(language, depth) + "</main>" + tail
            if "</head>" in html:
                html = html.replace("</head>", f"{meta}</head>", 1)
            else:
                html = html.replace("<title>", f"{meta}<title>", 1)
            page.write_text(html, encoding="utf-8")
        apply_edition_moves(stage, ROOT / "moved-anchors.json", untranslated)
        destination = site / "html-multi"
        if destination.exists():
            destination.rename(out / "previous")
        stage.rename(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edition", choices=["en"], default="en")
    parser.add_argument("--partial", action="store_true",
                        help="preview only the chapters present in this checkout (not for publishing)")
    args = parser.parse_args()
    build(args.partial)
