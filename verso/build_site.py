"""Build both editions of the textbook and their navigation in site/html-multi."""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from editions import render, titles, update_pages
from korean_site import publish
from study import finish_chapters
from translation import CHAPTERS
from workbook import write_starters

ROOT = Path(__file__).resolve().parent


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


def build(partial=False):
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
            # Let readers zoom.
            page.write_text(page.read_text().replace(', minimum-scale=1, maximum-scale=1', ''))
        update_pages(stage)
        publish(stage, out)
        finish_chapters(stage, titles(), commit)
        write_starters(stage)
        (stage / "release.json").write_text(
            json.dumps({"source_commit": commit}) + "\n", encoding="utf-8"
        )
        meta = f'<meta name="book-source-commit" content="{commit}">'
        for page in stage.rglob("*.html"):
            html = page.read_text(encoding="utf-8")
            if "</head>" in html:
                html = html.replace("</head>", f"{meta}</head>", 1)
            else:
                # Korean translation waiting pages omit the head tags.
                html = html.replace("<title>", f"{meta}<title>", 1)
            page.write_text(html, encoding="utf-8")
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
