"""Check the rendered site: reader tools, Lean workbooks, and parity between the two editions."""
import json
import re
import struct
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit

from editions import FIRST_EDITION, FIRST_EDITION_MOVED, titles
from lean_playground import lean_module_paths, playground_config, playground_link
from polish import check_redundant_lean_labels
from study import DISCUSSION_CATEGORY, ReaderLocations, SECTIONS, discussions_config
from translation import publishable, state
from workbook import live_project, present, starter
from sheets import KINDS, published_name, sheet_chapters, standalone

ROOT = Path(__file__).resolve().parent / "site/html-multi"


# First-edition addresses that the second edition must not resolve (PR #58 review): the 1st edition's
# length-one vector example, a hashed passage in its Chapter 1, and a numbered section.
FIRST_EDITION_LINKS = {1: ["ch01-s1-p-d5ce3dcef4b6", "ch01-s1"], 5: ["ch05-s1-p-example-5-1", "ch05-s1"],
                       6: ["ch06-s2-p-definition-6-1"]}
FIRST_EDITION_ID = re.compile(r'\bid="ch[0-9]{2}-s[0-9]+(?:-[^"]*)?"')


class Chapter(HTMLParser):
    def __init__(self):
        super().__init__()
        self.passages = []
        self.panels = []
        self.labs = []
        self.links = []
        self.scripts = []
        self.compose = {}

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "data-passage" in a:
            self.passages.append(a["id"])
        if tag == "aside" and "data-chapter" in a:
            self.panels.append(a)
        if tag == "div" and "lean-lab" in a.get("class", "").split():
            self.labs.append(a)
        if tag == "script":
            self.scripts.append(a.get("src"))
        if tag == "a" and "href" in a:
            self.links.append(a["href"] or "")
            if "data-compose" in a:
                self.compose[a["data-compose"]] = a["href"] or ""


def parsed(page):
    chapter = Chapter()
    chapter.feed(page)
    return chapter


def check_chapter(i, page, ko, served_revision):
    chapter = parsed(page)
    assert page.index('<div class="split-toc">') < page.index('<div class="split-toc book">'), i
    assert len(chapter.passages) == len(set(chapter.passages)) >= 5, i
    assert all(anchor.startswith(f"ch{i:02}-v2-") for anchor in chapter.passages), i
    # Second-edition sections are tagged chNN-v2-sK, so no first-edition passage or section ID resolves here;
    # reader.js opens such a link at the chapter top with a first-edition notice.
    assert not FIRST_EDITION_ID.search(page), (i, FIRST_EDITION_ID.search(page)[0])
    assert not any(f'id="{old}"' in page for old in FIRST_EDITION_LINKS.get(i, [])), i
    redundant = check_redundant_lean_labels(page)
    assert not redundant, (i, "redundant Lean label", redundant)
    assert 'href="static/textbook-ui.css"' in page, i
    assert page.index('href="static/reader.css"') < page.index('href="static/textbook-ui.css"'), i
    assert 'class="chapter-guide"' in page, (i, ko, "missing chapter-guide")
    assert 'class="lean-meta"' in page, (i, ko, "missing lean-meta")
    assert page.count('class="passage-picker"') == 1 and page.count('id="study-together"') == 1, i
    assert page.index('id="study-together"') > page.rindex('<nav class="prev-next-buttons">'), i
    assert len(chapter.panels) == 1 and chapter.panels[0]["data-chapter"] == f"{i:02}", i
    panel = chapter.panels[0]
    revision = panel["data-revision"]
    assert panel["data-first-edition"] == FIRST_EDITION, i
    assert revision == served_revision, i
    assert panel["data-tag"] == f"Chapter {i:02}" and panel["data-site"].endswith("/"), i
    inline = "data-intake-endpoint" in panel
    assert any("lean4-dependent-types/issues/new?" in link for link in chapter.links) == (not inline), i
    for action in ("question", "correction"):
        assert page.count(f'data-compose="{action}"') == 1, (i, action)
    check_discussions(i, page, chapter, panel, inline)
    composer = f"static/composer.js?rev={revision}"
    assert chapter.scripts.count(composer) == chapter.scripts.count(f"static/study.js?rev={revision}") == 1, i
    assert chapter.scripts.index("static/study-math.js") < chapter.scripts.index(composer), i
    assert chapter.scripts.count(f"static/workbook.js?rev={revision}") == 1, i
    source = f"/blob/{revision}/verso/DTBook/{'Translations/' if ko else ''}Ch{i:02}.lean"
    assert any(link.endswith(source) for link in chapter.links), (i, source)
    assert "docs/reader-guide.ko.md" in page and '<details class="feedback-progress">' in page, i
    if i in sheet_chapters():
        check_sheet_panel(i, page, chapter, ko)
        assert page.index('<nav class="edition-switch"') > page.index(f'<h1 id="ch{i:02}"'), i
        return chapter
    for name in SECTIONS[1 if ko else 0]:
        assert f'>{name}<span' in page, (i, name)
    kinds = [page.index(f'data-kind="{kind}"') for kind in ("exercises", "solutions", "sources")]
    assert kinds == sorted(kinds), i
    assert len(chapter.labs) == 1, i
    lab = chapter.labs[0]
    assert kinds[0] < page.index('class="lean-lab"') < kinds[1], i
    assert lab["data-starter"] == f"lean/chapter-{i:02}.lean" and lab["data-project"] == live_project(), i
    assert lab["data-starter"] in chapter.links, i
    assert page.index('<nav class="edition-switch"') > page.index(f'<h1 id="ch{i:02}"'), i
    return chapter


def check_sheet_panel(i, page, chapter, ko):
    """A chapter with separate sheets offers them once, after its text, in the reader's edition."""
    assert page.count('class="sheet-panel"') == 1 and not chapter.labs, i
    assert page.index('class="sheet-panel"') < page.rindex('<nav class="prev-next-buttons">'), i
    for name in SECTIONS[1 if ko else 0]:
        assert f'>{name}<span' not in page, (i, name)
    for kind in KINDS:
        target = f"lean/{published_name(i, kind, ko)}"
        assert target in chapter.links, (i, target)
        assert (ROOT / target).read_text() == standalone(i, kind, ko), (i, target, "published sheet is out of date")


def check_discussions(i, page, chapter, panel, inline):
    """Discussions UI exactly when the build had both IDs; otherwise questions stay issues."""
    configured = discussions_config()
    tag = f"%22Chapter+{i:02}%22"
    if configured:
        assert tuple(panel.get(f"data-{name}") for name in (
            "discussion-repo-id", "question-category-id", "discussion-category-id")) == configured, i
        assert panel["data-discussion-category"] == DISCUSSION_CATEGORY, i
        assert page.count('<details class="discussion-panel">') == page.count('id="chapter-discussion"') == 1, i
        assert page.count('class="giscus"') == page.count('class="question-feed"') == 1, i
        assert page.index('class="chapter-questions"') < page.index('id="chapter-discussion"'), i
        assert page.index('id="chapter-discussion"') < page.index('<details class="feedback-progress">'), i
        assert any("/discussions?" in link and "is%3Aunanswered" in link and tag in link for link in chapter.links), i
        if not inline:
            assert "/discussions/new?category=q-a&title=%5BChapter+" in chapter.compose["question"], i
    else:
        assert not any(name.startswith(("data-discussion", "data-question")) for name in panel), i
        assert "discussion-panel" not in page and 'class="giscus"' not in page and "/discussions" not in page, i
        if not inline:
            assert "/issues/new?title=%5BChapter+" in chapter.compose["question"], i
    if not inline:
        assert "/issues/new?title=%5BChapter+" in chapter.compose["correction"], i


def check_registry(path, page, served_revision, i):
    registry = path.with_name("reader-location.json")
    if "<main>" not in page:
        assert not registry.exists(), path
        return
    locations = ReaderLocations()
    locations.feed(page[page.index("<main>"):page.index("</main>")])
    data = json.loads(registry.read_text())
    assert data["revision"] == served_revision, path
    assert f"ch{i:02}" in data["anchors"] and len(data["anchors"]) >= 5, path
    assert set(data["anchors"]).issubset(locations.anchors), path


def main():
    names = titles()
    served_revision = json.loads((ROOT / "release.json").read_text())["source_commit"]
    for i in names:
        path = ROOT / f"chapter-{i:02}/index.html"
        page = path.read_text()
        check_chapter(i, page, False, served_revision)
        check_registry(path, page, served_revision, i)
        if i in present():
            published = (ROOT / f"lean/chapter-{i:02}.lean").read_text()
            assert published == starter(i), (i, "published starter is out of date")
    for asset in ("study.js", "study-math.js", "composer.js", "composer.css", "workbook.js",
                  "reader.js", "reader.css", "korean-search.js", "textbook-ui.css",
                  "lean-playground.css", "lean-playground.js"):
        assert (ROOT / "static" / asset).is_file(), asset
    assert (ROOT / "lean/index.html").is_file()
    check_lean_sources_and_playground(ROOT, names)
    # Licences travel with the published site, its pages and every standalone starter.
    for name, marker in (("LICENSE.txt", "Apache License"), ("LICENSE-CONTENT.txt", "Attribution 4.0 International")):
        assert marker in (ROOT / name).read_text(encoding="utf-8"), name
        assert (ROOT / name.removesuffix(".txt")).is_file(), name
    assert 'href="../LICENSE.txt"' in (ROOT / "lean/index.html").read_text(encoding="utf-8")
    for starter_file in sorted((ROOT / "lean").glob("chapter-*.lean")):
        head = starter_file.read_text(encoding="utf-8").splitlines()[:3]
        assert head[0] == "-- SPDX-License-Identifier: Apache-2.0", starter_file.name
        assert "https://www.apache.org/licenses/LICENSE-2.0" in "\n".join(head), starter_file.name
    for page in [ROOT / "index.html", *ROOT.glob("*/index.html"), *ROOT.glob("ko/*/index.html"), ROOT / "ko/index.html"]:
        html = page.read_text(encoding="utf-8")
        if "<main" in html and page.parent.name != "lean":
            assert html.count('class="license-notice"') == 1 and 'href="LICENSE.txt"' in html, page
    check_third_party(ROOT)
    # Addresses of first-edition chapters without a second-edition page lead to the chapter that took over.
    for n, (_, _, moved) in FIRST_EDITION_MOVED.items():
        assert n not in names, n
        for prefix in ("", "ko/"):
            notice = (ROOT / f"{prefix}chapter-{n:02}/index.html").read_text(encoding="utf-8")
            assert f'href="../{"../ko/" if prefix else ""}chapter-{moved:02}/index.html"' in notice, (prefix, n)
            assert "<main" not in notice and "blob/3ffd306" in notice, (prefix, n)
    mode = "Q&A Discussions and giscus chapter threads" if discussions_config() else "issue-based questions"
    print(f"{len(names)} chapters checked, with reader tools ({mode}), sheet panels and first-edition address handling.")

    translated = 0
    states = {number: state(number) for number in names}
    available = publishable(states)
    for number in names:
        slug = f"chapter-{number:02}"
        english = (ROOT / slug / "index.html").read_text()
        status = states[number]
        if status == "current" and number not in available:
            status = "stale"  # waits for an imported chapter's translation
        if status != "current":
            assert f"ko/index.html#ch{number:02}" in english, number
            korean = ROOT / "ko" / slug / "index.html"
            if status == "stale":
                page = korean.read_text()
                assert "<title>번역 갱신 대기</title>" in page, number
                assert f'id="original" href="../../{slug}/index.html"' in page, number
                assert 'href="../index.html">한국어판 목차</a>' in page, number
                assert 'document.querySelector("#original").hash=location.hash' in page, number
                assert not korean.with_name("reader-location.json").exists(), number
            else:
                assert not korean.exists(), number
            continue
        translated += 1
        path = ROOT / "ko" / slug / "index.html"
        korean = path.read_text()
        assert f'href="ko/{slug}/index.html">한국어</a>' in english, number
        assert f'href="{slug}/index.html">English</a>' in korean, number
        assert '<html lang="ko">' in korean and '<base href="../../">' in korean, number
        en = parsed(english)
        ko = check_chapter(number, korean, True, served_revision)
        check_registry(path, korean, served_revision, number)
        assert en.passages == ko.passages, (slug, "bilingual passage IDs")
        assert en.panels[0]["data-revision"] == ko.panels[0]["data-revision"], number
        if number in present():
            assert en.labs[0]["data-starter"] == ko.labs[0]["data-starter"], number
    print(f"Korean edition: {translated} current chapters with passage parity; the others link to the English text.")

    # Both language choices should open the same book UI, including when the sidebar is collapsed.
    for relative, alternate in [("index.html", "ko/index.html"), ("ko/index.html", "index.html")]:
        home = (ROOT / relative).read_text()
        for element in ("<header>", 'id="toggle-toc"', 'class="split-toc book"', 'class="titlepage"',
                        'class="prev-next-buttons"', 'href="book.css"', 'class="edition-switch"',
                        'class="course-toc"'):
            assert element in home, (relative, element)
        assert f'href="{alternate}"' in home.split('class="edition-switch"', 1)[1].split("</nav>", 1)[0]
    ko_home = (ROOT / "ko/index.html").read_text()
    assert '<base href="../">' in ko_home and '<html lang="ko">' in ko_home
    for n in names:
        assert ko_home.count(f'id="ch{n:02}"') == 1, n
    assert 'id="preface-1"' in ko_home
    print("Both homepages share the reader layout, edition switch and chapter targets.")

    # Published Korean search results must point to a real passage in this edition.
    search = json.loads((ROOT / "ko/search-passages.json").read_text())
    assert search and any(href.startswith("ko/index.html#preface-") for _, href, _ in search)
    pages = {}
    for _, href, snippet in search:
        dest = urlsplit(href)
        assert dest.path.startswith("ko/") and dest.fragment and snippet
        if dest.path not in pages:
            pages[dest.path] = (ROOT / dest.path).read_text()
        assert f'id="{dest.fragment}"' in pages[dest.path], href
    terms = json.loads((ROOT / "ko/terms.json").read_text())
    assert terms and all(entry["ko"] for entry in terms)
    for name in ("index.html", "ko/index.html", *(f"chapter-{n:02}/index.html" for n in names)):
        assert "maximum-scale=1" not in (ROOT / name).read_text(), name
    print("Korean search, terminology data and page metadata checked.")


def check_lean_sources_and_playground(site, names):
    """Verify grouped lean/index.html, 27 sheet downloads, 12 module pages, and Playground wiring."""
    base_url, project = playground_config()
    known = lean_module_paths()
    index_html = (site / "lean/index.html").read_text(encoding="utf-8")
    assert 'id="group-part-1"' in index_html and 'id="group-part-2"' in index_html and 'id="group-part-3"' in index_html
    assert 'id="group-downloads"' in index_html
    downloads_section = index_html.split('id="group-downloads"', 1)[1].split("</section>", 1)[0]
    expected_sheets = [published_name(n, kind, False) for n in sheet_chapters() for kind in KINDS]
    assert len(expected_sheets) == 27, len(expected_sheets)
    for rel in expected_sheets:
        assert f'href="{rel}"' in downloads_section, rel
        assert (site / "lean" / rel).is_file(), rel
    for n in sheet_chapters():
        for kind in KINDS:
            assert (site / "lean" / published_name(n, kind, True)).is_file(), (n, kind)
    stems = sorted({Path(p).stem for p in known.values()})
    assert len(stems) == 12, stems
    for stem in stems:
        mod_page = site / "lean" / f"{stem}.html"
        assert mod_page.is_file(), mod_page
        mod_html = mod_page.read_text(encoding="utf-8")
        assert 'class="lean-toolbar"' in mod_html, stem
        assert 'src="../static/lean-playground.js"' in mod_html, stem
        assert (f'data-lean-module="{stem}"' in index_html), stem
        if base_url:
            expected_pg = playground_link(base_url, project, stem, known)
            assert expected_pg and f'href="{expected_pg.replace("&", "&amp;")}"' in mod_html, stem
        else:
            assert 'lean-playground-btn' not in mod_html, stem

    if base_url:
        proj_pg = playground_link(base_url, project)
        assert f'href="{proj_pg}"' in index_html, proj_pg
        assert index_html.count('class="lean-row-playground"') == len(stems)
    else:
        assert 'lean-playground-btn' not in index_html
        assert 'class="lean-row-playground"' not in index_html

    for rel in ("index.html", "ko/index.html"):
        home = (site / rel).read_text(encoding="utf-8")
        assert 'class="lean-env-banner"' in home, rel
        assert 'href="lean/index.html"' in home, rel
        assert 'codespaces.new/Maokami/lean4-dependent-types' in home, rel
        assert ('lean-playground-btn' in home) == bool(base_url), (rel, base_url)
    print(f"Lean sources ({len(stems)} modules, {len(expected_sheets)} sheet downloads) and Playground ({'on: ' + project if base_url else 'off'}) checked.")


# Files that Verso copies into the site. Each must be covered by THIRD-PARTY-NOTICES.txt;
# a new file (for example after a Verso upgrade) fails until its licence is recorded.
THIRD_PARTY_FILES = {
    "-verso-data/katex/katex.js", "-verso-data/katex/katex.css", "-verso-data/popper.min.js",
    "-verso-data/tippy-bundle.umd.min.js", "-verso-data/tippy-border.css", "-verso-search/elasticlunr.min.js",
    "-verso-search/fuzzysort.min.js", "-verso-search/search-box.js", "-verso-search/unicode-input.min.js",
    "-verso-search/unicode-input-component.min.js",
}
VERSO_FILES = {
    "-verso-data/katex/math.js", "-verso-search/domain-mappers.js", "-verso-search/search-config.js",
    "-verso-search/search-highlight.js", "-verso-search/search-init.js", "-verso-search/search-page.js",
    "-verso-search/domain-display.css", "-verso-search/search-box.css", "-verso-search/search-highlight.css",
    "-verso-search/search-page.css",
}
GENERATED = re.compile(r"-verso-search/searchIndex(?:_\d+\.[0-9a-f]+)?\.js|.*\.(?:map|d\.ts)|-verso-search/(?:jsconfig\.json|README\.txt|licenses\.md)")


KATEX_FONTS = {f"{name}.{ext}" for ext in ("ttf", "woff", "woff2") for name in (
    "KaTeX_AMS-Regular", "KaTeX_Caligraphic-Bold", "KaTeX_Caligraphic-Regular", "KaTeX_Fraktur-Bold",
    "KaTeX_Fraktur-Regular", "KaTeX_Main-Bold", "KaTeX_Main-BoldItalic", "KaTeX_Main-Italic", "KaTeX_Main-Regular",
    "KaTeX_Math-BoldItalic", "KaTeX_Math-Italic", "KaTeX_SansSerif-Bold", "KaTeX_SansSerif-Italic",
    "KaTeX_SansSerif-Regular", "KaTeX_Script-Regular", "KaTeX_Size1-Regular", "KaTeX_Size2-Regular",
    "KaTeX_Size3-Regular", "KaTeX_Size4-Regular", "KaTeX_Typewriter-Regular")}
# Official licence texts; every shipped notice must contain them in full (whitespace aside).
REFERENCE = Path(__file__).resolve().parent / "third-party" / "reference"
SECTION_LICENCE = {"MIT": "MIT.txt", "W3C-20150513": "W3C-2023.txt"}


def normalized(text):
    return " ".join(text.split())


def font_names(path):
    """Name-table strings of a TrueType font: copyright (0), family (1), licence description (13)."""
    data = path.read_bytes()
    tables = struct.unpack(">H", data[4:6])[0]
    for i in range(tables):
        tag, _, offset, _ = struct.unpack(">4sIII", data[12 + 16 * i:28 + 16 * i])
        if tag == b"name":
            break
    else:
        raise AssertionError(f"{path.name}: no name table")
    _, count, strings = struct.unpack(">HHH", data[offset:offset + 6])
    found = {}
    for i in range(count):
        platform, _, _, name_id, length, start = struct.unpack(">6H", data[offset + 6 + 12 * i:offset + 18 + 12 * i])
        raw = data[offset + strings + start:offset + strings + start + length]
        found.setdefault(name_id, raw.decode("utf-16-be") if platform in (0, 3) else raw.decode("latin-1"))
    return found


def notice_sections(notices):
    """Split THIRD-PARTY-NOTICES.txt into {title: (spdx, text)}."""
    sections = {}
    for chunk in notices.split("=" * 72)[1:]:
        lines = chunk.strip("\n").split("\n")
        spdx = next(line.split(": ", 1)[1] for line in lines if line.startswith("SPDX-License-Identifier: "))
        sections[lines[0]] = (spdx, chunk)
    return sections


def check_third_party(site):
    notices = (site / "THIRD-PARTY-NOTICES.txt").read_text(encoding="utf-8")
    ofl = (site / "OFL-1.1-KaTeX-fonts.txt").read_text(encoding="utf-8")
    fonts = site / "-verso-data/katex/fonts"
    assert (fonts / "OFL.txt").read_text(encoding="utf-8") == ofl, "fonts/OFL.txt differs from the OFL notice"
    assert normalized((REFERENCE / "OFL-1.1.txt").read_text()) in normalized(ofl), "OFL 1.1 text incomplete"
    # Each MIT or W3C notice carries the complete licence text, not only its copyright lines.
    sections = notice_sections(notices)
    for title, (spdx, text) in sections.items():
        if spdx in SECTION_LICENCE:
            reference = (REFERENCE / SECTION_LICENCE[spdx]).read_text()
            assert normalized(reference) in normalized(text), f"{title}: {spdx} licence text incomplete"
    assert {spdx for spdx, _ in sections.values()} >= {"MIT", "OFL-1.1", "W3C-20150513", "Apache-2.0"}
    for holder in ("Copyright (C) 2013 by Oliver Nightingale", "Copyright (C) 2015 by Wei Song",
                   "Copyright (C) 2017 Oliver Nightingale, Copyright (C) 2017 Wei Song"):
        assert holder in notices, holder
    # The font set is fixed: a new or missing font file fails until the OFL notice is reviewed.
    present = {p.name for p in fonts.iterdir() if p.is_file() and p.name != "OFL.txt"}
    assert present == KATEX_FONTS, f"KaTeX font files changed: +{sorted(present - KATEX_FONTS)} -{sorted(KATEX_FONTS - present)}"
    header = ofl[:ofl.index("SIL OPEN FONT LICENSE")]
    for name in sorted(n for n in present if n.endswith(".ttf")):
        names = font_names(fonts / name)
        assert "Design Science" in names.get(0, "") and "Khan Academy" in names.get(0, ""), name
        reserved = re.search(r"Reserved Font Name ([\w-]+)", names.get(13, ""))
        assert reserved and reserved[1] + "," in header.replace(".", ","), f"{name}: Reserved Font Name not in the OFL notice"
        assert "Design Science" in header and "Khan Academy" in header
    shipped = {p.relative_to(site).as_posix() for d in ("-verso-data", "-verso-search") for p in (site / d).rglob("*")
               if p.is_file() and not p.is_relative_to(fonts)}
    unknown = {p for p in shipped if not GENERATED.fullmatch(p)} - THIRD_PARTY_FILES - VERSO_FILES
    assert not unknown, f"Record the licence of these site files in verso/third-party: {sorted(unknown)}"
    for path in THIRD_PARTY_FILES & shipped:
        assert path in notices or path.rsplit("/", 1)[0] + "/" in notices, path


if __name__ == "__main__":
    main()
