"""Check the rendered site: reader tools, Lean workbooks, SVG v2 diagrams, and EN/KO parity."""
import json
import re
import struct
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

from editions import (
    FIRST_EDITION,
    FIRST_EDITION_MOVED,
    PART_INTROS,
    REFERENCE_CARDS,
    book_titles,
    titles,
)
from lean_playground import lean_module_paths, playground_config
from lean_sources import PUBLISHED_MODULES
from polish import check_redundant_lean_labels
from sheets import KINDS, descriptor_name, published_name, sheet_chapters, standalone
from study import ReaderLocations, SECTIONS
from translation import publishable, state
from workbook import live_project, present, starter

ROOT = Path(__file__).resolve().parent / "site/html-multi"
BOOK_DIR = Path(__file__).resolve().parent / "DTBook"
EXPECTED_PROJECT = "DTBook"
EXPECTED_RAW_PREFIX = "/Maokami/lean4-dependent-types/main/verso/DTBook/"
EXPECTED_LEAN_CARDS = {
    2: (("SimpleMeta", "HasType.subst"), ("Ch02", "step_deterministic")),
    3: (("Ch03", "normalize"),),
    4: (("Ch04", "embed_typed"),),
    5: (("DepMeta", "Has.subst"),),
    6: (("Ch06", "ofHas"),),
    7: (("Ch07", "ofHas"),),
    8: (("Ch08", "compare_sound"),),
    9: (("Ch09", "core_sound"),),
    10: (("Ch10", "zeroPlus_typed"),),
    11: (
        ("Ch11", "conv_iff_join"),
        ("Ch11Safety", "Check.check_safe"),
        ("Ch11Comparison", "compare_mismatch_correct"),
    ),
}
PROOF_HREF_RE = re.compile(r"^lean/([A-Za-z0-9_.-]+)\.html#([^#]+)$")
DECL_SPAN_ID_RE = re.compile(r'<span id="([^"]+)">')

FIRST_EDITION_LINKS = {
    1: ["ch01-s1-p-d5ce3dcef4b6", "ch01-s1"],
    5: ["ch05-s1-p-example-5-1", "ch05-s1"],
    6: ["ch06-s2-p-definition-6-1"],
}
FIRST_EDITION_ID = re.compile(r'\bid="ch[0-9]{2}-s[0-9]+(?:-[^"]*)?"')


class Chapter(HTMLParser):
    def __init__(self):
        super().__init__()
        self.passages = []
        self.panels = []
        self.labs = []
        self.workbooks = []
        self.links = []
        self.scripts = []
        self.module_scripts = []
        self.compose = {}

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "data-passage" in a:
            self.passages.append(a["id"])
        if tag == "aside" and "data-chapter" in a:
            self.panels.append(a)
        if tag == "div" and "lean-lab" in (a.get("class") or "").split():
            self.labs.append(a)
        if "data-workbook-descriptor" in a:
            self.workbooks.append(a["data-workbook-descriptor"])
        if tag == "script":
            self.scripts.append(a.get("src"))
            if a.get("type") == "module":
                self.module_scripts.append(a.get("src"))
        if tag == "a" and "href" in a:
            self.links.append(a["href"] or "")
            if "data-compose" in a:
                self.compose[a["data-compose"]] = a["href"] or ""


def parsed(page):
    chapter = Chapter()
    chapter.feed(page)
    return chapter


class LeanCardParser(HTMLParser):
    """Extract every <details class="reading-detail"> card, its attributes, summary text, and links."""

    def __init__(self):
        super().__init__()
        self.cards = []
        self._stack = []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "details":
            classes = set((a.get("class") or "").split())
            card = None
            if "reading-detail" in classes:
                card = {
                    "attrs": a,
                    "classes": classes,
                    "summary": [],
                    "in_summary": False,
                    "links": [],
                    "has_card_actions": False,
                }
                self.cards.append(card)
            self._stack.append(card)
            return
        active = self._stack[-1] if self._stack else None
        if active is None:
            return
        if tag == "summary":
            active["in_summary"] = True
        elif tag == "div" and "lean-card-actions" in (a.get("class") or "").split():
            active["has_card_actions"] = True
        elif tag == "a" and "href" in a:
            active["links"].append((a["href"] or "", set((a.get("class") or "").split())))

    def handle_endtag(self, tag):
        if tag == "summary" and self._stack and self._stack[-1] is not None:
            self._stack[-1]["in_summary"] = False
        elif tag == "details" and self._stack:
            self._stack.pop()

    def handle_data(self, data):
        if self._stack and self._stack[-1] is not None and self._stack[-1]["in_summary"]:
            self._stack[-1]["summary"].append(data)


def parse_playground_fragment(href, expected_base):
    """Independently decode a lean4web Playground URL without calling lean_playground.playground_link."""
    parts = urlsplit(href)
    origin_path = f"{parts.scheme}://{parts.netloc}{parts.path}".rstrip("/")
    assert origin_path == expected_base.rstrip("/"), (href, expected_base)
    assert not parts.query, (href, "unexpected query string")
    assert parts.fragment, (href, "missing fragment")
    params = {}
    for item in parts.fragment.split("&"):
        assert "=" in item, (href, item)
        key, value = item.split("=", 1)
        decoded_key = unquote(key)
        assert decoded_key not in params, (href, "duplicate fragment parameter", decoded_key)
        params[decoded_key] = unquote(value)
    return params


def assert_playground_module_url(href, expected_base, expected_project, relpath):
    """Verify a decoded Playground URL selects expected_project and raw GitHub path for relpath."""
    params = parse_playground_fragment(href, expected_base)
    assert params.get("project") == expected_project, (href, params, expected_project)
    assert "url" in params and "code" not in params, (href, params)
    raw = urlsplit(params["url"])
    assert raw.scheme == "https" and raw.netloc == "raw.githubusercontent.com", (href, raw)
    assert raw.path == EXPECTED_RAW_PREFIX + relpath, (href, raw.path, relpath)
    assert (BOOK_DIR / relpath).is_file(), (relpath, "missing source file under verso/DTBook")


def check_lean_formalization_cards(i, page, ko, site=None):
    """Verify chapter data-detail-kind='lean' cards: collapsed, single valid proof anchor, and Playground URL."""
    site = Path(site) if site is not None else ROOT
    base_url, project = playground_config()
    assert project == EXPECTED_PROJECT, (project, EXPECTED_PROJECT)
    known = lean_module_paths()

    parser = LeanCardParser()
    parser.feed(page)
    for card in parser.cards:
        summary_text = "".join(card["summary"]).strip()
        if re.match(r"^Lean 4 (?:formalization|형식화)\b", summary_text):
            assert card["attrs"].get("data-detail-kind") == "lean", (i, ko, summary_text, "unclassified Lean card")

    lean_cards = [c for c in parser.cards if c["attrs"].get("data-detail-kind") == "lean"]
    expected = EXPECTED_LEAN_CARDS.get(i, ())
    assert len(lean_cards) == len(expected), (i, ko, f"expected {len(expected)} Lean card(s), found {len(lean_cards)}")

    for card, (expected_mod, expected_decl) in zip(lean_cards, expected):
        assert "open" not in card["attrs"], (i, ko, expected_mod, "Lean card must be collapsed by default")
        proof_links = [href for href, _ in card["links"] if PROOF_HREF_RE.fullmatch(href)]
        assert len(proof_links) == 1, (i, ko, expected_mod, "expected exactly 1 proof link", proof_links)
        match = PROOF_HREF_RE.fullmatch(proof_links[0])
        mod_name, decl_name = match.group(1), match.group(2)
        assert (mod_name, decl_name) == (expected_mod, expected_decl), (i, ko, (mod_name, decl_name), (expected_mod, expected_decl))

        mod_html_path = site / "lean" / f"{mod_name}.html"
        assert mod_html_path.is_file(), (i, ko, mod_html_path)
        mod_html = mod_html_path.read_text(encoding="utf-8")
        decl_ids = DECL_SPAN_ID_RE.findall(mod_html)
        assert decl_ids.count(decl_name) == 1, (i, ko, mod_name, decl_name, "missing or duplicate declaration id")

        pg_links = [
            href for href, classes in card["links"]
            if "lean-playground-btn" in classes or "#project=" in href or (base_url and href.startswith(base_url))
        ]
        if base_url:
            assert card["has_card_actions"], (i, ko, expected_mod, "missing .lean-card-actions")
            assert len(pg_links) == 1, (i, ko, expected_mod, "expected exactly 1 Playground link", pg_links)
            relpath = known.get(mod_name)
            assert relpath, (i, ko, mod_name, "unknown module path")
            assert_playground_module_url(pg_links[0], base_url, project, relpath)
        else:
            assert not card["has_card_actions"], (i, ko, expected_mod, "unexpected .lean-card-actions when disabled")
            assert len(pg_links) == 0, (i, ko, expected_mod, "unexpected Playground link when disabled", pg_links)


def check_chapter_pedagogy_and_svg(i, page, ko):
    """Verify v2 pedagogical components and accessible bilingual SVG diagrams in every chapter."""
    assert 'class="key-terms"' in page, (i, ko, "missing :::keyTerms summary card")
    assert 'class="annotated-formula"' in page, (i, ko, "missing :::annotatedFormula callout")
    assert 'id="board-exercise"' in page, (i, ko, "missing ::::proofExercise board exercise")
    assert 'class="table-scroll"' in page, (i, ko, "missing mandatory comparison table")
    figures = re.findall(r'<figure class="pl-figure syntax-figure"[^>]*>.*?</figure>', page, re.S)
    assert len(figures) >= 1, (i, ko, "missing :::figureDiagram SVG v2 figure")
    for fig in figures:
        assert 'role="img"' in fig and "<title" in fig and "<desc" in fig, (i, ko, "inaccessible SVG figure")
        assert "<figcaption>" in fig, (i, ko, "SVG figure missing figcaption")
    if i in (8, 11):
        assert 'type="radio"' in page, (i, ko, "expected zero-JS traceChoices radio stepper in Ch 08 / Ch 11")


def check_chapter(i, page, ko, served_revision):
    chapter = parsed(page)
    assert 'data-book-id="lean4-dependent-types"' in page, (i, ko)
    assert page.index('<div class="split-toc">') < page.index('<div class="split-toc book">'), i
    assert len(chapter.passages) == len(set(chapter.passages)) >= 5, i
    assert all(anchor.startswith(f"ch{i:02}-v2-") for anchor in chapter.passages), i
    assert not FIRST_EDITION_ID.search(page), (i, FIRST_EDITION_ID.search(page)[0])
    assert not any(f'id="{old}"' in page for old in FIRST_EDITION_LINKS.get(i, [])), i
    redundant = check_redundant_lean_labels(page)
    assert not redundant, (i, "redundant Lean label", redundant)
    assert 'href="static/textbook-ui.css"' in page, i
    assert page.index('href="static/reader.css"') < page.index('href="static/textbook-ui.css"'), i
    assert 'class="chapter-guide"' in page, (i, ko, "missing chapter-guide")
    assert 'class="lean-meta"' in page, (i, ko, "missing lean-meta")
    check_chapter_pedagogy_and_svg(i, page, ko)
    check_lean_formalization_cards(i, page, ko, site=ROOT)
    assert page.count('class="passage-picker"') == 1 and page.count('id="study-together"') == 1, i
    assert page.index('id="study-together"') > page.rindex('<nav class="prev-next-buttons'), i
    assert len(chapter.panels) == 1 and chapter.panels[0]["data-chapter"] == f"{i:02}", i
    panel = chapter.panels[0]
    assert panel.get("data-slug") == f"chapter-{i:02}", (i, panel)
    revision = panel["data-revision"]
    assert panel["data-first-edition"] == FIRST_EDITION, i
    assert revision == served_revision, i
    assert panel["data-tag"] == f"Chapter {i:02}" and panel["data-site"].endswith("/"), i
    # Giscus and GitHub Discussions chapter threads are retired across all chapters.
    assert "discussion-panel" not in page and 'class="giscus"' not in page and "giscus.app" not in page, i
    assert not any(name.startswith(("data-discussion", "data-question")) for name in panel), i
    assert 'id="chapter-discussion"' in page, i
    inline = "data-intake-endpoint" in panel
    assert any("lean4-dependent-types/issues/new?" in link for link in chapter.links) == (not inline), i
    for action in ("question", "correction"):
        assert page.count(f'data-compose="{action}"') == 1, (i, action)
        if not inline:
            assert f"template={action}.md" in chapter.compose[action], (i, action, chapter.compose[action])
    composer = f"static/composer.js?rev={revision}"
    assert chapter.scripts.count(composer) == chapter.scripts.count(f"static/study.js?rev={revision}") == 1, i
    assert chapter.scripts.index("static/study-math.js") < chapter.scripts.index(composer), i
    assert "static/ui-next.js" in chapter.scripts, i
    assert "static/workbook-views.mjs" in chapter.module_scripts, i
    assert 'href="static/workbook-views.css"' in page, i
    assert not any(src and "workbook.js" in src for src in chapter.scripts), i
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
    """A chapter with separate sheets offers downloads and interactive workbook descriptors."""
    assert page.count('class="sheet-panel"') == 1 and not chapter.labs, i
    assert page.index('class="sheet-panel"') < page.rindex('<nav class="prev-next-buttons'), i
    for name in SECTIONS[1 if ko else 0]:
        assert f'>{name}<span' not in page, (i, name)
    for kind in KINDS:
        target = f"lean/{published_name(i, kind, ko)}"
        assert target in chapter.links, (i, target)
        assert (ROOT / target).read_text() == standalone(i, kind, ko), (i, target, "published sheet is out of date")
    expected_descriptors = [
        f"workbooks/{descriptor_name(i, 'Exercise', ko)}",
        f"workbooks/{descriptor_name(i, 'Homework', ko)}",
    ]
    assert chapter.workbooks == expected_descriptors, (i, ko, chapter.workbooks, expected_descriptors)
    for desc_rel in expected_descriptors:
        desc_path = ROOT / desc_rel
        assert desc_path.is_file(), (i, ko, desc_path)
        payload = json.loads(desc_path.read_text(encoding="utf-8"))
        assert payload["book"] == "lean4-dependent-types", payload
        assert payload["edition"] == ("ko" if ko else "en"), payload
        assert payload["chapter"] == f"chapter-{i:02}", payload
        starter_file = (desc_path.parent / payload["starter"]).resolve()
        assert starter_file.is_file(), (desc_rel, starter_file)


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


def check_supplements_and_indexes(site):
    for _, slug, _, _, _ in PART_INTROS:
        for prefix in ("", "ko/"):
            p = site / prefix / slug / "index.html"
            assert p.is_file(), p
            html = p.read_text(encoding="utf-8")
            assert f'<h1 id="{slug}">' in html, p
            assert 'class="edition-switch"' in html, p
            assert 'src="static/ui-next.js"' in html, p
            assert 'class="prev-next-buttons chapter-pager"' in html, p

    glossary_index = json.loads((site / "static/glossary-index.json").read_text(encoding="utf-8"))
    terms = glossary_index["terms"]
    assert len(terms) >= 39, len(terms)
    for prefix in ("", "ko/"):
        g_page = (site / prefix / "glossary/index.html").read_text(encoding="utf-8")
        assert '<h1 id="glossary">' in g_page, prefix
        for slug in terms:
            assert f'id="term-{slug}"' in g_page, (prefix, slug)
        s_page = (site / prefix / "sources/index.html").read_text(encoding="utf-8")
        assert '<h1 id="sources">' in s_page, prefix
        c_page = (site / prefix / "contributions/index.html").read_text(encoding="utf-8")
        assert '<h1 id="contributions">' in c_page, prefix

    command_index = json.loads((site / "static/command-index.json").read_text(encoding="utf-8"))
    xref_index = json.loads((site / "static/xref-index.json").read_text(encoding="utf-8"))
    assert len(command_index) >= 80 and len(xref_index) >= 20, (len(command_index), len(xref_index))
    assert (site / "open-notes.json").is_file() and (site / "reader-notes.json").is_file()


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
    for asset in (
        "study.js", "study-math.js", "composer.js", "composer.css",
        "workbook-views.mjs", "workbook-drafts.mjs", "workbook-views.css", "workbook.html",
        "term-popover.js", "ui-next.js", "glossary-index.json", "command-index.json", "xref-index.json",
        "reader.js", "reader.css", "korean-search.js", "textbook-ui.css",
        "lean-playground.css", "lean-playground.js",
        "fonts/PretendardVariable.woff2", "fonts/JuliaMono-Regular.woff2", "fonts/JuliaMono-Bold.woff2",
    ):
        assert (ROOT / "static" / asset).is_file(), asset
    assert not (ROOT / "static" / "workbook.js").exists(), "legacy workbook.js must be retired"
    assert (ROOT / "lean/index.html").is_file()
    check_lean_sources_and_playground(ROOT, names)
    check_supplements_and_indexes(ROOT)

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
    for n, (_, _, moved) in FIRST_EDITION_MOVED.items():
        if n in names:
            continue
        for prefix in ("", "ko/"):
            relative = f"{prefix}chapter-{n:02}/index.html"
            notice = (ROOT / relative).read_text(encoding="utf-8")
            assert f'id="moved" href="../chapter-{moved:02}/index.html"' in notice, relative
            assert (ROOT / prefix / f"chapter-{moved:02}/index.html").is_file(), relative
            lang = "ko" if prefix else "en"
            assert f'<html lang="{lang}"' in notice, relative
            assert '<meta name="robots" content="noindex">' in notice, relative
            assert "<main" not in notice and f"blob/{FIRST_EDITION}/" in notice, relative
    search_files = (ROOT / "-verso-search").glob("searchIndex*.js")
    for path in [*search_files, ROOT / "ko/search-passages.json"]:
        assert not re.search(r'chapter-(?:1[2-9]|2[01])/', path.read_text(encoding="utf-8")), path
    print(f"{len(names)} chapters checked, with next-gen reader tools, SVG v2 diagrams, workbook descriptors, and first-edition address handling.")

    translated = 0
    states = {number: state(number) for number in names}
    available = publishable(states)
    for number in names:
        slug = f"chapter-{number:02}"
        english = (ROOT / slug / "index.html").read_text()
        status = states[number]
        if status == "current" and number not in available:
            status = "stale"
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
        assert '<html lang="ko"' in korean and '<base href="../../">' in korean, number
        en = parsed(english)
        ko = check_chapter(number, korean, True, served_revision)
        check_registry(path, korean, served_revision, number)
        assert en.passages == ko.passages, (slug, "bilingual passage IDs")
        assert en.panels[0]["data-revision"] == ko.panels[0]["data-revision"], number
        if number in present():
            assert en.labs[0]["data-starter"] == ko.labs[0]["data-starter"], number
    print(f"Korean edition: {translated} current chapters with passage parity; 4 part overviews and supplements checked.")

    for relative, alternate in [("index.html", "ko/index.html"), ("ko/index.html", "index.html")]:
        home = (ROOT / relative).read_text()
        title, _, _ = book_titles(korean=relative.startswith("ko/"))
        assert f"<title>{title}</title>" in home, relative
        assert 'class="book-subtitle"' in home, relative
        for element in ("<header>", 'id="toggle-toc"', 'class="split-toc book"', 'class="titlepage"',
                        'class="prev-next-buttons"', 'href="book.css"', 'class="edition-switch"',
                        'class="course-toc"', 'src="static/ui-next.js"'):
            assert element in home, (relative, element)
        assert f'href="{alternate}"' in home.split('class="edition-switch"', 1)[1].split("</nav>", 1)[0]
    ko_home = (ROOT / "ko/index.html").read_text()
    assert '<base href="../">' in ko_home and '<html lang="ko"' in ko_home
    for n in names:
        assert ko_home.count(f'id="ch{n:02}"') == 1, n
    assert 'id="preface-1"' in ko_home
    print("Both homepages share the reader layout, edition switch, Guarantee Ladder, and chapter targets.")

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
    """Verify the grouped index, sheet downloads, module pages, and Playground wiring."""
    base_url, project = playground_config()
    known = lean_module_paths()
    index_html = (site / "lean/index.html").read_text(encoding="utf-8")
    for part in range(1, 5):
        assert f'id="group-part-{part}"' in index_html, part
    assert 'id="group-downloads"' in index_html
    downloads_section = index_html.split('id="group-downloads"', 1)[1].split("</section>", 1)[0]
    expected_sheets = [published_name(n, kind, False) for n in sheet_chapters() for kind in KINDS]
    assert len(expected_sheets) == 33, len(expected_sheets)
    for rel in expected_sheets:
        assert f'href="{rel}"' in downloads_section, rel
        assert (site / "lean" / rel).is_file(), rel
    for n in sheet_chapters():
        for kind in KINDS:
            assert (site / "lean" / published_name(n, kind, True)).is_file(), (n, kind)
    stems = sorted(PUBLISHED_MODULES)
    pages = {p.stem for p in (site / "lean").glob("*.html")} - {"index"}
    assert pages == PUBLISHED_MODULES, pages ^ PUBLISHED_MODULES
    assert len(stems) == 17, stems
    for stem in stems:
        mod_page = site / "lean" / f"{stem}.html"
        assert mod_page.is_file(), mod_page
        mod_html = mod_page.read_text(encoding="utf-8")
        assert 'class="lean-toolbar"' in mod_html, stem
        assert 'src="../static/lean-playground.js"' in mod_html, stem
        assert 'data-book-id="lean4-dependent-types"' in mod_html, stem
        assert f'data-lean-module="{stem}"' in index_html, stem
        mod_pg_links = re.findall(r'<a[^>]*class="[^"]*\blean-playground-btn\b[^"]*"[^>]*href="([^"]+)"', mod_html)
        if base_url:
            assert len(mod_pg_links) == 1, (stem, mod_pg_links)
            assert_playground_module_url(mod_pg_links[0].replace("&amp;", "&"), base_url, project, known[stem])
        else:
            assert not mod_pg_links and 'lean-playground-btn' not in mod_html, stem

    if base_url:
        idx_pg_links = re.findall(r'<a[^>]*class="[^"]*\blean-playground-btn\b[^"]*"[^>]*href="([^"]+)"', index_html)
        assert len(idx_pg_links) == 1, idx_pg_links
        idx_params = parse_playground_fragment(idx_pg_links[0].replace("&amp;", "&"), base_url)
        assert idx_params == {"project": EXPECTED_PROJECT}, idx_params
        row_matches = re.findall(
            r'<li class="lean-module-row" data-lean-module="([A-Za-z0-9_.-]+)">.*?<a class="lean-row-playground" href="([^"]+)"',
            index_html,
            re.S,
        )
        assert len(row_matches) == len(stems), len(row_matches)
        for mod_name, href in row_matches:
            assert_playground_module_url(href.replace("&amp;", "&"), base_url, project, known[mod_name])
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
    sections = notice_sections(notices)
    for title, (spdx, text) in sections.items():
        if spdx in SECTION_LICENCE:
            reference = (REFERENCE / SECTION_LICENCE[spdx]).read_text()
            assert normalized(reference) in normalized(text), f"{title}: {spdx} licence text incomplete"
    assert {spdx for spdx, _ in sections.values()} >= {"MIT", "OFL-1.1", "W3C-20150513", "Apache-2.0"}
    for holder in ("Copyright (C) 2013 by Oliver Nightingale", "Copyright (C) 2015 by Wei Song",
                   "Copyright (C) 2017 Oliver Nightingale, Copyright (C) 2017 Wei Song"):
        assert holder in notices, holder
    present_fonts = {p.name for p in fonts.iterdir() if p.is_file() and p.name != "OFL.txt"}
    assert present_fonts == KATEX_FONTS, f"KaTeX font files changed: +{sorted(present_fonts - KATEX_FONTS)} -{sorted(KATEX_FONTS - present_fonts)}"
    header = ofl[:ofl.index("SIL OPEN FONT LICENSE")]
    for name in sorted(n for n in present_fonts if n.endswith(".ttf")):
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
