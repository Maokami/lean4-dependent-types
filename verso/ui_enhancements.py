"""Build reader indexes and dark-theme enhancements after bilingual passage IDs and Lean anchors are final."""
import json
import re
from html import unescape
from pathlib import Path

from editions import ALL_UNITS, PART_INTROS, unit_slug
from polish import ALIAS_SPAN, STATEMENT_HEAD
from term_popovers import plain_text

BOOK_ID = "lean4-dependent-types"
PDF_BASE = "https://github.com/Maokami/lean4-dependent-types/releases/download/pdf-latest"
SCRIPT = '<script defer="defer" src="static/ui-next.js"></script>'
BLOCK = re.compile(r'<(h[123]|p)\b[^>]*?\bid="([^"]+)"([^>]*)>(.*?)</\1>', re.DOTALL)
MATH = re.compile(r'<code class="math (?:inline|display)">(.*?)</code>', re.DOTALL)
CONTINUATION = re.compile(
    r'\s*(?:<(?:ol|ul)\b[^>]*>\s*<li>\s*<p\b[^>]*>(.*?)</p>|'
    r'<p\b[^>]*>\s*' + ALIAS_SPAN + r'(<code class="math display">.*?</code>)\s*</p>)', re.DOTALL,
)

LEAN_DARK_HEAD = """<script>(()=>{const d=matchMedia('(prefers-color-scheme: dark)'),f=matchMedia('(forced-colors: active)');function s(){try{let m='system';for(const k of['textbook-reader:theme','dt-reader:theme']){const r=localStorage.getItem(k);if(r!==null){const p=JSON.parse(r);if(['light','dark','system'].includes(p)){m=p;break;}}}const e=!f.matches&&(m==='dark'||(m==='system'&&d.matches));document.documentElement.toggleAttribute('data-textbook-dark',e);document.documentElement.style.colorScheme=['light','dark'].includes(m)?m:'';}catch{}}s();d.addEventListener('change',s);f.addEventListener('change',s);addEventListener('storage',s);})();</script><style>@media screen and (forced-colors:none){html[data-textbook-dark],html[data-textbook-dark] body{background:#151a20!important;color:#e6edf3!important}html[data-textbook-dark] :is(.lean-toolbar,.lean-group,.lean-card,.lean-module-row,pre,code,.lean-index-intro,.license-notice){background:#202a32!important;border-color:#516471!important;color:#e6edf3!important}html[data-textbook-dark] a:any-link{color:#9be3cb!important}}</style>"""


def excerpt(fragment):
    text = plain_text(MATH.sub(r'$\1$', fragment)).replace("🔗", "")
    text = " ".join(text.split())
    if len(text) <= 380:
        return text
    stop = text.find(" ", 360)
    if text[:stop].count("$") % 2:
        stop = text.find("$", stop) + 1
    return text[:stop] + "…" if 0 < stop < len(text) else text


def index_unit(page, path, lang, commands, refs):
    main = page.partition("<main>")[2].partition('<aside class="study"')[0].partition("</main>")[0]
    sources = main.partition('data-kind="sources"')[0]
    section = ""
    for block in BLOCK.finditer(main):
        tag, anchor, attrs, body = block.groups()
        href = f"{path}#{anchor}"
        if tag != "p":
            section = anchor
            row = commands.setdefault(href, {"href": href, "kind": "section"})
            row[lang] = excerpt(body)
            continue
        if block.start() >= len(sources) or (lang == "ko" and href not in commands):
            continue
        label = STATEMENT_HEAD.match(body)
        if "data-passage" not in attrs or not label:
            continue
        head, _, statement = body.partition("</strong>")
        title = excerpt(head)
        continuation = CONTINUATION.match(main, block.end())
        if continuation:
            statement += " " + (continuation[1] or continuation[2])
        row = commands.setdefault(href, {"href": href, "kind": "result", "number": label["num"]})
        row[lang] = title
        key = ("ko/" if lang == "ko" else "") + href
        refs[key] = {'title': title, 'number': label["num"], 'section': section, 'summary': excerpt(statement)}


def tag_book_root(html: str) -> str:
    def add_attrs(match: re.Match[str]) -> str:
        attrs = match.group(1)
        if 'data-book-id=' not in attrs:
            attrs += f' data-book-id="{BOOK_ID}"'
        if 'data-pdf-base=' not in attrs:
            attrs += f' data-pdf-base="{PDF_BASE}"'
        return f"<html{attrs}>"

    return re.sub(r"<html\b([^>]*)>", add_attrs, html, count=1)


def enhance_reader(stage: Path):
    static = stage / "static"
    static.mkdir(parents=True, exist_ok=True)
    commands: dict[str, dict[str, str]] = {}
    refs: dict[str, dict[str, str]] = {}
    slugs = [*(unit_slug(u) for u in ALL_UNITS), *(slug for _, slug, *_ in PART_INTROS)]
    for lang, prefix in (("en", ""), ("ko", "ko/")):
        for slug in slugs:
            path = f"{slug}/index.html"
            page = stage / prefix / path
            if page.is_file():
                text = page.read_text(encoding="utf-8")
                if "<main>" in text:
                    index_unit(text, path, lang, commands, refs)

    glossary_file = static / "glossary-index.json"
    if glossary_file.is_file():
        terms = json.loads(glossary_file.read_text(encoding="utf-8"))["terms"]
        for term in terms.values():
            href = term["glossary_href"]
            commands[href] = {'kind': "term", 'href': href, 'en': term["en"], 'ko': term["ko"]}
    lean_dir = stage / "lean"
    if lean_dir.is_dir():
        for source in sorted(lean_dir.glob("*.html")):
            if source.name == "index.html":
                continue
            for name in re.findall(r'<span id="([^"]+)">', source.read_text(encoding="utf-8")):
                name = unescape(name)
                href = f"lean/{source.name}#{name}"
                commands[href] = {'kind': "lean", 'href': href, 'en': name, 'ko': name}

    for name, data in (("xref", refs), ("command", list(commands.values()))):
        (static / f"{name}-index.json").write_text(
            json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n",
            encoding="utf-8",
        )

    for page in stage.rglob("*.html"):
        rel = page.relative_to(stage)
        html = page.read_text(encoding="utf-8")
        updated = tag_book_root(html)
        if 'src="static/reader.js"' in updated and SCRIPT not in updated and "</head>" in updated:
            updated = updated.replace("</head>", SCRIPT + "</head>", 1)
        if rel.parts[0] == "lean" and "</head>" in updated and "data-textbook-dark" not in updated:
            updated = updated.replace("</head>", LEAN_DARK_HEAD + "</head>", 1)
        if updated != html:
            page.write_text(updated, encoding="utf-8")
