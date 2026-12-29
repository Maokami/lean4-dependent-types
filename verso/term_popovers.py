"""Add glossary targets and mark terms after passage addressing and KO alignment."""
import json
import re
from html import escape, unescape
from html.entities import html5
from html.parser import HTMLParser

from editions import ALL_UNITS, unit_slug
from translation import KOREAN, ROW, terms


def forms(name):
    return re.sub(r" \([^)]*\)$", "", name).split(" / ")


def slugify(name):
    return re.sub("[^a-z0-9]+", "-", name.lower()).strip("-")


def glossary_index(translation=KOREAN / "Glossary.lean"):
    translated = {}
    if translation.is_file():
        translated = {en: meaning for en, _, meaning, _ in ROW.findall(translation.read_text())}
    entries = {}
    for name, row in terms().items():
        slug = slugify(name)
        if not slug or slug in entries:
            raise ValueError(f"Ambiguous glossary slug: {name}")
        first = row["first_use"]
        unit = first.split(" · ")[0]
        chapter = int(unit.split()[1]) if unit.startswith("Chapter ") else 1
        href = f"glossary/index.html#term-{slug}"
        aliases = forms(name) + row.get("source_aliases", [])
        ko_forms = forms(row["ko"])
        entries[slug] = {
            "en": name,
            "ko": row["ko"],
            "aliases_en": list(dict.fromkeys([name, *aliases])),
            "aliases_ko": list(dict.fromkeys([row["ko"], *ko_forms])),
            "meaning_en": row["meaning"],
            "meaning_ko": translated.get(name),
            "symbol": None,
            "first_chapter": chapter,
            "first_href": re.findall(r"\]\(([^)]+)\)", first)[0],
            "glossary_href": href,
            "glossary_href_ko": "ko/" + href if name in translated else None,
        }
    return {"schema_version": 1, "terms": entries}


def plain_text(fragment):
    return unescape(re.sub("<[^>]+>", "", fragment)).strip()


def anchor_rows(page, entries):
    remaining = {row["en"]: slug for slug, row in entries.items()}

    def anchor(match):
        name = plain_text(match[1])
        slug = remaining.pop(name)
        return f'<tr id="term-{slug}"><td>{match[1]}</td>'

    page = re.sub(r"<tr><td>(.*?)</td>", anchor, page, flags=re.DOTALL)
    if remaining:
        raise ValueError(f"Missing glossary rows: {remaining.keys()}")
    return page


def card_terms(page):
    """Read the symbol and intuition from a rendered four-column card."""
    cards = {}
    for card in re.findall(r'<aside class="key-terms"[^>]*>(.*?)</aside>', page, re.DOTALL):
        for row in re.findall(r"<tr>(.*?)</tr>", card, re.DOTALL):
            cells = re.findall(r"<td>(.*?)</td>", row, re.DOTALL)
            if len(cells) == 4 and (link := re.search(r'#term-([\w-]+)"', cells[0])):
                math = re.search(r'<code class="math inline">(.*?)</code>', cells[1], re.DOTALL)
                intuition = re.sub(r'<code class="math inline">(.*?)</code>', r'$\1$', cells[2], flags=re.DOTALL)
                cards[link[1]] = (plain_text(math[1]) if math else None, plain_text(intuition))
    return cards


KO_END = r"(?=(?:들)?(?:은|는|이|가|을|를|에|에서|의|로|으로|와|과|도|만|처럼|부터|까지|이다|다|이며|이고|인|라고|이라고|란|이란|라는|이라는)?(?!\w))"
SKIP_TAGS = {"h1", "h2", "h3", "h4", "h5", "h6", "a", "button", "code", "pre", "figure", "summary", "table", "script", "style", "svg", "textarea"}
SKIP_CLASSES = {"chapter-guide", "key-terms", "chapter-appendix", "sheet-panel", "study", "katex", "math", "term-ref", "reader-notes", "lean-meta"}
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "param", "source", "track", "wbr"}
P_CLOSERS = {
    "address", "article", "aside", "blockquote", "details", "dialog", "div", "dl", "dt", "dd",
    "fieldset", "figcaption", "figure", "footer", "form", "h1", "h2", "h3", "h4", "h5", "h6",
    "header", "hgroup", "hr", "li", "main", "menu", "nav", "ol", "p", "pre", "search", "section",
    "table", "ul",
}

REFERENCE = re.compile(r"&(?:#[xX][0-9a-fA-F]+;?|#[0-9]+;?|" + "|".join(sorted(html5, key=len, reverse=True)) + ")")


def source_offsets(raw):
    offsets: list[int | None] = [0]
    cursor = 0
    for ref in REFERENCE.finditer(raw):
        offsets.extend(range(cursor + 1, ref.start() + 1))
        width = len(unescape(ref[0]))
        if width:
            offsets.extend([None] * (width - 1))
            offsets.append(ref.end())
        else:
            offsets[-1] = ref.end()
        cursor = ref.end()
    offsets.extend(range(cursor + 1, len(raw) + 1))
    return offsets


class FirstTerms(HTMLParser):
    def __init__(self, entries, unit, ko, page):
        super().__init__()
        self.page = page
        self.lookup = {}
        self.new = set()
        for slug, row in sorted(entries.items(), key=lambda item: ALL_UNITS.index(item[1]["first_chapter"])):
            if row["first_chapter"] == unit:
                self.new.add(slug)
            elif ALL_UNITS.index(row["first_chapter"]) > ALL_UNITS.index(unit):
                break
            for alias in row["aliases_ko" if ko else "aliases_en"]:
                if alias:
                    self.lookup[alias.lower()] = slug
        phrases = sorted(self.lookup, key=len, reverse=True)
        end = KO_END if ko else r"(?ai:es|s)?(?!\w)"
        alternatives = "|".join(map(re.escape, phrases))
        self.pattern = re.compile(r"(?<!\w)((?ai:" + alternatives + "))" + end) if phrases else None
        self.cards = card_terms(page) if ko else {}
        self.seen = set()
        self.recalls = 0
        self.stack = []
        self.lines = [0] + [m.end() for m in re.finditer("\n", page)]
        self.edits = []

    def close_in_scope(self, targets, boundaries):
        for i in reversed(range(len(self.stack))):
            tag = self.stack[i][0]
            if tag in boundaries:
                break
            if tag in targets:
                del self.stack[i:]
                break

    def handle_starttag(self, tag, attrs):
        if tag in P_CLOSERS:
            self.close_in_scope({"p"}, {"button", "table", "td", "th", "svg", "foreignobject"})
        if tag == "li":
            self.close_in_scope({"li"}, {"ol", "ul", "menu"})
        if tag in {"dt", "dd"}:
            self.close_in_scope({"dt", "dd"}, {"dl"})
        if tag not in VOID:
            classes = (dict(attrs).get("class") or "").split()
            self.stack.append((tag, tag in SKIP_TAGS or not SKIP_CLASSES.isdisjoint(classes)))

    def handle_endtag(self, tag):
        self.close_in_scope({tag}, ())

    def handle_data(self, data):
        if not self.pattern or not data.strip():
            return
        tags = [tag for tag, _ in self.stack]
        if "main" not in tags or "section" not in tags or any(skip for _, skip in self.stack):
            return
        line, col = self.getpos()
        offset = self.lines[line - 1] + col
        offsets = None
        if not self.page.startswith(data, offset):
            end = self.page.find("<", offset)
            offsets = source_offsets(self.page[offset:end if end >= 0 else None])
        for match in self.pattern.finditer(data):
            start, end = match.span()
            if offsets is not None:
                start, end = offsets[start], offsets[end]
                if start is None or end is None:
                    continue
            start += offset
            end += offset
            slug = self.lookup[match[1].lower()]
            new = slug in self.new
            if slug in self.seen or (not new and self.recalls >= 12):
                continue
            self.seen.add(slug)
            if not new:
                self.recalls += 1
            tag, kind = ("dfn", "new") if new else ("span", "recall")
            _, gloss = self.cards.get(slug, (None, None))
            extra = f' data-gloss="{escape(gloss)}"' if gloss else ""
            markup = (f'<{tag} class="term-ref term-ref--{kind}" data-term-id="{slug}"{extra}>'
                      f'{self.page[start:end]}</{tag}>')
            self.edits.append((start, end, markup))


def annotate_page(page, entries, unit, ko):
    parser = FirstTerms(entries, unit, ko, page)
    parser.feed(page)
    parser.close()
    for start, end, markup in reversed(parser.edits):
        page = page[:start] + markup + page[end:]
    return page


def annotate_first_terms(stage):
    index = glossary_index()
    entries = index["terms"]
    for prefix in ("", "ko/"):
        glossary = stage / prefix / "glossary/index.html"
        if glossary.is_file():
            g_text = glossary.read_text()
            if "<tr><td>" in g_text:
                glossary.write_text(anchor_rows(g_text, entries))
        for unit in ALL_UNITS:
            path = stage / prefix / unit_slug(unit) / "index.html"
            if not path.is_file():
                continue
            page = path.read_text()
            if "<main>" not in page:
                continue
            if not prefix:
                for slug, (symbol, _) in card_terms(page).items():
                    if slug in entries and entries[slug]["first_chapter"] == unit:
                        entries[slug]["symbol"] = symbol
            page = annotate_page(page, entries, unit, bool(prefix))
            if 'data-term-id="' in page and "</head>" in page:
                script = '<script defer="defer" src="static/term-popover.js"></script>'
                path.write_text(page.replace("</head>", script + "</head>", 1))
    static_dir = stage / "static"
    static_dir.mkdir(parents=True, exist_ok=True)
    (static_dir / "glossary-index.json").write_text(json.dumps(index, ensure_ascii=False, indent=2) + "\n")
