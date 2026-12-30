"""Apply the book's part structure to the navigation of the rendered Verso editions."""
import html
import os
import re
import subprocess
from functools import lru_cache
from pathlib import Path

from passages import address_passages
from translation import CHAPTERS

ROOT = Path(__file__).resolve().parent
ALL_UNITS = tuple(CHAPTERS)

# (first, last, Korean label, English label)
PARTS = (
    (1, 3, '1부 · 실행과 타입', 'Part 1 · Execution and Types'),
    (4, 7, '2부 · 값에 의존하는 타입', 'Part 2 · Types That Depend on Values'),
    (8, 9, '3부 · 타입 검사기', 'Part 3 · A Type Checker'),
    (10, 11, '4부 · 귀납과 안전성', 'Part 4 · Induction and Safety'),
)
PART_INTROS = (
    (1, 'part-1', 'Part1Intro', 'Part 1 · A Simple Language and Its Safety', '1부 · 단순 언어와 타입 안전성'),
    (2, 'part-2', 'Part2Intro', 'Part 2 · Dependent Types', '2부 · 의존 타입'),
    (3, 'part-3', 'Part3Intro', 'Part 3 · A Verified Bidirectional Type Checker', '3부 · 검증된 양방향 타입 검사기'),
    (4, 'part-4', 'Part4Intro', 'Part 4 · Induction, Confluence, and Execution Safety', '4부 · 귀납법, 합류성, 실행 안전성'),
)
PART_INTRO_BY_PART = {
    part: (slug, module, en_title, ko_title)
    for part, slug, module, en_title, ko_title in PART_INTROS
}
PART_INTRO_BY_SLUG = {
    slug: (part, module, en_title, ko_title)
    for part, slug, module, en_title, ko_title in PART_INTROS
}
REFERENCE_CARDS = (
    ('glossary', 'Glossary', 'Glossary', '영한 용어집'),
    ('sources', 'Sources', 'Sources and Licences', '출처와 라이선스'),
)
REFERENCE_CARD_BY_SLUG = {
    slug: (module, en_title, ko_title)
    for slug, module, en_title, ko_title in REFERENCE_CARDS
}
# First-edition chapters 12-21 have no page in this edition. Their addresses lead to a notice that
# names the chapter that took over the material (docs/curriculum-redesign.ko.md, migration table)
# and links the first edition's source. Chapters 1-9 are reused by the second edition.
FIRST_EDITION = '3ffd30621a07d4f7cbfdf3cc2119e9a7057fb0db'
FIRST_EDITION_MOVED = {
    12: ('Type Inference for Annotated Terms', '주석 있는 항의 타입 추론', 9),
    13: ('Normalization by a Logical Relation', '논리 관계에 의한 정규화', 3),
    14: ('System F: Abstraction over Types', 'System F: 타입에 대한 추상화', 5),
    15: ('Three Axes of Dependency: The Lambda Cube', '의존의 세 축: 람다 큐브', 4),
    16: ('Contexts and Dependent Products', '문맥과 의존 곱', 4),
    17: ('Conversion: Computation Inside Types', '변환: 타입 안의 계산', 4),
    18: ('Universes Without Self-Membership', '자기 자신을 담지 않는 우주', 4),
    19: ('A Bidirectional Type Checker', '양방향 타입 검사기', 8),
    20: ('Soundness of the Checker', '검사기의 건전성', 9),
    21: ('Supplement: Values and Their Types', '보충: 값과 타입', 1),
}
REFERENCES = (
    ('glossary', 'Glossary'),
    ('sources', 'Sources and licences'),
    ('contributions', 'Reader contributions'),
)
KOREAN_REFERENCES = {
    'glossary': '영한 용어집',
    'sources': '출처와 라이선스',
    'contributions': '독자 기여',
}
assert [n for first, last, *_ in PARTS for n in range(first, last + 1)] == list(CHAPTERS)

DOC = re.compile(r'^#doc \(Manual\) "([^"]+)" =>\n%%%\n(.*?)\n%%%', re.M | re.S)
REFERENCE_BLOCK = re.compile(r'<(?P<tag>p|pre)\b(?P<attrs>[^>]*)>(?P<body>.*?)</(?P=tag)>', re.S)


def is_appendix(_unit):
    return False


def is_part_intro(unit):
    return isinstance(unit, str) and unit in PART_INTRO_BY_SLUG


def unit_module(unit):
    return f'Ch{int(unit):02}'


def unit_tag(unit):
    return f'ch{int(unit):02}'


def unit_slug(unit):
    return f'chapter-{int(unit):02}'


def unit_label_en(unit):
    return f'Chapter {int(unit)}'


def unit_label_ko(unit):
    return f'{int(unit)}장'


@lru_cache(maxsize=None)
def book_titles(korean=False):
    """(title, short title, root tag) of an edition, read from its root manuscript."""
    source = (ROOT / ('DTBook/Korean.lean' if korean else 'DTBook.lean')).read_text()
    title, meta = DOC.search(source).groups()
    short = re.search(r'^shortTitle := "([^"]+)"$', meta, re.M)
    tag = re.search(r'^tag := "([^"]+)"$', meta, re.M)[1]
    return title, short[1] if short else title, tag


def render(main, output, modules=None):
    """Run a Verso entry point in the interpreter, with Markdown support loaded from its library."""
    native = subprocess.check_output(['lake', 'query', 'MD4Lean:shared'], cwd=ROOT, text=True).strip().splitlines()[-1]
    command = ['lake', 'env']
    if modules:
        search = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT, text=True).strip()
        command += ['env', f'LEAN_PATH={modules}{os.pathsep}{search}']
    subprocess.run(command + ['lean', f'--load-dynlib={native}', '--run', str(main), '--output', str(output)],
                   cwd=ROOT, check=True)


def units(available=None):
    if isinstance(available, bool):
        available = None
    for first, last, korean, english in PARTS:
        chapters = [n for n in range(first, last + 1) if available is None or n in available]
        if chapters:
            yield first, last, korean, english, chapters


def reading_order(groups, include_intros=True):
    order = []
    for first, *_rest, chapters in groups:
        part_no = next((idx for idx, (p_first, *_) in enumerate(PARTS, 1) if p_first == first), None)
        intro = PART_INTRO_BY_PART.get(part_no) if include_intros and part_no else None
        if intro:
            order.append(intro[0])
        order.extend(chapters)
    return order


@lru_cache(maxsize=None)
def chapter_slug(n, ko=False):
    if ko:
        return unit_slug(n)
    source = (ROOT / 'DTBook' / f'Ch{int(n):02}.lean').read_text()
    return re.search(r'^file := "([^"]+)"$', source, re.M)[1]


def titles():
    """Titles of the English chapters present in this checkout, in chapter order."""
    found = {}
    for n in CHAPTERS:
        path = ROOT / 'DTBook' / f'Ch{n:02}.lean'
        if path.exists():
            found[n] = re.search(r'^#doc \(Manual\) "([^"]+)"', path.read_text(), re.M)[1]
    return found


def chapter_label(n, ko=False):
    """How navigation names a chapter."""
    return f'{n}장' if ko else f'Chapter {n}'


def chapter_number(n, ko=False):
    """The short number shown on the previous and next buttons."""
    return f'{n}.'


def chapter_link(n, ko=False):
    if is_part_intro(n):
        return f'{n}/index.html'
    return f'{chapter_slug(n, ko)}/index.html'


def reader_buttons(page, current, order, names, translated=(), ko=False):
    position = order.index(current) if current is not None and current in order else -1
    top_buttons = []
    pager_buttons = []
    if position == 0 and (is_part_intro(current) or current == 1):
        home_href = 'ko/index.html' if ko else 'index.html'
        home_label = book_titles(ko)[1]
        top_buttons.append(
            f'<a class="local-button active" rel="prev" href="{home_href}">'
            f'<span class="arrow">←</span><span class="where">{html.escape(home_label)}</span></a>'
        )
        direction = '이전' if ko else 'Previous'
        pager_buttons.append(
            f'<a class="local-button active" rel="prev" href="{home_href}">'
            f'<span class="pager-direction">← {direction}</span>'
            f'<span class="where">{html.escape(home_label)}</span></a>'
        )
    for rel, offset in [('prev', -1), ('next', 1)]:
        j = position + offset
        if 0 <= j < len(order):
            n = order[j]
            label = html.escape(names[n]) if is_part_intro(n) else f'{chapter_number(n, ko)} {html.escape(names[n])}'
            where = f'<span class="where">{label}</span>'
            arrow = '<span class="arrow">←</span>' if offset < 0 else '<span class="arrow">→</span>'
            body = arrow + where if offset < 0 else where + arrow
            target = ('ko/' if n in translated else '') + chapter_link(n)
            top_buttons.append(f'<a class="local-button active" rel="{rel}" href="{target}">{body}</a>')
            dir_text = ('← 이전' if offset < 0 else '다음 →') if ko else ('← Previous' if offset < 0 else 'Next →')
            pager_buttons.append(
                f'<a class="local-button active" rel="{rel}" href="{target}">'
                f'<span class="pager-direction">{dir_text}</span>'
                f'<span class="where">{label}</span></a>'
            )

    nav_matches = list(re.finditer(r'<nav class="prev-next-buttons(?:\s+chapter-pager)?">.*?</nav>', page, flags=re.S))
    if not nav_matches:
        return page
    if len(nav_matches) == 1:
        start, end = nav_matches[0].span()
        return page[:start] + '<nav class="prev-next-buttons">' + ''.join(top_buttons) + '</nav>' + page[end:]
    first_nav, last_nav = nav_matches[0], nav_matches[-1]
    return (
        page[:first_nav.start()]
        + '<nav class="prev-next-buttons">' + ''.join(top_buttons) + '</nav>'
        + page[first_nav.end():last_nav.start()]
        + '<nav class="prev-next-buttons chapter-pager">' + ''.join(pager_buttons) + '</nav>'
        + page[last_nav.end():]
    )


def course_nav(groups, names, current, sidebar, reference=None, korean_rows=None, korean_refs=None):
    blocks = []
    has_intros = any(slug in names for _, slug, *_ in PART_INTROS)
    for first, _, korean, label, chapters in groups:
        part_no = next((idx for idx, (p_first, *_) in enumerate(PARTS, 1) if p_first == first), None)
        if korean_rows is not None:
            label = korean
        rows = []
        intro = PART_INTRO_BY_PART.get(part_no) if has_intros and part_no else None
        if intro:
            intro_slug, _, intro_en, intro_ko = intro
            active = ' aria-current="page"' if current == intro_slug else ''
            if korean_rows is not None:
                intro_href = (
                    f'ko/{intro_slug}/index.html'
                    if (korean_refs is None or intro_slug in korean_refs)
                    else f'{intro_slug}/index.html'
                )
                rows.append(
                    f'<li class="toc-intro"><a{active} href="{intro_href}">'
                    f'<span class="meeting-no">길잡이</span>'
                    f'<span class="toc-entry-title" lang="ko">{html.escape(names.get(intro_slug, intro_ko))}</span></a></li>'
                )
            else:
                rows.append(
                    f'<li class="toc-intro"><a{active} href="{intro_slug}/index.html">'
                    f'<span class="meeting-no">Overview</span>'
                    f'<span class="toc-entry-title">{html.escape(names.get(intro_slug, intro_en))}</span></a></li>'
                )
        for n in chapters:
            active = ' aria-current="page"' if current == n else ''
            if korean_rows is not None:
                target = '' if sidebar else f' id="ch{n:02}"'
                row_data = korean_rows[n]
                if isinstance(row_data, tuple):
                    href, language, title, status_chip = row_data
                    badge = ''
                    if status_chip:
                        if sidebar:
                            badge = '<small class="toc-lang-badge" lang="en" aria-label="영어 원문">EN</small>'
                        else:
                            badge = f'<span class="toc-status">{html.escape(status_chip)}</span>'
                    rows.append(
                        f'<li{target}><a{active} href="{href}">'
                        f'<span class="chapter-no">{chapter_label(n, True)}</span>'
                        f'<span class="toc-entry-title" lang="{language}">{html.escape(title)}</span>'
                        f'{badge}</a></li>'
                    )
                else:
                    row = row_data
                    if sidebar and '</a> · ' in row:
                        row = row.split('</a>', 1)[0] + ' <small lang="en" aria-label="영어 원문">EN</small></a>'
                    if n == current:
                        row = row.replace('<a ', '<a aria-current="page" ', 1)
                    rows.append(f'<li{target}>{row}</li>')
                continue
            rows.append(
                f'<li><a{active} href="{chapter_link(n)}">'
                f'<span class="chapter-no">{chapter_label(n)}</span>'
                f'<span class="toc-entry-title">{html.escape(names[n])}</span></a></li>'
            )
        listing = '<ul>' + ''.join(rows) + '</ul>'
        if sidebar:
            opened = ' open' if (current in chapters or (intro and current == intro[0])) else ''
            blocks.append(f'<details{opened}><summary>{label}</summary>{listing}</details>')
        else:
            blocks.append(f'<section><h3>{label}</h3>{listing}</section>')
    ref_title = '참조 자료' if korean_rows is not None else 'Reference materials'
    links = []
    for slug, label in REFERENCES:
        href = f'{slug}/index.html'
        if korean_rows is not None:
            label = KOREAN_REFERENCES[slug]
            if korean_refs is None or slug in korean_refs:
                href = f'ko/{slug}/index.html'
        active = ' aria-current="page"' if slug == reference else ''
        links.append(
            f'<li><a{active} href="{href}">'
            f'<span class="toc-entry-title">{label}</span></a></li>'
        )
    listing = '<ul>' + ''.join(links) + '</ul>'
    if sidebar:
        opened = ' open' if reference else ''
        blocks.append(f'<details{opened}><summary>{ref_title}</summary>{listing}</details>')
    else:
        blocks.append(f'<section><h3>{ref_title}</h3>{listing}</section>')
    return '<div class="course-toc">' + ''.join(blocks) + '</div>'


def address_reference_blocks(page, slug):
    if '<main>' not in page or '<section>' not in page:
        return page
    start = page.index('<section>', page.index('<main>'))
    end = page.rindex('</section>', start, page.index('</main>', start)) + len('</section>')
    count = 0

    def tag_block(match):
        nonlocal count
        count += 1
        attrs = match['attrs']
        if 'id=' not in attrs:
            attrs = f'{attrs} id="{slug}-p-{count}"'
        if slug.startswith('part-') and 'data-passage' not in attrs:
            attrs = f'{attrs} data-passage'
        return f'<{match["tag"]}{attrs}>{match["body"]}</{match["tag"]}>'

    body = REFERENCE_BLOCK.sub(tag_block, page[start:end])
    return page[:start] + body + page[end:]


def update_pages(site):
    names = titles()
    has_intros = all((site / slug / 'index.html').is_file() for _, slug, *_ in PART_INTROS)
    if has_intros:
        for _, slug, _, en_title, _ in PART_INTROS:
            names[slug] = en_title
    groups = list(units(names))
    order = reading_order(groups, include_intros=has_intros)
    chapter_units = [n for *_, chapters in groups for n in chapters]
    by_slug = {chapter_slug(n): n for n in chapter_units}
    for p in [site / 'index.html', *site.glob('*/index.html')]:
        s = p.read_text()
        if 'split-toc book' not in s:
            continue
        ch = by_slug.get(p.parent.name)
        part_intro = p.parent.name if (has_intros and is_part_intro(p.parent.name)) else None
        current = ch if ch is not None else part_intro
        tag = f'ch{ch:02}' if ch is not None else p.parent.name
        if current is not None or any(tag == slug for slug, _ in REFERENCES):
            s = re.sub(r'(<section>\s*)<h1>', rf'\1<h1 id="{tag}">', s, count=1)
        reference = tag if tag in dict(REFERENCES) else None
        pattern = r'(<div class="split-toc book">(?:(?!<table>).)*?)<table>.*?</table>'
        s, k = re.subn(
            pattern,
            lambda m: m[1] + course_nav(groups, names, current, True, reference),
            s,
            count=1,
            flags=re.S,
        )
        if k != 1:
            raise ValueError(f'Book navigation missing in {p}')
        if p == site / 'index.html':
            s, k = re.subn(
                r'<ol class="section-toc">.*?</ol>',
                lambda m: course_nav(groups, names, current, False),
                s,
                count=1,
                flags=re.S,
            )
            if k != 1:
                raise ValueError(f'Root navigation missing in {p}')
        if current is not None or p == site / 'index.html':
            s = reader_buttons(s, current, order, names)
        if current is not None:
            book = r'(<div class="split-toc book">.*?<div class="course-toc">.*?</div>\s*</div>)'
            outline = r'(\s*<div class="split-toc">.*?</table>\s*</div>)'
            s, count = re.subn(book + outline, r'\2\1', s, count=1, flags=re.S)
            if count != 1:
                raise ValueError(f'Chapter outline missing in {p}')
        if ch is not None:
            s = address_passages(s)
        elif part_intro is not None or reference in REFERENCE_CARD_BY_SLUG:
            s = address_reference_blocks(s, part_intro or reference)
        unit_attr = f' data-unit-slug="{part_intro or reference}"' if (part_intro or reference) else ''
        p.write_text(s.replace('<html>', f'<html lang="en"{unit_attr}>', 1))


def legacy_chapter_notice(n, ko=False):
    """Help readers follow a chapter link that predates the current contents."""
    en_title, ko_title, moved = FIRST_EDITION_MOVED[n]
    source = (f'https://github.com/Maokami/lean4-dependent-types/blob/{FIRST_EDITION}/verso/DTBook/'
              + ('Translations/' if ko else '') + f'Ch{n:02}.lean')
    target = f'../{chapter_link(moved)}'
    if ko:
        title = f'{n}장 링크 안내'
        body = (f'<p>이 링크는 「{html.escape(ko_title)}」를 가리킵니다. '
                f'관련 내용은 교재의 <a id="moved" href="{target}">{moved}장</a>에서 읽을 수 있습니다. '
                f'<a href="{source}">이 링크가 가리키던 원고</a>도 저장소에서 읽을 수 있습니다.</p>'
                '<p><a href="../index.html">한국어 목차</a></p>')
    else:
        title = f'Chapter {n} link guide'
        new = titles()[moved]
        body = (f'<p>This link points to “{html.escape(en_title)}”. For related material, read '
                f'<a id="moved" href="{target}">Chapter {moved}, “{html.escape(new)}”</a>. '
                f'You can also <a href="{source}">read the original text</a> in the repository.</p>'
                '<p><a href="../index.html">Table of contents</a></p>')
    lang = 'ko' if ko else 'en'
    return (f'<!doctype html><html lang="{lang}"><head><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width, initial-scale=1">'
            '<meta name="robots" content="noindex">'
            f'<title>{title}</title></head><body><h1>{title}</h1>{body}</body></html>\n')


def write_legacy_chapter_notices(site):
    for n in FIRST_EDITION_MOVED:
        for ko in (False, True):
            path = site / ('ko' if ko else '') / f'chapter-{n:02}' / 'index.html'
            if path.exists():
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(legacy_chapter_notice(n, ko), encoding='utf-8')
