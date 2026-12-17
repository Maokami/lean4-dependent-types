"""Apply the book's part structure to the navigation of the rendered Verso editions."""
import html
import os
import re
import subprocess
from passages import address_passages
from functools import lru_cache
from pathlib import Path

from translation import CHAPTERS

ROOT = Path(__file__).resolve().parent
# (first, last, Korean label, English label)
PARTS = (
    (1, 3, '1부 · 실행과 타입', 'Part 1 · Execution and Types'),
    (4, 7, '2부 · 값에 의존하는 타입', 'Part 2 · Types That Depend on Values'),
    (8, 9, '3부 · 타입 검사기', 'Part 3 · A Type Checker'),
    (10, 10, '4부 · 귀납과 안전성', 'Part 4 · Induction and Safety'),
)
# First-edition chapters 11-21 have no page in this edition. Their addresses lead to a notice that
# names the chapter that took over the material (docs/curriculum-redesign.ko.md, migration table)
# and links the first edition's source. Chapters 1-9 are reused by the second edition.
FIRST_EDITION = '3ffd30621a07d4f7cbfdf3cc2119e9a7057fb0db'
FIRST_EDITION_MOVED = {
    11: ('Type Safety: Progress and Preservation', '타입 안전성: 진행과 보존', 3),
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
    ("glossary", "Glossary"),
    ("sources", "Sources and licences"),
)
KOREAN_REFERENCES = {'glossary': '영한 용어집', 'sources': '원서와 이용 조건'}
assert [n for first, last, *_ in PARTS for n in range(first, last + 1)] == list(CHAPTERS)


DOC = re.compile(r'^#doc \(Manual\) "([^"]+)" =>\n%%%\n(.*?)\n%%%', re.M | re.S)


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
    for first, last, korean, english in PARTS:
        chapters = [n for n in range(first, last + 1) if available is None or n in available]
        if chapters:
            yield first, last, korean, english, chapters


@lru_cache(maxsize=None)
def chapter_slug(n):
    source = (ROOT / 'DTBook' / f'Ch{n:02}.lean').read_text()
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


def chapter_link(n):
    return f'{chapter_slug(n)}/index.html'


def reader_buttons(page, current, order, names, translated=(), ko=False):
    position = order.index(current) if current is not None else -1
    buttons = []
    for rel, offset in [('prev', -1), ('next', 1)]:
        j = position + offset
        if 0 <= j < len(order):
            n = order[j]
            where = f'<span class="where">{chapter_number(n, ko)} {html.escape(names[n])}</span>'
            arrow = '<span class="arrow">←</span>' if offset < 0 else '<span class="arrow">→</span>'
            body = arrow + where if offset < 0 else where + arrow
            target = ('ko/' if n in translated else '') + chapter_link(n)
            buttons.append(f'<a class="local-button active" rel="{rel}" href="{target}">{body}</a>')
    return re.sub(r'<nav class="prev-next-buttons">.*?</nav>',
                  lambda _: '<nav class="prev-next-buttons">' + ''.join(buttons) + '</nav>',
                  page, flags=re.S)


def course_nav(groups, names, current, sidebar, reference=None, korean_rows=None):
    blocks = []
    for first, _, korean, label, chapters in groups:
        if korean_rows is not None:
            label = korean
        rows = []
        for n in chapters:
            if korean_rows is not None:
                target = '' if sidebar else f' id="ch{n:02}"'
                row = korean_rows[n]
                if sidebar and '</a> · ' in row:
                    row = row.split('</a>', 1)[0] + ' <small lang="en" aria-label="영어 원문">EN</small></a>'
                if n == current:
                    row = row.replace('<a ', '<a aria-current="page" ', 1)
                rows.append(f'<li{target}>{row}</li>')
                continue
            active = ' aria-current="page"' if current == n else ''
            rows.append(f'<li><a{active} href="{chapter_link(n)}"><span class="chapter-no">{chapter_label(n)}</span>'
                        f' · {html.escape(names[n])}</a></li>')
        listing = '<ul>' + ''.join(rows) + '</ul>'
        if sidebar:
            opened = ' open' if current in chapters else ''
            blocks.append(f'<details{opened}><summary>{label}</summary>{listing}</details>')
        else:
            blocks.append(f'<section><h3>{label}</h3>{listing}</section>')
    ref_title = '참조 자료' if korean_rows is not None else 'Reference materials'
    links = []
    for slug, label in REFERENCES:
        if korean_rows is not None:
            label = KOREAN_REFERENCES[slug]
        active = ' aria-current="page"' if slug == reference else ''
        links.append(f'<li><a{active} href="{slug}/index.html">{label}</a></li>')
    listing = '<ul>' + ''.join(links) + '</ul>'
    if sidebar:
        opened = ' open' if reference else ''
        blocks.append(f'<details{opened}><summary>{ref_title}</summary>{listing}</details>')
    else:
        blocks.append(f'<section><h3>{ref_title}</h3>{listing}</section>')
    return '<div class="course-toc">' + ''.join(blocks) + '</div>'


def update_pages(site):
    names = titles()
    groups = list(units(names))
    order = [n for *_, chapters in groups for n in chapters]
    by_slug = {chapter_slug(n): n for n in order}
    for p in [site/'index.html', *site.glob('*/index.html')]:
        s = p.read_text()
        if 'split-toc book' not in s:
            continue
        ch = by_slug.get(p.parent.name)
        tag = f'ch{ch:02}' if ch else p.parent.name
        if ch or any(tag == slug for slug, _ in REFERENCES):
            # Some Verso releases link to the part tag but leave its own page heading untagged.
            s = re.sub(r'(<section>\s*)<h1>', rf'\1<h1 id="{tag}">', s, count=1)
        reference = tag if tag in dict(REFERENCES) else None
        # Verso uses a heading div for some releases, so anchor on this book's first table.
        pattern = r'(<div class="split-toc book">(?:(?!<table>).)*?)<table>.*?</table>'
        s, k = re.subn(pattern, lambda m: m[1]+course_nav(groups,names,ch,True,reference),s,count=1,flags=re.S)
        if k != 1: raise ValueError(f'Book navigation missing in {p}')
        if p == site/'index.html':
            s, k = re.subn(r'<ol class="section-toc">.*?</ol>',lambda m: course_nav(groups,names,ch,False),s,count=1,flags=re.S)
            if k != 1: raise ValueError(f'Root navigation missing in {p}')
        if ch or p == site/'index.html':
            s = reader_buttons(s, ch, order, names)
        if ch:
            # Keep the heading links for the current chapter first in keyboard and visual order.
            book = r'(<div class="split-toc book">.*?<div class="course-toc">.*?</div>\s*</div>)'
            outline = r'(\s*<div class="split-toc">.*?</table>\s*</div>)'
            s, count = re.subn(book + outline, r'\2\1', s, count=1, flags=re.S)
            if count != 1:
                raise ValueError(f'Chapter outline missing in {p}')
            s = address_passages(s)
        p.write_text(s.replace('<html>', '<html lang="en">', 1))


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
