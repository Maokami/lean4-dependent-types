"""Apply the book's part structure to the navigation of the rendered Verso editions."""
import html
import os
import re
import subprocess
from passages import address_passages
from functools import lru_cache
from pathlib import Path

from translation import CHAPTERS, NEW_EDITION

ROOT = Path(__file__).resolve().parent
# (first, last, Korean label, English label)
PARTS = (
    (1, 6, '1부 · Lean으로 쓰는 명세와 증명', 'Part 1 · Specifications and Proofs in Lean'),
    (7, 14, '2부 · 객체언어의 평가·바인딩·타입', 'Part 2 · Evaluation, Binding and Types of an Object Language'),
    (15, 20, '3부 · 의존 타입과 작은 코어 검사기', 'Part 3 · Dependent Types and a Small Core Checker'),
    (21, 21, '보충', 'Supplement'),
    (22, 24, '새 판 1부 · 실행과 타입', 'New edition, Part 1 · Execution and Types'),
    (25, 28, '새 판 2부 · 값에 의존하는 타입', 'New edition, Part 2 · Types That Depend on Values'),
    (29, 30, '새 판 3부 · 타입 검사기', 'New edition, Part 3 · A Type Checker'),
)
REFERENCES = (
    ("glossary", "Glossary"),
    ("sources", "Sources and licences"),
)
KOREAN_REFERENCES = {'glossary': '영한 용어집', 'sources': '원서와 이용 조건'}
assert [n for first, last, *_ in PARTS for n in range(first, last + 1)] == list(CHAPTERS)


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
    """How navigation names a chapter slot; a new-edition slot carries its number in that edition."""
    if n in NEW_EDITION:
        return f'새 판 {NEW_EDITION[n]}장' if ko else f'New edition · Chapter {NEW_EDITION[n]}'
    return f'{n}장' if ko else f'Chapter {n}'


def chapter_number(n, ko=False):
    """The short number shown on the previous and next buttons."""
    if n in NEW_EDITION:
        return f'새 판 {NEW_EDITION[n]}.' if ko else f'New {NEW_EDITION[n]}.'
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
