"""Render synchronized Verso manuscripts with the same passage addresses in both editions."""
from html import escape, unescape
import json
import re
import subprocess

from editions import book_titles, chapter_label, course_nav, reader_buttons, render, titles, units
from lean_playground import add_sheet_actions, playground_config
from sheets import published_name
from translation import ROOT, chapter_paths, publishable, state, terms, verify

BLOCK = re.compile(r'<(?P<tag>p|pre)\b(?P<attrs>[^>]*)>(?P<body>.*?)</(?P=tag)>', re.S)
HEADING = re.compile(r'<h[123](?: id="[^"]*")?>\s*(.*?)<span class="permalink-widget', re.S)
FIRST_EXERCISE = re.compile(
    r'<section class="first-exercise-instructions">'
    r'(?P<body>(?:\s*<p\b[^>]*>(?:(?!</?section\b|</?p\b).)*</p>)+\s*)</section>', re.S)


def manuscript(page):
    start = page.index('<section>', page.index('<main>'))
    end = page.rindex('</section>', start, page.index('</main>', start))
    return start, end + len('</section>')


def korean_shell(page, previous_base, new_base):
    english_short, korean_short = book_titles()[1], book_titles(True)[1]
    page = page.replace('<html lang="en">', '<html lang="ko">')
    page = re.sub(r'<base href="' + re.escape(previous_base) + r'"\s*/?>', f'<base href="{new_base}">', page)
    page = page.replace(escape(english_short) + '</h1>', escape(korean_short) + '</h1>').replace('>Table of Contents<', '>차례<')
    # The upstream full-text index contains the English manuscript only.
    page = re.sub(r'<script[^>]+src="-verso-search/(?:elasticlunr.min|fuzzysort.min|searchIndex|search-config|search-init)\.js"></script>', '', page)
    form = ('<form class="korean-search" action="ko/index.html#book-search" role="search">'
            '<input type="search" name="q" required aria-label="한국어판 검색" placeholder="교재 검색">'
            '<button type="submit">검색</button></form>')
    page = page.replace('</header>', form + '</header>', 1)
    return re.sub(r'href(?:="")?(?= class="(?:header-title|toc-title)")', 'href="ko/index.html"', page)


def localized_page(en, ko, number, available):
    start, end = manuscript(en)
    left, right = manuscript(ko)
    original, translated = en[start:end], ko[left:right]
    english_blocks = list(BLOCK.finditer(original))
    if len(english_blocks) != len(list(BLOCK.finditer(translated))):
        raise ValueError(f'Chapter {number}: paragraph alignment failed')
    blocks = iter(english_blocks)
    def align(match):
        reference = next(blocks)
        if reference['tag'] != match['tag']:
            raise ValueError(f'Chapter {number}: mismatched paragraph kind')
        aliases = ''.join(re.findall(r'<span id="[^"]+" data-current-passage="[^"]+"></span>', reference['body']))
        return f'<{match["tag"]}{reference["attrs"]}>{aliases}{match["body"]}</{match["tag"]}>'
    translated = BLOCK.sub(align, translated)
    slug = f'chapter-{number:02}'
    translated = re.sub(r'<h1(?: id="[^"]*")?>', f'<h1 id="ch{number:02}">', translated, count=1)
    shell = en[:start] + '⟪chapter⟫' + en[end:]
    eng_heads, ko_heads = HEADING.findall(original), HEADING.findall(translated)
    if len(eng_heads) != len(ko_heads):
        raise ValueError(f'Chapter {number}: heading alignment failed')
    for old, new in zip(eng_heads, ko_heads):
        # Verso's sidebar and page title omit the section number.
        a, b = [re.sub(r'^\d+(?:\.\d+)*\.\s+', '', s.strip()) for s in (old, new)]
        shell = shell.replace('>' + a + '<', '>' + b + '<')
    page = shell.replace('⟪chapter⟫', translated)
    page = korean_shell(page, './../', '../../')
    page = page.replace(f'/verso/DTBook/Ch{number:02}.lean', f'/verso/DTBook/Translations/Ch{number:02}.lean')
    page = re.sub(r'href="find/\?domain=Verso.Genre.Manual.section&amp;name=(ch\d+[-\w]*)"',
                  lambda m: f'href="{slug}/#{m[1]}"', page)
    return re.sub(r'href="chapter-(\d\d)/', lambda m: f'href="ko/chapter-{m[1]}/'
                  if int(m[1]) in available else m[0], page)


def edition_link(page, target, label, lang):
    current_lang, current_name = ('ko', '한국어') if lang == 'en' else ('en', 'English')
    current = f'<span lang="{current_lang}" aria-current="true">{current_name}</span>'
    alternate = f'<a class="edition-link" lang="{lang}" hreflang="{lang}" href="{target}">{label}</a>'
    choices = current + alternate if current_lang == 'en' else alternate + current
    name = '교재 언어' if current_lang == 'ko' else 'Reading language'
    switch = f'<nav class="edition-switch" aria-label="{name}">{choices}</nav>'
    start = page.index('<main')
    end = page.index('</h1>', start) + len('</h1>')
    return page[:end] + switch + page[end:]


def format_home_title(page, korean=False):
    """Separate the subtitle on the title page while keeping the full document title."""
    title, short, _ = book_titles(korean)
    subtitle = title.removeprefix(short + ': ')
    heading = f'{escape(short)}: <span class="book-subtitle">{escape(subtitle)}</span>'
    start = page.index('<div class="titlepage">')
    end = page.index('</h1>', start)
    return page[:start] + page[start:end].replace(escape(title), heading, 1) + page[end:]


def format_first_exercise(page, korean=False, first_translated=True):
    """Put the opening instructions and their actions together on the title page."""
    start = page.index('<div class="titlepage">')
    end = page.index('</main>', start)
    instructions = list(FIRST_EXERCISE.finditer(page, start, end))
    if len(instructions) != 1 or page.count('<section class="first-exercise-instructions">', start, end) != 1:
        language = 'Korean' if korean else 'English'
        raise ValueError(f'{language} home must contain exactly one first-exercise instruction section')
    group = instructions[0]
    language = 'ko/' if korean else ''
    chapter = language if first_translated else ''
    heading = '처음 10분' if korean else 'Your first ten minutes'
    read = '1장부터 읽기' if korean else 'Read Chapter 1'
    if korean and not first_translated:
        read = '1장 영어 원문 읽기'
    download = '첫 연습 시트 받기' if korean else 'Download the first exercise'
    sheet = published_name(1, 'Exercise', korean)
    start_box = (
        f'<section class="sheet-panel" id="first-exercise" aria-labelledby="first-exercise-title">'
        f'<h2 id="first-exercise-title">{heading}</h2>'
        f'<div class="first-exercise-actions"><a href="{chapter}chapter-01/index.html">{read}</a>'
        f'<a href="lean/{sheet}" download data-sheet="exercise">{download}</a></div>'
        f'{group["body"]}</section>'
    )
    page = page[:group.start()] + start_box + page[group.end():]
    base_url, project = playground_config()
    if base_url:
        from study import site_url
        page = add_sheet_actions(page, base_url, project, site_url())
    return page


def localized_home(english, names, rows, available):
    title, _, tag = book_titles()
    page = korean_shell(english, './', '../')
    page = page.replace(escape(title), escape(book_titles(True)[0])).replace('>Table of Contents<', '>차례<')
    page = page.replace(f'href="find/?domain=Verso.Genre.Manual.section&amp;name={tag}"', 'href="ko/index.html"')
    start = page.index('<p>', page.index('<div class="titlepage">'))
    end = page.index('</div>', start)
    preface = (ROOT / 'DTBook/Translations/home.html').read_text()
    paragraphs = iter(range(1, len(re.findall(r'<p>', preface)) + 1))
    preface = re.sub(r'<p>', lambda _: f'<p id="preface-{next(paragraphs)}">', preface)
    preface = re.sub(r'href="ko/(chapter-(\d\d)/)', lambda m: m[0] if int(m[2]) in available
                     else f'href="{m[1]}', preface)
    page = page[:start] + preface + page[end:]
    page = re.sub(r'<h2>\s*Contents</h2>', '<h2>차례</h2>', page, count=1)
    groups = list(units(names))
    page = re.sub(r'<div class="course-toc">.*?</div>',
                  lambda match: course_nav(groups, names, None, '<details' in match[0], korean_rows=rows),
                  page, flags=re.S)
    page = page.replace('<h2>차례</h2>', '<section id="book-search" hidden></section>'
                        '<script defer src="static/korean-search.js"></script><h2>차례</h2>'
                        '<p><a href="ko/terms.json">용어 데이터와 출처 (JSON)</a></p>')
    return reader_buttons(page, None, list(names)[:1], names, translated=available, ko=True)


def build_translations(available, work):
    """Render the current translations as one Korean book, keeping the English chapter numbers."""
    modules = [f'DTBook.Translations.Ch{n:02}' for n in sorted(available)]
    subprocess.run(['lake', 'build', *('+' + name for name in modules)], cwd=ROOT, check=True)
    # Include all chapter slots to retain the original numbering even if a translation is stale.
    slots = ['{include 1 DTBook.Translations.Ch%02d}' % n if n in available
             else f'# Chapter {n}' for n in range(1, max(available) + 1)]
    driver = work / 'KoreanEdition.lean'
    driver.write_text('\n'.join('import ' + name for name in modules) +
                      '\nopen Verso Verso.Genre Verso.Genre.Manual\n'
                      f'#doc (Manual) "{book_titles(True)[0]}" =>\n' + '\n\n'.join(slots) + '\n')
    subprocess.run(['lake', 'env', 'lean', '--root=' + str(work), '-o',
                    str(work / 'KoreanEdition.olean'), str(driver)], cwd=ROOT, check=True)
    main = work / 'RenderKorean.lean'
    main.write_text('import KoreanEdition\nopen Verso Verso.Genre Verso.Genre.Manual\n'
                    'def main := manualMain (%doc KoreanEdition) (config := { htmlDepth := 1, emitHtmlMulti := .immediately })\n')
    render(main, work / 'translated', modules=work)


def publish(site, work):
    english_names = titles()
    states = {n: state(n) for n in english_names}
    available = publishable(states)
    # A current chapter whose imported translation is stale waits like a stale chapter.
    blocked = {n for n in states if states[n] == 'current' and n not in available}
    states = {n: 'stale' if n in blocked else status for n, status in states.items()}
    for n in sorted(available):
        verify(n)
    if available:
        build_translations(available, work)
    chapters = {}
    search = []
    rows = {}
    names = {}
    for n, status in states.items():
        slug = f'chapter-{n:02}'
        path = site / slug / 'index.html'
        english = path.read_text()
        en_source, ko_source = chapter_paths(n)
        name = english_names[n]
        if n in available:
            raw = (work / 'translated/html-multi' / slug / 'index.html').read_text()
            korean = localized_page(english, raw, n, available)
            dest = site / 'ko' / slug / 'index.html'
            dest.parent.mkdir(parents=True, exist_ok=True)
            chapters[n] = (dest, edition_link(korean, f'{slug}/index.html', 'English', 'en'))
            path.write_text(edition_link(english, f'ko/{slug}/index.html', '한국어', 'ko'))
            name = re.search(r'#doc \(Manual\) "([^"]+)"', ko_source.read_text())[1]
            target, language, suffix = f'ko/{slug}/index.html', 'ko', ''
        else:
            if status == 'stale':
                dest = site / 'ko' / slug / 'index.html'
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_text('<!doctype html><html lang="ko"><meta charset="utf-8">'
                                '<meta name="viewport" content="width=device-width, initial-scale=1">'
                                '<title>번역 갱신 대기</title><h1>번역 갱신 대기</h1>'
                                '<p>원문, 용어 또는 이 장이 가져오는 앞 장이 바뀌어 이 장의 번역을 다시 대조하고 있습니다.</p>'
                                f'<a id="original" href="../../{slug}/index.html">같은 위치의 영어 원문</a> · '
                                '<a href="../index.html">한국어판 목차</a>'
                                '<script>document.querySelector("#original").hash=location.hash;</script></html>')
            label = ('앞 장 번역 갱신 대기' if n in blocked else
                     '원문 변경 · 번역 갱신 대기' if status == 'stale' else '번역 대기')
            target, language, suffix = f'{slug}/index.html', 'en', f' · {label}'
            path.write_text(edition_link(english, f'ko/index.html#ch{n:02}', f'한국어 · {label}', 'ko'))
        names[n] = name
        rows[n] = (f'<a href="{target}"><span class="chapter-no">{chapter_label(n, True)}</span> · '
                   f'<span lang="{language}">{escape(name)}</span></a>{suffix}')
    for n, (dest, page) in chapters.items():
        nav = course_nav(list(units(names)), names, n, True, korean_rows=rows)
        page = re.sub(r'<div class="course-toc">.*?</div>', lambda _: nav, page, count=1, flags=re.S)
        dest.write_text(reader_buttons(page, n, list(states), names, translated=available, ko=True))
        # Use the published passage addresses, including paragraphs in folded sections.
        for block in BLOCK.finditer(page):
            anchor = re.search(r'\bid="([^"]+)" data-passage', block['attrs'])
            if anchor:
                snippet = ' '.join(unescape(re.sub(r'<[^>]+>', '', block['body'])).split())
                search.append([f'{chapter_label(n, True)} · {names[n]}', f'ko/chapter-{n:02}/index.html#{anchor[1]}', snippet])
    out = site / 'ko'
    out.mkdir(exist_ok=True)
    (out / 'terms.json').write_text(json.dumps(list(terms().values()), indent=2, ensure_ascii=False) + '\n')
    home = site / 'index.html'
    english = home.read_text()
    index_page = localized_home(english, names, rows, available)
    for block in BLOCK.finditer(index_page):
        anchor = re.search(r'id="(preface-\d+)"', block['attrs'])
        if anchor:
            snippet = ' '.join(unescape(re.sub(r'<[^>]+>', '', block['body'])).split())
            search.append(['서문', f'ko/index.html#{anchor[1]}', snippet])
    (out / 'search-passages.json').write_text(json.dumps(search, ensure_ascii=False))
    korean_home = format_first_exercise(format_home_title(index_page, korean=True), korean=True,
                                       first_translated=1 in available)
    (out / 'index.html').write_text(edition_link(korean_home, 'index.html', 'English', 'en'))
    english_home = format_first_exercise(format_home_title(english))
    home.write_text(edition_link(english_home, 'ko/index.html', '한국어', 'ko'))
    return set(states) - available
