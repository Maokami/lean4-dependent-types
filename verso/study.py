"""Add the Lean workbook panel, reader feedback tools, and resolved Q&A markers to rendered chapters."""
import html
import json
import os
import re
import subprocess
import sys
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlencode, urlsplit, urlunsplit

from editions import FIRST_EDITION
from polish import polish_page
from review_index import chapter_open_notes, chapter_reviews
from sheets import panel as sheet_panel, sheet_chapters
from workbook import dependencies, exercise_names, live_project

ROOT = Path(__file__).resolve().parent
REPOSITORY = "Maokami/lean4-dependent-types"
REPO = f"https://github.com/{REPOSITORY}"
DEFAULT_SITE = 'https://maokami.github.io/lean4-dependent-types/'


def site_url(value=None):
    """BOOK_SITE_URL (or the default) with a lower-case scheme and host and a trailing slash."""
    raw = value if value is not None else (os.environ.get('BOOK_SITE_URL') or DEFAULT_SITE)
    parts = urlsplit(raw)
    path = parts.path if parts.path.endswith('/') else parts.path + '/'
    return urlunsplit((parts.scheme.lower(), parts.netloc.lower(), path, parts.query, parts.fragment))


SITE = site_url()
SECTIONS = (('Exercises', 'Solutions and Further Reading', 'Sources and Formalization'),
            ('연습문제', '해답과 더 읽을거리', '출처와 형식화'))

INTAKE_ENDPOINT = r'https://[a-z0-9-]+\.[a-z0-9-]+\.workers\.dev/submit'
INTAKE_SITEKEY = r'[A-Za-z0-9_-]{10,100}'


def reader_intake_config():
    """Return (endpoint, sitekey) for the privacy-safe pl-reader-intake Worker on public Pages.

    When both repository variables are configured for DEFAULT_SITE, chapter pages submit
    questions and corrections in-page via composer.js without requiring a GitHub account
    (maokami-pl-reader-intake[bot] opens public `textbook feedback` Issues). When unset or
    built for a non-canonical preview URL, buttons fall back to public GitHub Issue forms.
    """
    endpoint = os.environ.get('READER_INTAKE_ENDPOINT', '')
    sitekey = os.environ.get('READER_INTAKE_SITEKEY', '')
    if not endpoint or not sitekey:
        return None
    if not re.fullmatch(INTAKE_ENDPOINT, endpoint):
        raise ValueError('Invalid reader intake Worker URL')
    if not re.fullmatch(INTAKE_SITEKEY, sitekey):
        raise ValueError('Invalid reader intake Turnstile site key')
    site = site_url()
    if site != DEFAULT_SITE:
        print(f'Warning: reader intake disabled; the shared Worker does not accept {site}', file=sys.stderr)
        return None
    return endpoint, sitekey


def public_feeds():
    """Enable live anonymous GitHub feed lookups on the public repository (off for local/fork previews)."""
    return os.environ.get('BOOK_REPO_PUBLIC', '').lower() == 'true'


class ReaderLocations(HTMLParser):
    def __init__(self):
        super().__init__()
        self.anchors = []

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if attrs.get('id') and (tag in ('h1', 'h2', 'h3') or 'data-passage' in attrs):
            self.anchors.append(attrs['id'])


def practice(number, ko):
    def label(en, kr):
        return kr if ko else en

    names = exercise_names(number)
    earlier = dependencies(number)
    if earlier:
        chapters = ', '.join(map(str, earlier))
        scope = label(f'the Lean definitions of Chapter{"s" if len(earlier) > 1 else ""} {chapters} and of this chapter',
                      f'{chapters}장과 이 장의 Lean 정의')
    else:
        scope = label('the Lean definitions of this chapter', '이 장의 Lean 정의')
    if names:
        listed = ', '.join(f'<code>{html.escape(n)}</code>' for n in names)
        task = label(f'Replace each <code>sorry</code> in {listed} with a proof.',
                     f'{listed}의 <code>sorry</code>를 증명으로 바꿔 보세요.')
    else:
        task = label('Experiment with the definitions.', '정의를 바꿔 가며 실험해 보세요.')
    starter = f'lean/chapter-{number:02}.lean'
    return f"""<div class="lean-lab" data-chapter="{number:02}" data-starter="{starter}" data-project="{live_project()}">
<h3>{label('Lean workbook', 'Lean 실습')}</h3><p class="lab-instruction">{label('The starter file contains', '시작 파일에는')} {scope}{label('.', '가 들어 있습니다.')} {task}</p>
<div class="lab-actions"><button class="lab-start" type="button" hidden>{label('Open Lean editor', 'Lean 편집기 열기')}</button>
<a href="{starter}" download>{label('Download starter (.lean)', '시작 파일 내려받기 (.lean)')}</a></div>
<p role="status" class="lab-status"></p></div>"""


def reading_materials(page, number, ko):
    labels = SECTIONS[1] if ko else SECTIONS[0]
    kinds = dict(zip(labels, ('exercises', 'solutions', 'sources')))
    pattern = (r'<section>\s*(<h2 id="[^"]+">\s*(' + '|'.join(map(re.escape, labels))
               + r')<span class="permalink-widget.*?</h2>)(.*?)</section>')
    sections = list(re.finditer(pattern, page, re.S))
    if ([m[2] for m in sections] != list(labels)
            or any(page[a.end():b.start()].strip() for a, b in zip(sections, sections[1:]))):
        raise ValueError(f'Chapter {number} must end with the sections {", ".join(labels)}')
    rendered = []
    for match in sections:
        heading, label, body = match.groups()
        kind = kinds[label]
        if kind == 'exercises':
            body += practice(number, ko)
        opened = ' open' if kind == 'exercises' else ''
        rendered.append(f'<section><details class="chapter-appendix" data-kind="{kind}"{opened}>'
                        f'<summary>{heading}</summary>{body}</details></section>')
    return page[:sections[0].start()] + '\n'.join(rendered) + page[sections[-1].end():]


def chapter_tools(number, title, revision, reviews, ko, intake):
    def label(en, kr):
        return kr if ko else en

    slug = f'chapter-{number:02}'
    tag = f'Chapter {number:02}'

    def url(path, **fields):
        return html.escape(f'{REPO}/{path}?' + urlencode(fields), quote=True)

    body = f'Chapter: {number:02}\nTitle: {title}\nRevision: {revision}\n\n'
    ask = url('issues/new', title=f'[{tag}] ', template='question.md',
              body=body + 'Kind: question\n\nWhat would you like to ask?\n')
    issue = url('issues/new', title=f'[{tag}] ', template='correction.md',
                body=body + 'Kind: correction\n\nCurrent text or section:\n\nSuggested change and reason:\n')
    feedback = url('issues', q=f'is:issue label:"textbook feedback" "[{tag}]"')
    feedback_label = label('All chapter questions and feedback', '이 장의 질문과 의견 전체')
    proposals = url('pulls', q=f'is:pr label:"reader proposal" "{tag}"')
    source = f'/{revision}/verso/DTBook/{"Translations/" if ko else ""}Ch{number:02}.lean'
    intake_attrs = f' data-intake-endpoint="{intake[0]}" data-intake-sitekey="{intake[1]}"' if intake else ''
    feeds = 'on' if public_feeds() else 'off'

    def compose(mode, text, href):
        if intake:
            return f'<button type="button" data-compose="{mode}">{text}</button>'
        return f'<a data-compose="{mode}" href="{href}">{text}</a>'

    site = html.escape(SITE, quote=True)
    return f"""<aside class="study" lang="{label('en','ko')}" data-chapter="{number:02}" data-slug="{slug}" data-tag="{tag}" data-revision="{revision}" data-repo="{REPO}" data-repository="{REPOSITORY}" data-first-edition="{FIRST_EDITION}" data-site="{site}" data-feeds="{feeds}" data-english-title="{html.escape(title, quote=True)}" aria-labelledby="study-together"{intake_attrs}>
<h2 id="study-together" tabindex="-1">{label('Questions and feedback','질문과 의견')}</h2>
<div class="study-actions">{compose('question', label('Ask a question','질문하기'), ask)}
{compose('correction', label('Suggest a correction','정정 제안'), issue)}
<button type="button" class="passage-picker">{label('Choose a passage','문단 선택')}</button></div>
<div id="chapter-discussion"><!-- approved-reader-questions --></div>
<details class="saved" hidden><summary>{label('Saved passages','저장한 문단')}</summary><div></div></details>
<div class="study-meta"><details class="feedback-progress"><summary>{label('Feedback and chapter history','의견과 원고 이력')}</summary>
{reviews}<div class="correction-feed" aria-live="polite"></div>
<p><a href="{feedback}">{feedback_label}</a> · <a href="{proposals}">{label('Chapter review decisions','검토 결과')}</a></p>
<p><a class="source-revision" href="{REPO}/blob{source}">{label('Manuscript','원고')} {revision[:7]}</a> · <a href="{REPO}/commits{source}">{label('Chapter history','원고 변경 이력')}</a> · <a lang="ko" href="{REPO}/blob/main/docs/feedback-maintenance.ko.md">정정 검토 안내</a></p></details>
<a class="reader-guide" lang="ko" href="{REPO}/blob/main/docs/reader-guide.ko.md">교재 이용 안내</a></div>
</aside><link rel="stylesheet" href="static/composer.css"><link rel="stylesheet" href="static/workbook-views.css"><script defer src="static/study-math.js"></script><script defer src="static/composer.js?rev={revision}"></script><script type="module" src="static/workbook-views.mjs"></script><script defer src="static/study.js?rev={revision}"></script>"""


def finish_chapters(site, names, revision=None):
    revision = revision or subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    intake = reader_intake_config()
    for number, title in names.items():
        slug = f'chapter-{number:02}/index.html'
        for ko, path in ((False, site / slug), (True, site / 'ko' / slug)):
            if not path.exists():
                continue
            page = path.read_text()
            if '<main>' not in page:
                continue
            page, reviews = chapter_reviews(page, number, ko)
            if number in sheet_chapters():
                end = page.rindex('<nav class="prev-next-buttons')
                page = page[:end] + sheet_panel(number, ko) + page[end:]
            else:
                page = reading_materials(page, number, ko)
            i = page.index('</nav>', page.rindex('<nav class="prev-next-buttons')) + len('</nav>')
            locations = ReaderLocations()
            locations.feed(page[page.index('<main>'):page.index('</main>')])
            path.with_name('reader-location.json').write_text(
                json.dumps({'revision': revision, 'anchors': locations.anchors}) + '\n', encoding='utf-8')
            panel = chapter_tools(number, title, revision, reviews, ko, intake)
            page = chapter_open_notes(page[:i] + panel + page[i:], number, ko)
            path.write_text(polish_page(page, is_chapter=True), encoding='utf-8')
