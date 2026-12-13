"""Add the Lean workbook panel, reader feedback tools and chapter discussions to the rendered chapters."""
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
from review_index import chapter_reviews
from sheets import panel as sheet_panel, sheet_chapters
from workbook import exercise_names, dependencies, live_project

ROOT = Path(__file__).resolve().parent
REPO = "https://github.com/Maokami/lean4-dependent-types"
# The address readers share; set BOOK_SITE_URL when Pages serves the book elsewhere.
DEFAULT_SITE = 'https://maokami.github.io/lean4-dependent-types/'


def site_url(value=None):
    """BOOK_SITE_URL (or the default) with a lower-case scheme and host and a trailing slash.

    Host names are case-insensitive, and GitHub writes the owner of Maokami/... with a capital M,
    so https://Maokami.github.io/... is the default address. The path is kept as written.
    """
    raw = value if value is not None else (os.environ.get('BOOK_SITE_URL') or DEFAULT_SITE)
    parts = urlsplit(raw)
    path = parts.path if parts.path.endswith('/') else parts.path + '/'
    return urlunsplit((parts.scheme.lower(), parts.netloc.lower(), path, parts.query, parts.fragment))


SITE = site_url()
# giscus files a chapter thread in this category the first time a reader comments.
DISCUSSION_CATEGORY = 'General'
SECTIONS = (('Exercises', 'Solutions and Further Reading', 'Sources and Formalization'),
            ('연습문제', '해답과 더 읽을거리', '출처와 형식화'))


# scripts/setup_repository.py checks the copied values with the same two patterns.
INTAKE_ENDPOINT = r'https://[a-z0-9-]+\.[a-z0-9-]+\.workers\.dev/submit'
INTAKE_SITEKEY = r'[A-Za-z0-9_-]{10,100}'


def reader_intake_config():
    """The in-site form is enabled only when both repository variables are set."""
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
        # The shared PL Worker accepts only the maokami.github.io origin and this book's path.
        print(f'Warning: reader intake disabled; the shared Worker does not accept {site}', file=sys.stderr)
        return None
    return endpoint, sitekey


def public_feeds():
    # Anonymous browsers can list issues and discussions only for a public repository.
    return os.environ.get('BOOK_REPO_PUBLIC', '').lower() == 'true'


DISCUSSION_VARIABLES = (
    ('DISCUSSIONS_REPO_ID', 'R_'),               # repository node ID, for giscus
    ('DISCUSSIONS_CATEGORY_ID', 'DIC_'),         # "Q&A" category: reader questions
    ('DISCUSSIONS_CHAPTER_CATEGORY_ID', 'DIC_'),  # "General" category: giscus chapter threads
)


def discussions_config():
    """GitHub Discussions (Q&A questions and giscus chapter threads) need all three repository variables.

    Without them the questions go to `[Chapter NN]` issues, as in a private repository.
    """
    values = [os.environ.get(name, '') for name, _ in DISCUSSION_VARIABLES]
    if not all(values):
        if any(values):
            missing = ', '.join(name for (name, _), value in zip(DISCUSSION_VARIABLES, values) if not value)
            print(f'::warning::Discussions stay off until {missing} is set; questions use issues.', file=sys.stderr)
        return None
    for (name, prefix), value in zip(DISCUSSION_VARIABLES, values):
        if not re.fullmatch(re.escape(prefix) + r'[A-Za-z0-9_-]{4,60}', value):
            raise ValueError(f'{name} must be a GitHub node ID starting with {prefix}')
    return tuple(values)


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
    # Verso's three unnumbered chapter sections are siblings. Keep their tags and passage IDs.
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


def chapter_tools(number, title, revision, reviews, ko, intake, discussions=None):
    def label(en, kr):
        return kr if ko else en

    tag = f'Chapter {number:02}'

    def url(path, **fields):
        return html.escape(f'{REPO}/{path}?' + urlencode(fields), quote=True)

    body = f'Chapter: {number:02}\nTitle: {title}\nRevision: {revision}\n\n'
    issue = url('issues/new', title=f'[{tag}] ', template='correction.md',
                body=body + 'Current text or section:\n\nSuggested change and reason:\n')
    proposals = url('pulls', q=f'is:pr label:"reader proposal" "{tag}"')
    source = f'/{revision}/verso/DTBook/{"Translations/" if ko else ""}Ch{number:02}.lean'
    intake_attrs = f' data-intake-endpoint="{intake[0]}" data-intake-sitekey="{intake[1]}"' if intake else ''
    feeds = 'on' if public_feeds() else 'off'

    def compose(mode, text, href):
        if intake:
            return f'<button type="button" data-compose="{mode}">{text}</button>'
        return f'<a data-compose="{mode}" href="{href}">{text}</a>'

    if discussions:
        # Questions are Q&A discussions; the chapter thread is a giscus discussion titled "Chapter NN · Title".
        ask = url('discussions/new', category='q-a', title=f'[{tag}] ', body=body + 'Question:\n')
        questions = url('discussions', discussions_q=f'category:"Q&A" "{tag}"')
        unanswered = url('discussions', discussions_q=f'category:"Q&A" is:unanswered "{tag}"')
        thread = url('discussions', discussions_q=f'category:"{DISCUSSION_CATEGORY}" "{tag}"')
        feedback = url('issues', q=f'is:issue label:"textbook feedback" "[{tag}]"')
        feedback_label = label('All chapter feedback', '이 장의 의견 전체')
        discussion_attrs = (f' data-discussion-repo-id="{discussions[0]}" data-question-category-id="{discussions[1]}"'
                            f' data-discussion-category="{DISCUSSION_CATEGORY}" data-discussion-category-id="{discussions[2]}"')
        discussion_panel = f"""<details class="discussion-panel"><summary>{label('Reader questions and discussion','독자 질문과 토론')}</summary>
<div class="chapter-questions"><div class="questions-heading"><h3>{label('Questions from readers','독자 질문')}</h3><button type="button" class="refresh-questions" hidden>{label('Refresh','새로고침')}</button></div>
<div class="question-feed" aria-live="polite"></div><p><a href="{questions}">{label('All chapter questions','이 장의 질문 전체')}</a> · <a href="{unanswered}">{label('Unanswered questions','답변을 기다리는 질문')}</a></p></div>
<div class="comments" id="chapter-discussion" tabindex="-1"><h3>{label('Chapter discussion','장 토론')}</h3>
<p class="discussion-help"><a href="{thread}">{label('Reply on GitHub','GitHub에서 댓글 쓰기')}</a></p>
<div class="giscus"></div></div></details>
"""
    else:
        ask = url('issues/new', title=f'[{tag}] ', body=body + 'Question:\n')
        feedback = url('issues', q=f'is:issue "[{tag}]"')
        feedback_label = label('All chapter questions and feedback', '이 장의 질문과 의견 전체')
        discussion_attrs = discussion_panel = ''

    site = html.escape(SITE, quote=True)
    return f"""<aside class="study" lang="{label('en','ko')}" data-chapter="{number:02}" data-tag="{tag}" data-revision="{revision}" data-repo="{REPO}" data-first-edition="{FIRST_EDITION}" data-site="{site}" data-feeds="{feeds}" data-english-title="{html.escape(title, quote=True)}" aria-labelledby="study-together"{intake_attrs}{discussion_attrs}>
<h2 id="study-together" tabindex="-1">{label('Questions and feedback','질문과 의견')}</h2>
<div class="study-actions">{compose('question', label('Ask a question','질문하기'), ask)}
{compose('correction', label('Suggest a correction','정정 제안'), issue)}
<button type="button" class="passage-picker">{label('Choose a passage','문단 선택')}</button></div>
{discussion_panel}<details class="saved" hidden><summary>{label('Saved passages','저장한 문단')}</summary><div></div></details>
<details class="feedback-progress"><summary>{label('Feedback and chapter history','의견과 원고 이력')}</summary>
{reviews}<div class="correction-feed" aria-live="polite"></div>
<p><a href="{feedback}">{feedback_label}</a> · <a href="{proposals}">{label('Chapter review decisions','검토 결과')}</a></p>
<p><a class="source-revision" href="{REPO}/blob{source}">{label('Manuscript','원고')} {revision[:7]}</a> · <a href="{REPO}/commits{source}">{label('Chapter history','원고 변경 이력')}</a> · <a lang="ko" href="{REPO}/blob/main/docs/feedback-maintenance.ko.md">정정 검토 안내</a></p></details>
<a class="reader-guide" lang="ko" href="{REPO}/blob/main/docs/reader-guide.ko.md">교재 이용 안내</a>
</aside><link rel="stylesheet" href="static/composer.css"><script defer src="static/study-math.js"></script><script defer src="static/composer.js?rev={revision}"></script><script defer src="static/workbook.js?rev={revision}"></script><script defer src="static/study.js?rev={revision}"></script>"""


def finish_chapters(site, names, revision=None):
    # The build passes the commit it recorded in release.json, so both always agree.
    revision = revision or subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    intake = reader_intake_config()
    discussions = discussions_config()
    for number, title in names.items():
        slug = f'chapter-{number:02}/index.html'
        for ko, path in ((False, site / slug), (True, site / 'ko' / slug)):
            if not path.exists():
                continue
            page = path.read_text()
            if '<main>' not in page:  # A stale translation has a redirect notice.
                continue
            page, reviews = chapter_reviews(page, number, ko)
            if number in sheet_chapters():
                # Exercises live in separate sheets; offer them where the end sections would be.
                end = page.rindex('<nav class="prev-next-buttons">')
                page = page[:end] + sheet_panel(number, ko) + page[end:]
            else:
                page = reading_materials(page, number, ko)
            i = page.index('</nav>', page.rindex('<nav class="prev-next-buttons">')) + len('</nav>')
            locations = ReaderLocations()
            locations.feed(page[page.index('<main>'):page.index('</main>')])
            path.with_name('reader-location.json').write_text(
                json.dumps({'revision': revision, 'anchors': locations.anchors}) + '\n', encoding='utf-8')
            panel = chapter_tools(number, title, revision, reviews, ko, intake, discussions)
            path.write_text(polish_page(page[:i] + panel + page[i:], is_chapter=True), encoding='utf-8')
