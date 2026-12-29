"""Exercise and homework sheets kept in separate Lean files.

A chapter with a directory DTBook/Sheets/ChNN/ has no exercise sections in its text. Instead it
has three Lean modules, each importing the chapter:

    DTBook/Sheets/ChNN/Exercise.lean   problems for practice; statements end in `sorry`
    DTBook/Sheets/ChNN/Homework.lean   problems that extend the language; statements end in `sorry`
    DTBook/Sheets/ChNN/Solutions.lean  every declaration of both sheets, same header, proved

The Korean edition keeps the same three files under DTBook/Translations/Sheets/ChNN/. Their Lean
code is identical to the English files except for comments and the chapter import.

The site serves standalone copies (lean/chapter-NN-exercise.lean, …, and lean/ko/… for the
Korean comments) and workbook descriptors (workbooks/chapter-NN-{exercise,homework}-{en,ko}.json)
for the in-browser IndexedDB auto-save workbook views.

    python3 sheets.py --check   # headers, edition parity and elaboration of every standalone copy
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from editions import book_titles
from translation import CHAPTERS

ROOT = Path(__file__).resolve().parent
BOOK = ROOT / 'DTBook'
KINDS = ('Exercise', 'Homework', 'Solutions')
LABELS = {
    False: {'Exercise': 'Exercise sheet', 'Homework': 'Homework sheet', 'Solutions': 'Solutions'},
    True: {'Exercise': '연습 시트', 'Homework': '과제 시트', 'Solutions': '해답'},
}
LANG_IMPORT = re.compile(r'^import (DTBook\.(?:Lang|Demo)\.\w+)[ \t]*$', re.M)
COMMENT = re.compile(r'/-.*?-/|--[^\n]*', re.S)


def sheet_chapters():
    return [n for n in CHAPTERS if (BOOK / 'Sheets' / f'Ch{n:02}').is_dir()]


def sheet_path(n, kind, ko=False):
    folder = BOOK / 'Translations' / 'Sheets' if ko else BOOK / 'Sheets'
    return folder / f'Ch{n:02}' / f'{kind}.lean'


def published_name(n, kind, ko=False):
    return ('ko/' if ko else '') + f'chapter-{n:02}-{kind.lower()}.lean'


def descriptor_name(n, kind, ko=False):
    edition = 'ko' if ko else 'en'
    return f'chapter-{n:02}-{kind.lower()}-{edition}.json'


def module_path(name):
    return ROOT / (name.replace('.', '/') + '.lean')


def lang_modules(chapters):
    """Shared language modules imported by these chapters, with their own imports first."""
    order = []

    def visit(name):
        if name in order:
            return
        for dep in LANG_IMPORT.findall(module_path(name).read_text()):
            visit(dep)
        order.append(name)

    for n in chapters:
        for name in LANG_IMPORT.findall((BOOK / f'Ch{n:02}.lean').read_text()):
            visit(name)
    return order


def without_imports(code):
    return '\n'.join(line for line in code.splitlines() if not line.startswith('import ')).strip('\n')


def standalone(n, kind, ko=False):
    from workbook import STARTER_LICENSE, dependencies, parse, plain, toolchain
    folder = BOOK / 'Translations' if ko else BOOK
    chapter = parse(n, folder)
    notice = STARTER_LICENSE.replace('../LICENSE.txt', '../../LICENSE.txt') if ko else STARTER_LICENSE
    parts = [f'{notice}\n'
             f'-- {book_titles(ko)[0]}\n'
             f'-- {LABELS[ko][kind]} · {chapter.title}\n'
             f'-- Generated from verso/DTBook/{"Translations/" if ko else ""}Sheets/Ch{n:02}/{kind}.lean '
             f'for {toolchain()}.']
    chapters = [*dependencies(n, folder), n]
    for name in lang_modules(chapters):
        parts.append(f'\n-- Imported module: {name}\n' + without_imports(module_path(name).read_text()))
    for number in chapters[:-1]:
        manuscript = parse(number, folder)
        parts.append(f'\n-- The Lean blocks of Chapter {number}')
        parts += [plain(b.code) for b in manuscript.blocks if b.kept]
    parts.append('\n-- The Lean blocks of the chapter')
    parts += [plain(b.code) for b in chapter.blocks if b.kept]
    parts.append(f'\n-- {LABELS[ko][kind]}\n' + without_imports(sheet_path(n, kind, ko).read_text()))
    return '\n\n'.join(p for p in parts if p) + '\n'


def code_only(text):
    return [line.rstrip() for line in COMMENT.sub('', without_imports(text)).splitlines() if line.strip()]


def problems(n, ko=False):
    from workbook import headers
    found = []
    for kind in KINDS[:2]:
        found += headers(sheet_path(n, kind, ko).read_text())
    return found


def write_sheets(site, revision='local'):
    from lean_playground import playground_config
    from workbook import live_project

    out = site / 'lean'
    (out / 'ko').mkdir(parents=True, exist_ok=True)
    workbooks_dir = site / 'workbooks'
    workbooks_dir.mkdir(parents=True, exist_ok=True)
    base_url, project = playground_config()
    fallback_proj = live_project()
    editor_url = (base_url.rstrip('/') + '/') if base_url else 'https://live.lean-lang.org/'
    editor_proj = project if base_url else fallback_proj
    rev_id = revision if re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9._-]{0,127}', str(revision or '')) else 'local'

    for n in sheet_chapters():
        for ko in (False, True):
            if not sheet_path(n, 'Exercise', ko).exists():
                continue
            for kind in KINDS:
                (out / published_name(n, kind, ko)).write_text(standalone(n, kind, ko), encoding='utf-8')
            for kind in ('Exercise', 'Homework'):
                starter_rel = f'../lean/{published_name(n, kind, ko)}'
                descriptor = {
                    'book': 'lean4-dependent-types',
                    'edition': 'ko' if ko else 'en',
                    'chapter': f'chapter-{n:02}',
                    'exercise': f'ch{n:02}-{kind.lower()}',
                    'revision': rev_id,
                    'starter': starter_rel,
                    'editor': editor_url,
                    'project': editor_proj,
                    'fallbackProject': fallback_proj,
                    'fallbackStarter': starter_rel,
                }
                (workbooks_dir / descriptor_name(n, kind, ko)).write_text(
                    json.dumps(descriptor, indent=2, ensure_ascii=False) + '\n',
                    encoding='utf-8',
                )


def panel(n, ko):
    """The download and interactive browser workbook panel for a sheet chapter."""
    labels = LABELS[ko]
    if ko:
        heading = '연습과 과제'
        text = ('연습 시트와 과제 시트는 이 장의 Lean 정의를 담은 독립 파일이다. '
                '브라우저 편집기(자동 저장 지원)에서 바로 열거나 내려받아 각 <code>sorry</code>를 '
                '증명이나 정의로 바꾸고 <code>lean 파일이름</code>으로 검사한다. '
                '해답 파일은 같은 선언 머리를 증명한다.')
        descriptions = {
            'Exercise': '이 장의 핵심 정의와 정리를 연습하는 독립 Lean 시트 (브라우저 자동 저장 지원).',
            'Homework': '언어와 메타이론을 확장하는 심화 과제 시트 (브라우저 자동 저장 지원).',
        }
    else:
        heading = 'Exercises and homework'
        text = ('The exercise sheet and the homework sheet are standalone Lean files that contain the '
                'definitions of this chapter. Practice directly in the browser with local auto-save or '
                'download the files, replace each <code>sorry</code> by a proof or a definition, and check '
                'with <code>lean FILE</code>. The solutions prove the same declaration headers.')
        descriptions = {
            'Exercise': 'Standalone Lean practice problems for this chapter with browser auto-save.',
            'Homework': 'Extended language and metatheory homework problems with browser auto-save.',
        }
    links = ''.join(
        f'<li><a href="lean/{published_name(n, kind, ko)}" download data-sheet="{kind.lower()}">'
        f'{labels[kind]}</a></li>'
        for kind in KINDS
    )
    cards = ''.join(
        f'<div class="sheet-workbook" data-sheet-kind="{kind.lower()}" '
        f'data-workbook-descriptor="workbooks/{descriptor_name(n, kind, ko)}">'
        f'<div class="workbook-intro"><div><h3>{labels[kind]}</h3>'
        f'<p>{descriptions[kind]}</p></div>'
        f'<div class="workbook-launch"></div></div></div>'
        for kind in ('Exercise', 'Homework')
    )
    return (
        f'<section class="sheet-panel" data-chapter="{n:02}"><h2>{heading}</h2><p>{text}</p>'
        f'<ul>{links}</ul><div class="sheet-workbooks">{cards}</div></section>'
    )


def elaborate(path, allow_sorry):
    result = subprocess.run(['lean', str(path)], cwd=ROOT, capture_output=True, text=True, timeout=1800)
    output = (result.stdout + result.stderr).strip()
    if result.returncode:
        return output
    if not allow_sorry and 'sorry' in output:
        return output
    return ''


def check(chapters=None):
    from workbook import headers
    from translation import state
    failures = []
    chapters = chapters or sheet_chapters()
    jobs = []
    waiting = set()
    with TemporaryDirectory() as tmp:
        for n in chapters:
            solved = set(headers(sheet_path(n, 'Solutions').read_text()))
            stated = problems(n)
            if not stated:
                failures.append(f'Chapter {n}: the sheets state no problem')
            if len(stated) != len(set(stated)):
                failures.append(f'Chapter {n}: a declaration appears twice in the sheets')
            for header in stated:
                if header not in solved:
                    failures.append(f'Chapter {n}: problem without a solution of the same header: {header}')
            if any('sorry' in line for line in code_only(sheet_path(n, 'Solutions').read_text())):
                failures.append(f'Chapter {n}: the solutions contain sorry')
            for kind in KINDS:
                ko = sheet_path(n, kind, True)
                editions = [False]
                if ko.exists():
                    if code_only(ko.read_text()) != code_only(sheet_path(n, kind).read_text()):
                        failures.append(f'Chapter {n}: Korean {kind} sheet differs from the English Lean code')
                    editions.append(True)
                elif state(n) == 'current':
                    failures.append(f'Chapter {n}: Korean {kind} sheet is missing')
                else:
                    waiting.add(n)
                for edition in editions:
                    path = Path(tmp) / published_name(n, kind, edition).replace('/', '-')
                    path.write_text(standalone(n, kind, edition), encoding='utf-8')
                    jobs.append((n, kind, edition, path))
        workers = max(1, min(len(jobs), os.cpu_count() or 1, 8))
        with ThreadPoolExecutor(workers) as pool:
            results = pool.map(lambda job: elaborate(job[3], job[1] != 'Solutions'), jobs)
            for (n, kind, edition, _), output in zip(jobs, results):
                if output:
                    lines = '\n'.join(l for l in output.splitlines() if 'error' in l or 'sorry' in l)[:3000]
                    failures.append(f'Chapter {n}: standalone {kind} ({"ko" if edition else "en"}) fails\n{lines or output[:3000]}')
    for n in sorted(waiting):
        print(f'Chapter {n}: the Korean chapter is not current yet; only the English sheets were checked',
              file=sys.stderr)
    if failures:
        raise SystemExit('\n'.join(failures))
    print(f'{len(chapters)} sheet chapter(s): problems have solutions with the same headers, '
          f'both editions share the Lean code, and {len(jobs)} standalone files elaborate.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', required=True)
    parser.parse_args()
    check()
