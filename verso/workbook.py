"""Build each chapter's Lean workbook starter from the Verso sources, and check it.

A starter is plain Lean (no imports) made of
  1. the kept ```lean blocks of every chapter this chapter imports, transitively, in import order,
  2. this chapter's kept blocks before its Exercises section,
  3. this chapter's exercise statements: the ```lean -keep blocks of the Exercises section.
Blocks marked +error are never copied. The published site serves each starter as
lean/chapter-NN.lean, and the chapter's Lean workbook panel opens it on live.lean-lang.org.

python3 workbook.py --check elaborates every starter with `lean` (sorry is allowed) and checks
that every exercise declaration has a solution with exactly the same header.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from html import escape
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from translation import CHAPTERS, NEW_EDITION

ROOT = Path(__file__).resolve().parent
BOOK = ROOT / 'DTBook'
EXERCISES, SOLUTIONS, SOURCES = 'Exercises', 'Solutions and Further Reading', 'Sources and Formalization'
FENCE = re.compile(r'^```lean([^\n]*)\n(.*?)^```[ \t]*$', re.M | re.S)
HEADING = re.compile(r'^# (.+)$', re.M)
IMPORT = re.compile(r'^import DTBook\.Ch(\d\d)[ \t]*$', re.M)
DECLARATION = re.compile(
    r'^(?:@\[[^\]\n]*\][ \t]*\n?)?(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*'
    r'(?:theorem|lemma|def|abbrev|instance|example|structure|inductive)\b', re.M)


def toolchain():
    return (ROOT / 'lean-toolchain').read_text().strip()


def live_project():
    """live.lean-lang.org names its core-only projects after the Lean release, e.g. lean-v4.36.0."""
    version = re.fullmatch(r'leanprover/lean4:(v\d+\.\d+\.\d+(?:-rc\d+)?)', toolchain())
    if not version:
        raise ValueError(f'Unsupported toolchain for the browser editor: {toolchain()}')
    return 'lean-' + version[1]


@dataclass
class Block:
    section: str
    flags: str
    code: str

    @property
    def kept(self):
        return '-keep' not in self.flags.split() and '+error' not in self.flags.split()

    @property
    def exercise(self):
        flags = self.flags.split()
        return self.section == EXERCISES and '-keep' in flags and '+error' not in flags


@dataclass
class Chapter:
    number: int
    title: str
    imports: list
    blocks: list = field(default_factory=list)


def parse(number, folder=BOOK):
    text = (folder / f'Ch{number:02}.lean').read_text()
    title = re.search(r'^#doc \(Manual\) "([^"]+)"', text, re.M)[1]
    chapter = Chapter(number, title, [int(m) for m in IMPORT.findall(text)])
    headings = [(m.start(), m[1].strip()) for m in HEADING.finditer(text)]
    for match in FENCE.finditer(text):
        section = ''
        for position, name in headings:
            if position < match.start():
                section = name
        chapter.blocks.append(Block(section, match[1], match[2]))
    return chapter


def plain(code):
    """Drop imports and Verso-only lines, which have no meaning in a standalone file."""
    return '\n'.join(line for line in code.splitlines()
                     if not line.startswith(('import ', 'open Verso'))).strip('\n')


def dependencies(number, folder=BOOK):
    order, seen = [], set()

    def visit(n, path):
        if n in path:
            raise ValueError(f'Import cycle through chapter {n}')
        if n in seen:
            return
        for m in parse(n, folder).imports:
            visit(m, path | {n})
        seen.add(n)
        order.append(n)

    visit(number, frozenset())
    return order[:-1]


# Starters are code from the book: they carry the Apache-2.0 notice when downloaded alone.
STARTER_LICENSE = ('-- SPDX-License-Identifier: Apache-2.0\n'
                   '-- Part of “Lean 4 Workbook: From Specifications to Proofs”. Code is licensed under the\n'
                   '-- Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0 (copy: ../LICENSE.txt).\n'
                   '-- The book text is CC BY 4.0. Details: https://github.com/Maokami/lean4-dependent-types#라이선스')


def starter(number, folder=BOOK):
    chapter = parse(number, folder)
    parts = [f'{STARTER_LICENSE}\n'
             f'-- Lean workbook · Chapter {number}: {chapter.title}\n'
             f'-- Generated from verso/DTBook/Ch{number:02}.lean for {toolchain()}.\n'
             '-- Replace each `sorry` after the Exercises marker with a proof.']
    for n in dependencies(number, folder):
        earlier = parse(n, folder)
        parts.append(f'\n-- Chapter {n}: {earlier.title}')
        parts += [plain(b.code) for b in earlier.blocks if b.kept]
    parts.append(f'\n-- Chapter {number}: {chapter.title}')
    for block in chapter.blocks:
        if block.section in (EXERCISES, SOLUTIONS, SOURCES):
            break
        if block.kept:
            parts.append(plain(block.code))
    parts.append(f'\n-- Exercises · Chapter {number}')
    parts += [plain(b.code) for b in chapter.blocks if b.exercise]
    return '\n\n'.join(p for p in parts if p) + '\n'


def headers(code):
    """Declaration headers: the text from the keyword up to `:=`, `where` or a match arm."""
    starts = [m.start() for m in DECLARATION.finditer(code)] + [len(code)]
    found = []
    for begin, end in zip(starts, starts[1:]):
        text = code[begin:end]
        stop = min([i for i in (text.find(':='), text.find(' where'), text.find('\n  |')) if i >= 0] or [len(text)])
        found.append(' '.join(text[:stop].split()))
    return found


def correspondence(number, folder=BOOK):
    """Every exercise statement reappears, header for header, among the kept solutions."""
    chapter = parse(number, folder)
    exercises = [h for b in chapter.blocks if b.exercise for h in headers(b.code)]
    solutions = {h for b in chapter.blocks if b.section == SOLUTIONS and b.kept for h in headers(b.code)}
    return [h for h in exercises if h not in solutions], len(exercises)


def exercise_names(number, folder=BOOK):
    chapter = parse(number, folder)
    names = []
    for block in chapter.blocks:
        if block.exercise:
            for header in headers(block.code):
                name = re.match(r'(?:\S+\s+)*?(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)', header)
                if name:
                    names.append(name[1])
    return names


def present():
    """Chapters with an exercise section and a starter. New-edition chapters keep their problems
    in separate sheets (sheets.py) and have none."""
    return [n for n in CHAPTERS if (BOOK / f'Ch{n:02}.lean').exists() and n not in NEW_EDITION]


def write_starters(site, chapters=None):
    out = site / 'lean'
    out.mkdir(exist_ok=True)
    rows = []
    for n in chapters or present():
        name = f'chapter-{n:02}.lean'
        (out / name).write_text(starter(n), encoding='utf-8')
        rows.append(f'<li><a href="{name}" download>{escape(name)}</a> · Chapter {n}: {escape(parse(n).title)}</li>')
    if chapters is None:
        from sheets import KINDS, published_name, sheet_chapters, write_sheets
        write_sheets(site)
        for n in sheet_chapters():
            for kind in KINDS:
                name = published_name(n, kind)
                rows.append(f'<li><a href="{name}" download>{escape(name)}</a> · {kind} · {escape(parse(n).title)}</li>')
    (out / 'index.html').write_text(
        '<!doctype html><html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width, initial-scale=1"><title>Lean workbook starters</title></head>'
        '<body><p><a href="../index.html">Back to the book</a></p><h1>Lean workbook starters</h1>'
        f'<p>Each file is standalone Lean for {escape(toolchain())}. Check it with <code>lean chapter-NN.lean</code>.</p>'
        '<p class="license-notice">The starter files are code from this book, licensed under the '
        '<a href="../LICENSE.txt">Apache License 2.0</a> (SPDX-License-Identifier: Apache-2.0). '
        'The book text is licensed under <a href="../LICENSE-CONTENT.txt">CC BY 4.0</a>.</p>'
        '<ul>' + ''.join(rows) + '</ul></body></html>\n', encoding='utf-8')


def elaborate(path):
    result = subprocess.run(['lean', str(path)], cwd=ROOT, capture_output=True, text=True, timeout=900)
    return result.returncode, (result.stdout + result.stderr).strip()


def check(chapters=None):
    every = not chapters
    if chapters and any(n in NEW_EDITION for n in chapters):
        # New-edition chapters have sheets instead of a starter; check those sheets.
        from sheets import check as check_sheets, sheet_chapters
        sheets = [n for n in chapters if n in sheet_chapters()]
        for n in chapters:
            if n in NEW_EDITION and n not in sheets:
                print(f'Chapter {n}: placeholder of the new edition; nothing to check', file=sys.stderr)
        if sheets:
            check_sheets(sheets)
        chapters = [n for n in chapters if n not in NEW_EDITION]
        if not chapters:
            return
    chapters = chapters or present()
    failures = []
    for n in chapters:
        missing, count = correspondence(n)
        for header in missing:
            failures.append(f'Chapter {n}: exercise without a solution of the same header: {header}')
        if not count:
            print(f'Chapter {n}: no ```lean -keep exercise statements; the workbook has no exercise', file=sys.stderr)
    with TemporaryDirectory() as tmp:
        paths = {}
        for n in chapters:
            paths[n] = Path(tmp) / f'chapter-{n:02}.lean'
            paths[n].write_text(starter(n), encoding='utf-8')
        workers = max(1, min(len(chapters), os.cpu_count() or 1, 8))
        with ThreadPoolExecutor(workers) as pool:
            for n, (code, output) in zip(chapters, pool.map(elaborate, (paths[n] for n in chapters))):
                if code:
                    errors = '\n'.join(line for line in output.splitlines() if 'error' in line)[:3000]
                    failures.append(f'Chapter {n}: starter does not elaborate\n{errors or output[:3000]}')
    if failures:
        raise SystemExit('\n'.join(failures))
    print(f'{len(chapters)} workbook starters elaborate; exercise and solution headers agree.')
    if every:
        from sheets import check as check_sheets
        check_sheets()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--check', action='store_true', help='elaborate every starter and compare headers')
    group.add_argument('--print', type=int, choices=CHAPTERS, metavar='N', help='print the starter of chapter N')
    parser.add_argument('--chapter', type=int, choices=CHAPTERS, action='append', help='limit --check to chapter N')
    args = parser.parse_args()
    if args.print in NEW_EDITION:
        raise SystemExit(f'Chapter {args.print} keeps its problems in DTBook/Sheets/Ch{args.print:02}/; '
                         'the site serves them as lean/chapter-NN-{exercise,homework,solutions}.lean')
    if args.print:
        sys.stdout.write(starter(args.print))
    else:
        check(args.chapter)


if __name__ == '__main__':
    main()
