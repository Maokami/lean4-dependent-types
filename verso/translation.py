"""Plan Korean translation work from the English manuscript and its published glossary.

This module must stay self-contained: the translation automation copies it alone into a
temporary directory and runs ``--chapter N`` there.
"""
import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import os
import subprocess
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
BOOK = ROOT / 'DTBook'
KOREAN = BOOK / 'Translations'
# The published chapters of this edition. The first edition's 21 chapters were replaced at once
# (docs/writing-plan.ko.md); build_site.py leaves a notice at the addresses that no longer exist.
CHAPTERS = range(1, 12)
PART_INTROS = ('Part1Intro', 'Part2Intro', 'Part3Intro', 'Part4Intro')
SUPPLEMENTS = ('Glossary', 'Sources')
ROW = re.compile(r'^\*\n  \* (.+)\n  \* (.+)\n  \* (.+)\n  \* (.+)$', re.M)
PROTECTED = re.compile(r'```[^\n]*\n.*?\n```|\$\$?`[^`]+`|`[^`]+`|\]\([^ )]+\)', re.S)
HEADER = re.compile(r'-- English SHA-256: ([0-9a-f]{64})\n-- Terminology SHA-256: ([0-9a-f]{64})\n')
KOREAN_CHAR = re.compile('[가-힣]')
# Both editions define the same Lean declarations, so the Korean chapters import each other.
CHAPTER_IMPORT = re.compile(r'import DTBook\.(Ch\d\d)')


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


@lru_cache(maxsize=1)
def terms():
    """The public glossary supplies the preferred spellings. Evidence names its scope."""
    records = {}
    text = (BOOK / 'Glossary.lean').read_text()
    for table in re.findall(r':::table \+header\n(.*?)\n:::', text, re.S):
        rows = ROW.findall(table)
        if len(rows) != table.splitlines().count('*'):
            raise ValueError('Unparsed glossary row')
        for english, korean, meaning, first_use in rows[1:]:
            if english in records:
                raise ValueError(f'Duplicate glossary entry: {english}')
            records[english] = dict(en=english, ko=korean, meaning=meaning, first_use=first_use,
                                    forbidden=[], evidence=[])
    policy = json.loads((ROOT / 'term-evidence.json').read_text())
    for name, extra in policy.items():
        if name not in records:
            raise ValueError(f'{name}: terminology evidence for a term missing from the glossary')
        if set(extra) - {'evidence', 'forbidden', 'source_aliases', 'check_mentions'}:
            raise ValueError(f'{name}: glossary policy cannot override the published entry')
        for entry in extra.get('evidence', []):
            if (not all(entry.get(k) for k in ('source', 'locator', 'kind', 'url'))
                    or not entry['url'].startswith('https://')):
                raise ValueError(f'{name}: incomplete terminology evidence')
        records[name].update(extra)
    return records


@lru_cache(maxsize=None)
def term_pattern(name, aliases=()):
    forms = re.sub(r' \([^)]*\)$', '', name).split(' / ') + list(aliases)
    return re.compile(r'(?<!\w)(?:' + '|'.join(map(re.escape, forms)) + r')(?:s|es)?(?!\w)', re.I)


def relevant_terms(source):
    return [entry for name, entry in terms().items()
            if term_pattern(name, tuple(entry.get('source_aliases', []))).search(source)]


def stamps(source):
    vocabulary = [(r['en'], r['ko'], r['forbidden'], r.get('check_mentions', False),
                   r.get('source_aliases', [])) for r in relevant_terms(source)]
    return digest(source), digest(json.dumps(sorted(vocabulary), ensure_ascii=False))


def chapter_paths(n):
    name = f'Ch{n:02}.lean'
    return BOOK / name, KOREAN / name


def state(n):
    en, ko = chapter_paths(n)
    if not ko.exists():
        return 'missing'
    if not en.exists():
        raise ValueError(f'{ko.name}: translation without an English chapter')
    header = HEADER.match(ko.read_text())
    if not header:
        raise ValueError(f'{ko.name}: missing English or terminology fingerprint')
    return 'current' if header.groups() == stamps(en.read_text()) else 'stale'


def imported_chapters(n):
    """English chapters whose Lean declarations chapter n imports directly."""
    source = chapter_paths(n)[0].read_text()
    return [int(m) for m in re.findall(r'^import DTBook\.Ch(\d\d)$', source, re.M)]


def publishable(states):
    """Current translations whose imported Korean chapters are also publishable.

    The Korean chapters import each other, so a current chapter that builds on a stale
    translation would elaborate the old Lean definitions. It waits with its dependency.
    """
    ready = {}
    def ok(n):
        if n not in ready:
            ready[n] = False
            ready[n] = states.get(n) == 'current' and all(ok(m) for m in imported_chapters(n))
        return ready[n]
    return {n for n in states if ok(n)}


def queue():
    states = {n: state(n) for n in CHAPTERS if chapter_paths(n)[0].exists()}
    return [n for status in ('stale', 'missing') for n in states if states[n] == status]


def protected_lines(source):
    tokens = []
    def keep(match):
        tokens.append(match[0])
        return f'⟪{len(tokens)-1}⟫'
    lines = PROTECTED.sub(keep, source).splitlines()
    for line in lines:
        if not line.strip():
            continue
        ids = re.findall(r'⟪(\d+)⟫', line)
        yield line, Counter(tokens[int(i)] for i in ids)


# These labels describe different evidence for a result. Keep the scope as well as the name.
PROOF_STATUS = {
    'selected cases checked in lean': '일부 경우만 Lean으로 검사됨',
    'checked in lean': 'Lean으로 검사됨',
    'externally checked': '외부에서 검사됨',
    'paper proof only': '종이 증명만',
}
RESULT = {'Definition': '정의', 'Lemma': '보조정리', 'Theorem': '정리', 'Corollary': '따름정리',
          'Example': '예', 'Proposition': '명제'}


def same_structure(a, b):
    """Verso structure is identical, except that chapter imports stay within one edition."""
    english = CHAPTER_IMPORT.fullmatch(a)
    return b == f'import DTBook.Translations.{english[1]}' if english else a == b


def check_pair(english, korean):
    en, ko = list(protected_lines(english)), list(protected_lines(korean))
    if len(en) != len(ko):
        raise ValueError('Different number of manuscript units (paragraphs, list items, or headings)')
    forbidden = {v for row in terms().values() for v in row['forbidden']}
    required = [(term_pattern(r['en'], tuple(r.get('source_aliases', []))), r['ko'])
                for r in terms().values() if r.get('check_mentions')]
    for i, ((a, src), (b, dst)) in enumerate(zip(en, ko), 1):
        if src != dst:
            raise ValueError(f'Unit {i}: changed formula, code, or link destination')
        if a.startswith(('import ', 'open ', '%%%', 'tag :=', 'file :=', 'number :=', ':::')) or a in ('*', '{licenseInfo}'):
            if not same_structure(a, b):
                raise ValueError(f'Unit {i}: changed Verso structure')
            continue
        prefix = r'^(?:#doc \(Manual\) |#+ |\s*\* |\d+\. )?'
        if re.match(prefix, a)[0] != re.match(prefix, b)[0]:
            raise ValueError(f'Unit {i}: changed heading or list structure')
        if re.search('[A-Za-z]{2}', a) and not KOREAN_CHAR.search(b):
            raise ValueError(f'Unit {i}: missing Korean prose')
        if Counter(re.findall(r'(?<![0-9])\d+(?:\.\d+)+', a)) != Counter(re.findall(r'(?<![0-9])\d+(?:\.\d+)+', b)):
            raise ValueError(f'Unit {i}: changed definition, theorem, or section number')
        label = re.match(r'^(?:\* )?\*([A-Z][a-z]+) (\d+(?:\.\d+)+)', a)
        if label and label[1] in RESULT and not re.match(
                r'^(?:\* )?\*' + RESULT[label[1]] + ' ' + re.escape(label[2]) + r'(?!\.?[0-9])', b):
            raise ValueError(f'Unit {i}: changed numbered result kind')
        source_note, note = a.lower(), b
        for original, preferred in PROOF_STATUS.items():
            if source_note.count(original) != note.count(preferred):
                raise ValueError(f'Unit {i}: changed proof status {original}')
            source_note, note = source_note.replace(original, ''), note.replace(preferred, '')
        for alias in forbidden:
            if alias in b:
                raise ValueError(f'Unit {i}: glossary forbids {alias}')
        for pattern, preferred in required:
            if pattern.search(a) and preferred not in b:
                raise ValueError(f'Unit {i}: missing preferred term {preferred}')
        for label in re.findall(r'\*([a-zA-Z][a-zA-Z -]+)\*', a):
            entry = terms().get(label.lower())
            if entry and entry['ko'] not in b:
                raise ValueError(f"Unit {i}: {label} requires {entry['ko']}")


def verify(n):
    en, ko = chapter_paths(n)
    if state(n) != 'current':
        raise ValueError(f'Chapter {n}: out of date or missing')
    check_pair(en.read_text(), HEADER.sub('', ko.read_text(), count=1))


def glossary_prose(english, korean):
    """Check the bilingual headword columns before comparing the translated prose."""
    original = ROW.findall(english)
    translated = ROW.findall(korean)
    english_header = ('English', 'Korean', 'Meaning', 'First use')
    korean_header = ('영어', '한국어', '뜻', '첫 사용')
    expected = [korean_header if row == english_header else row[:2] for row in original]
    actual = [row if row == korean_header else row[:2] for row in translated]
    if expected != actual:
        raise ValueError('Glossary: changed table header, English headword, Korean equivalent, or row order')

    pattern = r'*\n  * 표제어\n  * 대응어\n  * \3\n  * \4'
    return ROW.sub(pattern, english), ROW.sub(pattern, korean)


def supplement_state(module):
    en, ko = BOOK / f'{module}.lean', KOREAN / f'{module}.lean'
    if not ko.exists():
        return 'missing'
    if not en.exists():
        raise ValueError(f'{ko.name}: translation without an English module')
    header = HEADER.match(ko.read_text())
    if not header:
        raise ValueError(f'{ko.name}: missing English or terminology fingerprint')
    return 'current' if header.groups() == stamps(en.read_text()) else 'stale'


def verify_supplement(module):
    en, ko = BOOK / f'{module}.lean', KOREAN / f'{module}.lean'
    if not ko.exists():
        raise ValueError(f'{module}: missing Korean translation')
    english, korean = en.read_text(), ko.read_text()
    header = HEADER.match(korean)
    if not header or header.groups() != stamps(english):
        raise ValueError(f'{module}: out of date English or terminology fingerprint')
    korean = HEADER.sub('', korean, count=1)
    if module == 'Glossary':
        english, korean = glossary_prose(english, korean)
    check_pair(english, korean)


def home_stamp():
    source = (ROOT / 'DTBook.lean').read_text()
    start = source.index('#doc (Manual)')
    end = source.index('\n{include ', start)
    return f'<!-- English preface SHA-256: {digest(source[start:end].strip())} -->'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--chapter', type=int, choices=CHAPTERS)
    options.add_argument('--check', type=int, choices=CHAPTERS)
    options.add_argument('--supplement', choices=(*PART_INTROS, *SUPPLEMENTS))
    options.add_argument('--queue', action='store_true')
    options.add_argument('--terms', action='store_true')
    options.add_argument('--home-stamp', action='store_true')
    args = parser.parse_args()
    if args.chapter:
        source = chapter_paths(args.chapter)[0].read_text()
        code, vocabulary = stamps(source)
        print(f'-- English SHA-256: {code}\n-- Terminology SHA-256: {vocabulary}')
        print(json.dumps(relevant_terms(source), ensure_ascii=False, indent=2))
    elif args.supplement:
        source = (BOOK / f'{args.supplement}.lean').read_text()
        code, vocabulary = stamps(source)
        print(f'-- English SHA-256: {code}\n-- Terminology SHA-256: {vocabulary}')
    elif args.check:
        verify(args.check)
    elif args.home_stamp:
        print(home_stamp())
    elif args.terms:
        print(json.dumps(list(terms().values()), ensure_ascii=False, indent=2))
    elif args.queue:
        print(' '.join(f'{n:02}' for n in queue()))
    else:
        if home_stamp() not in (KOREAN / 'home.html').read_text().splitlines():
            raise ValueError('Review the Korean home against DTBook.lean, then update its --home-stamp')
        for module in (*PART_INTROS, *SUPPLEMENTS):
            if (BOOK / f'{module}.lean').exists():
                verify_supplement(module)
        changed = set()
        if os.environ.get('TRANSLATION_BASE'):
            paths = subprocess.check_output(['git', 'diff', '--name-only', '--diff-filter=AMR',
                os.environ['TRANSLATION_BASE'] + '...HEAD', '--', 'verso/DTBook/Translations'],
                cwd=ROOT.parent, text=True).splitlines()
            changed = {Path(p).name for p in paths}
        for n in CHAPTERS:
            if chapter_paths(n)[1].name in changed or state(n) == 'current':
                verify(n)
        print('Current Korean chapters verified. Outstanding chapters:', *queue())


if __name__ == '__main__':
    main()
