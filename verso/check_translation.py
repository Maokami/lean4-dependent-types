"""Check that every English chapter has a Korean manuscript that follows the glossary.

translation.py verifies the chapters whose fingerprints are current. This check covers the
whole Korean edition: each chapter must exist with a fingerprint header and avoid the
glossary's forbidden variants. Chapters whose fingerprints are out of date are compared with
the current English text as well; their differences are reported, and fail with --strict
(use it before stamping headers with translation.py --chapter N).
"""
import argparse
import re
import sys

from translation import (CHAPTERS, HEADER, KOREAN, PROTECTED, chapter_paths, check_pair, state,
                         terms)


def forbidden_in(text):
    prose = PROTECTED.sub(' ', text)
    return sorted({v for row in terms().values() for v in row['forbidden'] if v in prose})


def check(strict=False):
    failures, notes = [], []
    for n in CHAPTERS:
        en, ko = chapter_paths(n)
        if not en.exists():
            notes.append(f'Chapter {n}: English manuscript not written yet')
            continue
        if not ko.exists():
            failures.append(f'Chapter {n}: Korean manuscript {ko.name} is missing')
            continue
        text = ko.read_text()
        if not HEADER.match(text):
            failures.append(f'{ko.name}: the first two lines must be the English and terminology fingerprints')
            continue
        for variant in forbidden_in(HEADER.sub('', text, count=1)):
            failures.append(f'{ko.name}: glossary forbids {variant}')
        status = state(n)
        try:
            check_pair(en.read_text(), HEADER.sub('', text, count=1))
        except ValueError as error:
            message = f'{ko.name} ({status}): {error}'
            (failures if strict or status == 'current' else notes).append(message)
        else:
            if status == 'stale':
                notes.append(f'{ko.name}: structure matches; review the text, then stamp it with translation.py --chapter {n}')
    home = (KOREAN / 'home.html').read_text()
    if not re.match(r'<!-- English preface SHA-256: [0-9a-f]{64} -->\n', home):
        failures.append('home.html: the first line must be the stamp printed by translation.py --home-stamp')
    for variant in forbidden_in(home):
        failures.append(f'home.html: glossary forbids {variant}')
    for note in notes:
        print(note, file=sys.stderr)
    if failures:
        raise SystemExit('\n'.join(failures))
    print('Korean manuscripts are present, stamped and free of forbidden variants.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--strict', action='store_true', help='also fail on structural differences in stale chapters')
    check(parser.parse_args().strict)
