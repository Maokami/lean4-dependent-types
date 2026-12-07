"""Offline replays of synthetic base, proposal and squash revisions."""
import base64
import os
import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import merge_translation as merger
import translation_intake as intake
import translation


def blob(raw):
    return {'encoding': 'base64', 'size': len(raw), 'content': base64.b64encode(raw).decode()}


ENGLISH = ('A proposition is a type.\n\nA proof is a term of that type.\n\n'
           'Tactics build the same term.\n\nThe checker compares both terms.\n')
KOREAN = '명제는 타입이다.\n\n증명은 그 타입의 항이다.\n\n전술도 같은 항을 만든다.\n\n검사기는 두 항을 비교한다.\n'
GLOSSARY = ':::table +header\n*\n  * English\n  * Korean\n  * Meaning\n  * First use\n:::\n'


def synthetic_book(verso):
    """A one-chapter edition small enough to read, checked by the real translator."""
    (verso / 'DTBook/Translations').mkdir(parents=True)
    shutil.copy(translation.__file__, verso / 'translation.py')
    (verso / 'DTBook/Glossary.lean').write_text(GLOSSARY)
    (verso / 'term-evidence.json').write_text('{}\n')
    (verso / 'DTBook/Ch01.lean').write_text(ENGLISH)
    header = subprocess.check_output([sys.executable, '-I', str(verso / 'translation.py'), '--chapter', '1'], text=True)
    (verso / 'DTBook/Translations/Ch01.lean').write_text(''.join(header.splitlines(True)[:2]) + KOREAN)


class TranslationHistoryTests(unittest.TestCase):
    def test_byte_identical_squash_allows_the_verified_chapter(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            ko = 'verso/DTBook/Translations/Ch01.lean'
            synthetic_book(work / 'verso')
            chapter = work / ko
            original = chapter.read_bytes()
            def revise(rows, blank):
                return b''.join(line.rstrip(b'\n') + (' 이 해석을 따른다.'.encode() if n in rows else b'')
                                + (b'\n\n' if n in blank else b'\n') for n,line in enumerate(original.splitlines(True), 1))
            def git(*args):
                return subprocess.check_output(['git', '-C', tmp, '-c', 'user.name=Fixture', '-c', 'user.email=test@example.org',
                                                '-c', 'commit.gpgSign=false', *args], text=True).strip()
            def check():
                subprocess.run([sys.executable, '-I', str(work/'verso/translation.py'), '--check', '1'], check=True)
            check()
            git('init', '-q', '-b', 'ancestor')
            git('add', '.')
            git('commit', '-qm', '1장')
            git('switch', '-qc', 'proposal')
            proposed = revise({3, 5, 7}, {4, 7})
            chapter.write_bytes(proposed)
            check()
            git('commit', '-qam', 'Revise the three paragraphs')
            head = git('rev-parse', 'HEAD')
            git('switch', '-qc', 'base', 'ancestor')
            chapter.write_bytes(revise({3}, set()))
            git('commit', '-qam', 'Revise the shared paragraph')
            check()
            base = git('rev-parse', 'HEAD')
            git('merge', '--squash', 'proposal')
            self.assertEqual(chapter.read_bytes(), proposed)
            check()
            git('reset', '--hard', 'HEAD')
            pr = {'number': 1, 'title': '[Korean translation] 1', 'draft': False, 'user': {'login':'github-actions[bot]'},
                  'base': {'ref':'main'}, 'head': {'sha': head, 'repo': {'full_name': merger.REPO}}}
            review = {'state':'APPROVED','commit_id':head,'user':{'type':'User','login':'Maokami'}}
            status = {'context':'Textbook verification','state':'success','creator':pr['user']}
            files = [{'filename':ko, 'status':'modified', 'sha':git('rev-parse', f'{head}:{ko}')}]
            def api(path):
                if path.startswith(f'repos/{intake.REPO}/compare/'):
                    return {'merge_base_commit':{'sha':'ancestor'}}
                return {f'repos/{intake.REPO}/contents/{ko}?ref={head}': blob(proposed),
                        f'repos/{intake.REPO}/contents/{ko}?ref=ancestor': blob(original)}[path]
            run = subprocess.run
            writes = []
            def capture(cmd, *args, **kwargs):
                if cmd[:2] == ['gh', 'api']:
                    writes.append(cmd)
                    return subprocess.CompletedProcess(cmd, 0)
                return run(cmd, *args, **kwargs)
            translation.terms.cache_clear()
            self.addCleanup(translation.terms.cache_clear)
            with patch.object(intake, 'ROOT', work/'verso'), patch.object(translation, 'ROOT', work/'verso'), patch.object(
                    translation, 'BOOK', work/'verso/DTBook'), patch.object(translation, 'KOREAN', chapter.parent), patch.object(
                    intake, 'api', side_effect=api), patch.object(merger, 'pages', side_effect=[[pr],[review],files,[status]]), patch.object(
                    merger, 'api', return_value={'object': {'sha': base}}), patch.object(subprocess,'run',side_effect=capture):
                old = Path.cwd()
                os.chdir(work)
                try:
                    self.assertEqual(intake.fingerprint(files, pr), 'current')
                    self.assertTrue(merger.merge_one())
                finally:
                    os.chdir(old)
            self.assertEqual(len(writes), 1)
            self.assertIn(f'sha={head}', writes[0])

    def test_coedited_english_includes_independent_base_edit(self):
        en = 'verso/DTBook/Ch01.lean'
        ko = 'verso/DTBook/Translations/Ch01.lean'
        ancestor = 'First.\n' + 'Middle.\n' * 8 + 'Last.\n'
        proposal = ancestor.replace('Last.', 'Updated last.')
        base = ancestor.replace('First.', 'Updated first.')
        def stamps(english):
            return translation.digest(english), 'a' * 64
        header = '-- English SHA-256: %s\n-- Terminology SHA-256: %s\n' % stamps(proposal)
        changes = [{'filename': ko, 'sha': 'chapter', 'status': 'added'},
                   {'filename': en, 'sha': 'english', 'status': 'modified'}]
        responses = {(ko, 'head'): header, (en, 'head'): proposal, (en, 'ancestor'): ancestor}
        def contents(url):
            name, ref = url.split('/contents/')[1].split('?ref=')
            return blob(responses[name, ref].encode())
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / 'DTBook/Ch01.lean'
            source.parent.mkdir()
            source.write_text(base)
            with patch.object(intake, 'ROOT', root), patch.object(intake, 'chapter_paths', return_value=(source, None)), patch.object(
                    intake, 'api', side_effect=contents), patch.object(intake, 'merge_ancestor', return_value='ancestor'), patch.object(
                    intake, 'stamps', side_effect=stamps):
                self.assertEqual(intake.fingerprint(changes), 'unknown')
                self.assertEqual(intake.fingerprint(changes, {'head': {'sha': 'head'}}), 'stale')
                responses[en, 'head'] = ancestor
                self.assertEqual(intake.merged_file(en, 'modified', 'ancestor', 'head'), base.encode())
