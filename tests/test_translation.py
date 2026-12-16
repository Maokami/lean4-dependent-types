from pathlib import Path
import sys
import base64
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / 'verso'), str(ROOT / 'scripts')]
import translation
import translation_intake as intake
import editions
import korean_site
import study
import workbook


class TranslationTests(unittest.TestCase):
    def test_same_math_can_move_within_but_not_between_paragraphs(self):
        translation.check_pair('Evaluate $`x` at $`s`.', '$`s`에서 $`x`를 평가한다.')
        with self.assertRaisesRegex(ValueError, 'formula'):
            translation.check_pair('Read $`x`.\n\nRead $`y`.', '$`y`를 읽는다.\n\n$`x`를 읽는다.')

    def test_paragraphs_destinations_identifiers_and_spelling(self):
        for en, ko in [
            ('Read.\n\nProve.', '읽어라.'),
            ('[Result](chapter-02/#a)', '[결과](chapter-02/#b)'),
            ('*Theorem 1.3.*', '*정리 1.4.*'),
            ('*Theorem 1.3.*', '*보조정리 1.3.*'),
            ('Selected cases checked in Lean.', 'Lean으로 검사됨.'),
            ('*Structural induction* gives the claim.', '*구조 귀납법*을 쓴다.'),
            ('*Structural induction* gives the claim.', '*귀납*을 쓴다.'),
            ('Do the exercise.', 'Do the exercise.'),
        ]:
            with self.subTest(en=en), self.assertRaises(ValueError):
                translation.check_pair(en, ko)

    def test_current_chapter_waits_for_an_imported_stale_translation(self):
        imports = {8: [], 9: [8], 10: [9], 11: [10], 13: [11], 14: [8], 15: []}
        states = {n: 'current' for n in imports}
        with patch.object(translation, 'imported_chapters', lambda n: imports[n]):
            self.assertEqual(translation.publishable(states), set(imports))
            states[9] = 'stale'
            self.assertEqual(translation.publishable(states), {8, 14, 15})
            states[9], states[8] = 'current', 'missing'
            self.assertEqual(translation.publishable(states), {15})

    def test_imported_chapters_follow_the_english_manuscript(self):
        # Chapter 9 builds on the checker of Chapter 8 and on the consumer of Chapter 6.
        self.assertEqual(sorted(translation.imported_chapters(9)), [6, 8])
        self.assertEqual(translation.imported_chapters(1), [])

    def test_source_and_relevant_term_changes_invalidate_independently(self):
        src = 'By structural induction.'
        initial = translation.stamps(src)
        self.assertNotEqual(initial[0], translation.stamps(src + ' Hence.')[0])
        records = translation.terms()
        with patch.dict(records['structural induction'], ko='새 표기'):
            self.assertNotEqual(initial[1], translation.stamps(src)[1])
        with patch.dict(records['inversion'], ko='새 표기'):
            self.assertEqual(initial, translation.stamps(src))

    def test_first_exercise_keeps_inserted_preface_paragraph_outside(self):
        for korean, steps in [(False, ('Install', 'Edit', 'Check')),
                              (True, ('설치', '편집', '결과'))]:
            with self.subTest(korean=korean), patch.object(
                    korean_site, 'playground_config', return_value=(None, 'DTBook')):
                extra = '<p><a href="chapter-10/">An additional introduction</a></p>'
                following = '<p><a href="chapter-11/">Continue reading</a></p>'
                instructions = ''.join(f'<p>{step}</p>' for step in steps)
                group = f'<section class="first-exercise-instructions">{instructions}</section>'
                home = f'<main><div class="titlepage"><h1>Book</h1><p>Preface</p>{extra}{group}{following}</div></main>'
                page = korean_site.format_first_exercise(home, korean=korean)
                before, card = page.split('id="first-exercise"', 1)
                card, after = card.split('</section>', 1)
                self.assertIn(extra, before)
                self.assertNotIn(extra, card)
                self.assertIn(following, after)
                for step in steps:
                    paragraph = f'<p>{step}</p>'
                    self.assertEqual(card.count(paragraph), 1)
                    self.assertEqual(page.count(paragraph), 1)
                with self.assertRaisesRegex(ValueError, 'first-exercise instruction section'):
                    korean_site.format_first_exercise(home.replace(group, ''), korean=korean)

    def test_stale_edition_preserves_inbound_url_without_presenting_old_text(self):
        with TemporaryDirectory() as tmp:
            site = Path(tmp)
            (site / 'index.html').write_text(
                '<main><div class="titlepage"><h1>Book</h1><p>Preface</p>'
                '<section class="first-exercise-instructions"><p>Install</p><p>Edit</p><p>Check</p>'
                '</section></div><h2>Contents</h2></main>')
            for n in translation.CHAPTERS:
                dest = site / f'chapter-{n:02}' / 'index.html'
                dest.parent.mkdir()
                dest.write_text('<main><h1>Chapter</h1></main>')
            names = {n: f'Chapter {n}' for n in translation.CHAPTERS}
            with patch.object(korean_site, 'state', lambda n: 'stale' if n == 1 else 'missing'), patch.object(
                    korean_site, 'titles', return_value=names), patch.object(
                    editions, 'chapter_link', lambda n: f'chapter-{n:02}/index.html'):
                self.assertEqual(korean_site.publish(site, site), set(translation.CHAPTERS))
            outdated = (site / 'ko/chapter-01/index.html').read_text()
            self.assertIn('번역 갱신 대기', outdated)
            self.assertIn('href="../../chapter-01/index.html"', outdated)
            self.assertIn('location.hash', outdated)
            self.assertFalse((site / 'ko/chapter-02/index.html').exists())
            self.assertIn('ko/index.html#ch02', (site / 'chapter-02/index.html').read_text())
            home = (site / 'ko/index.html').read_text()
            self.assertIn('href="chapter-01/index.html">1장 영어 원문 읽기</a>', home)
            self.assertIn('href="lean/ko/chapter-01-exercise.lean" download', home)
            self.assertIn('href="ko/terms.json">용어 데이터와 출처 (JSON)</a>', home)

    def test_result_number_may_take_a_korean_particle(self):
        translation.check_pair('*Lemma 18.1 and Corollary 18.2.* Proved.', '*보조정리 18.1과 따름정리 18.2.* 증명했다.')
        with self.assertRaisesRegex(ValueError, 'result kind'):
            translation.check_pair('*Lemma 18.1.* Proved.', '*정리 18.1.* 증명했다.')

    def test_korean_chapters_import_the_korean_chain_only(self):
        english = 'import DTBook.Disclosure\nimport DTBook.Ch07\n\nRead the rule.'
        translation.check_pair(english, 'import DTBook.Disclosure\nimport DTBook.Translations.Ch07\n\n규칙을 읽는다.')
        for korean in ('import DTBook.Disclosure\nimport DTBook.Ch07\n\n규칙을 읽는다.',
                       'import DTBook.Disclosure\nimport DTBook.Translations.Ch06\n\n규칙을 읽는다.',
                       'import DTBook.Translations.Disclosure\nimport DTBook.Translations.Ch07\n\n규칙을 읽는다.'):
            with self.subTest(korean=korean), self.assertRaisesRegex(ValueError, 'Verso structure'):
                translation.check_pair(english, korean)

    def test_workbook_starter_follows_imports_and_stops_at_exercises(self):
        def chapter(n, imports, body):
            return (''.join(f'import DTBook.Ch{m:02}\n' for m in imports) + f'#doc (Manual) "Title {n}" =>\n\n'
                    + body)
        with TemporaryDirectory() as tmp:
            book = Path(tmp)
            (book / 'Ch01.lean').write_text(chapter(1, [], '# Rules\n\n```lean\ndef one := 1\n```\n\n'
                '# Exercises\n\n```lean -keep\ntheorem t1 : one = 1 := by\n  sorry\n```\n\n'
                '# Solutions and Further Reading\n\n```lean\ntheorem t1 : one = 1 := rfl\n```\n'))
            (book / 'Ch02.lean').write_text(chapter(2, [1], '# Rules\n\n```lean\nimport Foo\ndef two := one + one\n```\n\n'
                '```lean -keep +error\ndef broken : Nat := "x"\n```\n\n'
                '# Exercises\n\n```lean -keep\ntheorem t2 : two = 2 := by\n  sorry\n```\n\n'
                '# Solutions and Further Reading\n\n```lean\ntheorem t2 : two = 3 := rfl\n```\n\n'
                '# Sources and Formalization\n\n```lean\ndef late := 0\n```\n'))
            text = workbook.starter(2, book)
            for wanted in ('def one := 1', 'theorem t1 : one = 1 := rfl', 'def two := one + one', 'theorem t2 : two = 2 := by'):
                self.assertIn(wanted, text)
            for unwanted in ('sorry\n\n-- Chapter 2', 'import Foo', 'broken', 'two = 3', 'late'):
                self.assertNotIn(unwanted, text)
            self.assertLess(text.index('def one'), text.index('def two'))
            self.assertEqual(workbook.correspondence(1, book), ([], 1))
            self.assertEqual(workbook.correspondence(2, book), (['theorem t2 : two = 2'], 1))
            self.assertEqual(workbook.exercise_names(2, book), ['t2'])

    def test_reader_intake_stays_off_without_both_variables(self):
        for env in ({}, {'READER_INTAKE_ENDPOINT': 'https://dt-reader-intake.example.workers.dev/submit'},
                    {'READER_INTAKE_SITEKEY': '0x4AAAAAAAAAAAAAAAAAAAAA'}):
            with self.subTest(env=env), patch.dict(study.os.environ, env, clear=True):
                self.assertIsNone(study.reader_intake_config())
        with patch.dict(study.os.environ, {'READER_INTAKE_ENDPOINT': 'https://example.org/submit',
                                           'READER_INTAKE_SITEKEY': '0x4AAAAAAAAAAAAAAAAAAAAA'}, clear=True):
            with self.assertRaises(ValueError):
                study.reader_intake_config()

    def test_human_translation_pr_holds_queue(self):
        def pages(url):
            if 'issues?' in url:
                return []
            if '/files' in url:
                return [{'filename': 'verso/DTBook/Translations/Ch02.lean'}]
            return [{'number': 10, 'html_url': 'pr/10'}]
        with patch.object(intake, 'pages', pages), patch.object(intake, 'queue', return_value=[2]):
            self.assertEqual(intake.select(), (None, 'Translation review in progress: pr/10 blocked_by=#10 state=unknown'))

    def test_pr49_head_4d98a02_against_old_and_changed_base(self):
        before = ('13027010e7045f683f944391b6248139f80ea333dbbab2f26ce916cbb9e626e8',
                  'f8fe687d84e0f94bf60ff131f378174666af4290ec08022170f140be52cacaf1')
        header = '-- English SHA-256: %s\n-- Terminology SHA-256: %s\n' % before
        files = [{'sha': '85f7f03e380c5fab642f2b12bfb3c63c539e5d60', 'filename': 'verso/DTBook/Translations/Ch03.lean'}]
        with patch.object(intake, 'api', return_value={'content': base64.b64encode(header.encode())}) as blob, patch.object(
                intake, 'stamps', return_value=before) as base:
            self.assertEqual(intake.fingerprint(files), 'current')
            base.return_value = ('f34cfbf7a3903c8576ea28267fd8407222d62c0a8ab77e643add02d3e1507dbd', before[1])
            self.assertEqual(intake.fingerprint(files), 'stale')
            blob.return_value = {'content': ''}
            self.assertEqual(intake.fingerprint(files), 'unknown')

    def test_blocked_outputs_with_unreadable_blob(self):
        with TemporaryDirectory() as tmp:
            summary, output = Path(tmp) / 'summary', Path(tmp) / 'output'
            pr = {'number': 49, 'html_url': 'pr/49'}
            files = [{'filename': 'verso/DTBook/Translations/Ch03.lean', 'sha': 'unavailable'}]
            with patch.object(intake, 'pages', side_effect=[[], [pr], files]), patch.object(intake, 'queue', return_value=[3]), patch.object(
                    intake, 'api', side_effect=ValueError()), patch.dict(intake.os.environ, {'GITHUB_STEP_SUMMARY': str(summary), 'GITHUB_OUTPUT': str(output)}):
                intake.main()
                self.assertEqual(output.read_text(), 'blocked_by=#49\nstate=unknown\n')
                self.assertIn('pr/49', summary.read_text())
