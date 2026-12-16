import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'verso'))
from build_site import apply_edition_moves


class EditionMovesTests(unittest.TestCase):
    def test_waiting_or_missing_chapters_skip_only_their_korean_moves(self):
        for waiting, missing in [(set(), set()), ({1}, set()), ({2}, set()),
                                 ({1, 2}, set()), (set(), {2})]:
            with self.subTest(waiting=waiting, missing=missing), TemporaryDirectory() as directory:
                stage, mapping = self.fixture(directory, waiting, missing)
                unavailable = waiting | missing
                apply_edition_moves(stage, mapping, unavailable)
                self.assert_redirects(stage / 'chapter-01/index.html', 'chapter-02/#lesson')
                self.assert_redirects(stage / 'chapter-03/index.html', 'chapter-04/#lesson')
                self.assert_redirects(stage / 'ko/chapter-03/index.html', 'chapter-04/#lesson')
                korean_one = stage / 'ko/chapter-01/index.html'
                if unavailable:
                    self.assertNotIn('../chapter-02/#lesson', korean_one.read_text())
                    if 1 not in unavailable:
                        self.assert_redirects(korean_one, 'chapter-04/#lesson')
                    else:
                        self.assertNotIn('data-textbook-moved-anchors', korean_one.read_text())
                else:
                    self.assert_redirects(korean_one, 'chapter-02/#lesson')

    def test_available_korean_destinations_still_fail_and_recover(self):
        with TemporaryDirectory() as directory:
            stage, mapping = self.fixture(directory, {2}, set())
            current_target = stage / 'ko/chapter-04/index.html'
            current_target.write_text('<body></body>')
            with self.assertRaisesRegex(ValueError, 'Moved anchor target missing: .*chapter-04'):
                apply_edition_moves(stage, mapping, {2})
            current_target.write_text('<body id="lesson"></body>')
            apply_edition_moves(stage, mapping, {2})
            self.assert_redirects(stage / 'ko/chapter-03/index.html', 'chapter-04/#lesson')

    def test_invalid_common_map_fails_even_if_korean_chapters_are_unavailable(self):
        for bad_map, message in [
            ({'chapter-01': {'old': 'chapter-02/#typo'}}, 'target missing'),
            ({'chapter-01': {'old': 'chapter-99/#lesson'}}, 'target missing'),
            ({'chapter-99': {'old': 'chapter-02/#lesson'}}, 'source page missing'),
            ({'chapter-01': {'old': '../chapter-02/#lesson'}}, 'Invalid moved anchor target'),
            ({'chapter-01': []}, 'Invalid moved anchor chapter'),
        ]:
            with self.subTest(bad_map=bad_map), TemporaryDirectory() as directory:
                stage, mapping = self.fixture(directory, {1, 2}, set())
                mapping.write_text(json.dumps(bad_map))
                with self.assertRaisesRegex(ValueError, message):
                    apply_edition_moves(stage, mapping, {1, 2})

    def assert_redirects(self, page, destination):
        html = page.read_text()
        self.assertEqual(html.count('data-textbook-moved-anchors'), 1)
        self.assertIn('../' + destination, html)
        self.assertNotIn('../ko/', html)

    def fixture(self, directory, waiting, missing):
        stage = Path(directory) / 'stage'
        for edition in ('', 'ko'):
            for n in range(1, 5):
                if edition and n in missing:
                    continue
                page = stage / edition / f'chapter-{n:02}/index.html'
                page.parent.mkdir(parents=True)
                page.write_text('<h1>번역 갱신 대기</h1>' if edition and n in waiting
                                else '<body id="lesson"></body>')
        mapping = Path(directory) / 'moves.json'
        mapping.write_text(json.dumps({
            'chapter-01': {'old': 'chapter-02/#lesson', 'another': 'chapter-04/#lesson'},
            'chapter-03': {'old': 'chapter-04/#lesson'},
        }))
        return stage, mapping
