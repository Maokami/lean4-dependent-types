import unittest

from review_index import impact


class ImpactTests(unittest.TestCase):
    def test_definition_edit_only_marks_chapters_using_the_concept(self):
        old = {"constructor": ["constructor", "생성자", "A.1", "이전", "구성자"]}
        new = {"constructor": ["constructor", "생성자", "A.1", "수정", "구성자"]}
        self.assertEqual(impact(old, new, "목록의 생성자를 고른다."), ["constructor"])
        self.assertEqual(impact(old, new, "두 함수를 합성한다."), [])
        self.assertEqual(impact(old, {}, "구성자 표기"), ["constructor"])
