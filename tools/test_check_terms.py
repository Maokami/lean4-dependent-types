import unittest

from check_terms import violations


class TermTests(unittest.TestCase):
    def test_markdown_prose(self):
        terms = {"귀납가설", "구성자"}
        self.assertCountEqual(violations("**귀납**가설과 [구성자](first.md)", terms), terms)
        self.assertEqual(violations(
            "귀납가정과 생성자. `구성자` [생성자](구성자.md)\n\n```lean\n#check 귀납가설\n```", terms), [])

    def test_korean_context_and_rendered_whitespace(self):
        terms = {"구성자", "판정식", "구조 재귀"}
        self.assertEqual(violations("이 문서의 구성자료를 읽는다. 짝수 여부의 판정식으로 쓴다.", terms), [])
        self.assertEqual(violations("구조\n재귀를 사용한다.", terms), ["구조 재귀"])
        self.assertEqual(violations("구조\n\n재귀를 사용한다.", terms), [])
        self.assertEqual(violations("타입 판정식을 유도한다.", terms), ["판정식"])
