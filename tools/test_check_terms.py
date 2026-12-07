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

    def test_reviewed_manuscript_examples(self):
        terms = {"판정식", "귀납가설", "구성자"}
        for source in ["짝수 여부를 판단할 때 이 Boolean 식을 판정식으로 쓴다.",
                       "짝수 여부를 검사하는 판정식을 작성한다. 다음 절에서는 타입 판단을 유도한다.",
                       "꼬리의 귀납가정에도 같은 보조정리를 적용한다."]:
            self.assertEqual(violations(source, terms), [])
        for source, term in [("문맥 Γ에서 항 e의 타입이 A라는 판정식을 유도한다.", "판정식"),
                             ("꼬리의 귀납가설에도 같은 보조정리를 적용한다.", "귀납가설"),
                             ("논리합의 두 구성자들을 비교한다.", "구성자")]:
            self.assertEqual(violations(source, terms), [term])

    def test_bare_plural_and_independent_boolean_clause(self):
        terms = {"판정식", "구성자"}
        self.assertEqual(violations("# 두 구성자들", terms), ["구성자"])
        self.assertEqual(violations("judgment는 판단이며, 짝수 여부를 계산하는 판정식을 쓴다.", terms), [])
