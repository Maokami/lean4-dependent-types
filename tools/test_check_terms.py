import unittest

from check_terms import violations


class TermTests(unittest.TestCase):
    def test_markdown_prose(self):
        terms = {"귀납가설", "구성자"}
        self.assertCountEqual(violations("**귀납**가설과 [구성자](first.md)", terms), terms)
        self.assertEqual(violations(
            "귀납가정과 생성자. `구성자` [생성자](구성자.md)\n\n```lean\n#check 귀납가설\n```", terms), [])
