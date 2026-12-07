from unittest import TestCase
from unittest.mock import patch
import markdown
import paragraphs


class RevisionLinks(TestCase):
    def test_alias_survives_second_edit(self):
        with patch.object(paragraphs, "aliases", return_value={"first": {"third": "second", "second": "first"}}):
            self.assertEqual(paragraphs.stable_anchor("first", "third"), "first")

    def test_serve_keeps_anchor_without_remote_intake(self):
        extension = paragraphs.ParagraphLinks()
        extension.page = "first"
        with patch.object(paragraphs, "serving", True), patch.object(paragraphs, "published", return_value=True):
            output = markdown.markdown("브라우저에서 계속 편집할 수 있는 판본입니다.", extensions=[extension])
        self.assertIn('id="p-', output)
        self.assertNotIn("issues/new", output)
