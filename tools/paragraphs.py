"""Give workbook paragraphs stable, revision-addressed feedback links."""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
from urllib.parse import urlencode
from xml.etree import ElementTree as ET

from markdown.extensions import Extension
from markdown.treeprocessors import Treeprocessor

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/Maokami/lean4-dependent-types"


@lru_cache(maxsize=1)
def revision():
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if os.environ.get("GITHUB_REPOSITORY") == "Maokami/lean4-dependent-types" and os.environ.get("GITHUB_SHA") == sha:
        return sha
    refs = subprocess.check_output(["git", "branch", "-r", "--contains", sha, "--list", "origin/*"],
                                   cwd=ROOT, text=True)
    return sha if refs.strip() else None


@lru_cache(maxsize=None)
def published(slug):
    return revision() and not subprocess.check_output(
        ["git", "status", "--porcelain", "--", f"docs/{slug}.md"], cwd=ROOT)


@lru_cache(maxsize=1)
def aliases():
    return json.loads((ROOT / "tools/paragraph_aliases.json").read_text())


def stable_anchor(slug, anchor):
    history = aliases().get(slug, {})
    seen = set()
    while anchor in history:
        if anchor in seen:
            raise ValueError(f"{slug}: cyclic anchor aliases")
        seen.add(anchor)
        anchor = history[anchor]
    return anchor


class Feedback(Treeprocessor):
    def run(self, root):
        slug = self.md.feedback_page
        if slug is None:
            return
        counts = {}
        for paragraph in list(root.iter("p")) + [li for li in root.iter("li") if li.find("p") is None and li.find("ul") is None and li.find("ol") is None]:
            quote = "".join(paragraph.itertext()).strip()
            if not quote or "\x02" in quote or len(quote) < 12:
                continue
            key = "p-" + sha256(f"{slug}\n{quote}".encode()).hexdigest()[:12]
            counts[key] = counts.get(key, 0) + 1
            anchor = key if counts[key] == 1 else f"{key}-{counts[key]}"
            anchor = stable_anchor(slug, anchor)
            paragraph.set("id", anchor)
            if serving or not published(slug):
                continue
            details = ET.SubElement(paragraph, "span", {"class": "paragraph-feedback"})
            for kind in ["질문", "정정"]:
                title = f"[원고 {kind}] {slug}#{anchor}"
                body = (f"원고 판본 {revision()}\n\n"
                        f"[{slug}.md]({REPO}/blob/{revision()}/docs/{slug}.md) · 문단 `#{anchor}`\n\n"
                        f"> {quote[:400]}\n\n{kind} 내용\n\n")
                link = ET.SubElement(details, "a", {"href": REPO + "/issues/new?" +
                                     urlencode({"title": title, "body": body})})
                link.text = kind
                link.tail = " "
            history = ET.SubElement(details, "a", {"href": REPO + "/issues?" +
                                   urlencode({"q": f'is:issue in:title "{slug}#{anchor}"'})})
            history.text = "처리 이력"


class ParagraphLinks(Extension):
    page = None

    def extendMarkdown(self, md):
        md.feedback_page = self.page
        md.treeprocessors.register(Feedback(md), "feedback", 0)


extension = ParagraphLinks()
serving = False


def on_startup(*, command, dirty):
    global serving
    serving = command == "serve"


def on_config(config):
    config.markdown_extensions.append(extension)
    return config


def on_page_markdown(markdown, page, **kwargs):
    path = page.file.src_uri
    slug = Path(path).stem
    chapters = json.loads((ROOT / "tools/chapter_reviews.json").read_text())
    in_book = slug in chapters or slug == "values"
    extension.page = path[:-3] if in_book and path.endswith(".md") else None
    return markdown
