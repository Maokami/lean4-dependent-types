"""Link rendered prose units across editions after feedback IDs have been assigned."""
from collections import Counter
from hashlib import sha256
import html
import json
from pathlib import Path
import re

from bs4 import BeautifulSoup
from mkdocs.structure.files import File

ROOT = Path(__file__).resolve().parents[1]
TRANSLATIONS = ROOT / "translations"
queue = {}


def fingerprint(text):
    return sha256(text.encode()).hexdigest()


def terms_for(text, glossary):
    terms = []
    for line in glossary.splitlines():
        if not line.startswith("|") or line.startswith(("| 영어", "| ---")):
            continue
        row = [x.strip() for x in line.strip("|").split("|")]
        if any(t.casefold() in text.casefold() for t in row[:2]):
            terms.append(line)
    return fingerprint("\n".join(sorted(terms)))


def on_files(files, config, **kwargs):
    queue.clear()
    for path in sorted(TRANSLATIONS.glob("*.json")):
        slug = path.stem
        source = files.get_file_from_path(f"{slug}.md")
        files.append(File.generated(config, f"en-{slug}.md", content=source.content_string))
    files.append(File.generated(config, "translation-queue.md", content="# 번역 검토 대기열"))
    return files


def on_page_content(html_content, page, **kwargs):
    slug = Path(page.file.src_uri).stem
    if slug == "translation-queue":
        parts = [html_content, "<p>장 본문의 문단, 목록 항목, 표의 열 제목과 내용을 비교한다. 공유 코드와 수식은 원문 그대로 읽는다.</p>"]
        for name, entries in queue.items():
            parts.append(f'<h2><a href="../{name}/">{name}</a></h2><ul>')
            for anchor, state, sample in entries:
                parts.append(f'<li><a href="../{name}/#{anchor}">{state}</a> · {html.escape(sample)}</li>')
            parts.append("</ul>")
        return "\n".join(parts)
    english = slug.startswith("en-")
    name = slug.removeprefix("en-")
    data = TRANSLATIONS / (name + ".json")
    if not data.exists() or "/" in page.file.src_uri:
        return html_content
    records = {r["sha256"]: r for r in json.loads(data.read_text())}
    glossary = (ROOT / "docs/glossary.md").read_text()
    dom = BeautifulSoup(html_content, "html.parser")
    if english:
        for heading in dom.select("h1, h2, h3, h4, h5, h6"):
            if re.search("[가-힣]", heading.get_text()):
                heading["lang"] = "ko"
    counts = Counter()
    entries = []
    other = name if english else "en-" + name
    for node in list(dom.select("p, li, td, th")):
        if node.find(["p", "li", "td", "th"]) or node.find_parent(["ul", "ol"]) and node.name != "li":
            continue
        feedback = node.select_one(".paragraph-feedback")
        if feedback:
            feedback.extract()
        text = node.get_text().strip()
        if not text or not re.search("[가-힣]", text):
            if feedback:
                node.append(feedback)
            continue
        key = fingerprint(text)
        counts[key] += 1
        anchor = "edition-" + key[:16] + (f"-{counts[key]}" if counts[key] > 1 else "")
        record = records.get(key)
        state = "미번역"
        if record:
            if record["terms_sha256"] == terms_for(text + "\n" + record["english"], glossary):
                state = "번역됨"
            else:
                state = "용어 변경 · 재검토"
        if state != "번역됨":
            entries.append((anchor, state, text[:75]))
        if english and state == "번역됨":
            node.clear()
            node.string = record["english"]
            node["lang"] = "en"
        else:
            node["lang"] = "ko"
        if feedback:
            node.append(feedback)
        marker = dom.new_tag("span", id=anchor)
        node.insert(0, marker)
        switch = dom.new_tag("a", href=f"../{other}/#{anchor}")
        switch.string = ("한국어" if state == "번역됨" else state + " · 한국어") if english else "English"
        node.append(" ")
        node.append(switch)
    if not english:
        for key, row in records.items():
            if key not in counts:
                entries.append(("", "원문 변경 · 재검토", row["key"]))
        queue[name] = entries
    return str(dom)


def on_post_page(output, page, **kwargs):
    if page.file.src_uri.startswith("en-"):
        return output.replace('<html lang="ko"', '<html lang="en"', 1)
    return output
