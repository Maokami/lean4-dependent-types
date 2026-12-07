"""Render the chapter review index during the MkDocs build."""
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/Maokami/lean4-dependent-types"


@lru_cache(maxsize=None)
def previous(commit, path):
    proc = subprocess.run(["git", "show", f"{commit}:{path}"], cwd=ROOT, capture_output=True, text=True)
    return proc.stdout if proc.returncode == 0 else None


def glossary(text):
    rows = [line.strip("|").split("|") for line in text.splitlines() if line.startswith("|")]
    return {row[0].strip(): [cell.strip() for cell in row] for row in rows[2:]}


def prose(text):
    # Ignore code, link destinations and HTML tags. Preserve the visible link label.
    text = re.sub(r"(?ms)^```.*?^```[^\n]*", "", text)
    text = re.sub(r"`[^`]+`", "", text)
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    return re.sub(r"<[^>]+>", "", text)


def impact(before, after, manuscript, slug=None):
    changed = []
    for key in sorted(before.keys() | after.keys()):
        old, new = before.get(key), after.get(key)
        if old == new:
            continue
        aliases = {word.strip() for row in (old, new) if row
                   for word in [*row[:2], *row[-1].split(",")]} - {"—"}
        examples = {m for row in (old, new) if row for m in re.findall(r"\]\(([^)#]+)\.md", row[3])}
        if slug in examples or any(word in manuscript for word in aliases):
            changed.append(key)
    return changed


def on_page_markdown(markdown, page, **kwargs):
    if page.file.src_uri != "curriculum.md":
        return markdown
    rows = ["## 장별 원고 검토", "", "| 장 | 학습 기록 | 검토 커밋 | 원고 상태 |",
            "| --- | --- | --- | --- |"]
    glossary_path = "docs/glossary.md"
    current = glossary((ROOT / glossary_path).read_text())
    records = json.loads((ROOT / "tools/chapter_reviews.json").read_text())
    chapters = []
    for path in (ROOT / "docs").glob("*.md"):
        content = path.read_text()
        match = re.match(r"# (\d+)\.", content)
        if match:
            chapters.append((int(match[1]), path.stem, content))
    for chapter_no, slug, chapter in sorted(chapters):
        number = int(re.search(r"/issues/(\d+)", chapter)[1])
        commit = records.get(slug, {}).get("reviewed")
        label, state = "—", "미검토"
        if commit:
            label = f"[{commit[:8]}]({REPO}/commit/{commit})"
            unit = re.search(r"start/(\w+)\.lean", chapter)[1]
            paths = [f"docs/{slug}.md", f"docs/hints/{slug}.md", f"docs/solutions/{slug}.md",
                     f"docs/start/{unit}.lean", f"docs/solutions/{unit}.lean"]
            texts = [(ROOT / path).read_text() for path in paths]
            older = [previous(commit, path) for path in paths]
            if all(text is None for text in older):
                state = "검토 자료 없음 · Git 이력 확인"
            else:
                old_glossary = previous(commit, glossary_path)
                manuscript = "\n".join(prose(text) for text in older[:3] + texts[:3] if text)
                changes = impact(glossary(old_glossary or ""), current, manuscript, slug)
                if older != texts:
                    changes.append("장 원고·실습")
                state = "갱신 필요 · " + ", ".join(changes) if changes else "검토 판본과 일치"
        rows.append(f"| [{chapter_no}장]({slug}.md) | [#{number}]({REPO}/issues/{number}) | {label} | {state} |")
    return markdown + "\n" + "\n".join(rows) + "\n"
