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
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=ROOT, text=True)


def glossary(text):
    rows = [line.strip("|").split("|") for line in text.splitlines() if line.startswith("|")]
    return {row[0].strip(): [cell.strip() for cell in row] for row in rows[2:]}


def impact(before, after, manuscript):
    changed = []
    for key in sorted(before.keys() | after.keys()):
        old, new = before.get(key), after.get(key)
        if old == new:
            continue
        aliases = {word.strip() for row in (old, new) if row
                   for word in [*row[:2], *row[-1].split(",")]} - {"—"}
        if any(word in manuscript for word in aliases):
            changed.append(key)
    return changed


def on_page_markdown(markdown, page, **kwargs):
    if page.file.src_uri != "curriculum.md":
        return markdown
    rows = ["## 장별 원고 검토", "", "| 장 | 학습 기록 | 검토 커밋 | 원고 상태 |",
            "| --- | --- | --- | --- |"]
    glossary_path = "docs/glossary.md"
    current = glossary((ROOT / glossary_path).read_text())
    for slug, record in json.loads((ROOT / "tools/chapter_reviews.json").read_text()).items():
        commit = record["reviewed"]
        paths = [f"docs/{slug}.md", f"docs/hints/{slug}.md", f"docs/solutions/{slug}.md"]
        chapter = (ROOT / paths[0]).read_text()
        unit = re.search(r'start/(\w+)\.lean', chapter)[1]
        paths.extend([f"docs/start/{unit}.lean", f"docs/solutions/{unit}.lean"])
        texts = [(ROOT / path).read_text() for path in paths]
        older = [previous(commit, path) for path in paths]
        changes = impact(glossary(previous(commit, glossary_path)), current,
                         "\n".join(older + texts))
        if older != texts:
            changes.append("장 원고·실습")
        state = "갱신 필요 · " + ", ".join(changes) if changes else "검토 판본과 일치"
        number = record["issue"]
        rows.append(f"| [{record['chapter']}장]({slug}.md) | [#{number}]({REPO}/issues/{number}) "
                    f"| [{commit[:8]}]({REPO}/commit/{commit}) | {state} |")
    return markdown + "\n" + "\n".join(rows) + "\n"
