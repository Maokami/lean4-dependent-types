"""Generate parallel chapter pages, keeping untranslated paragraphs in Korean."""
from hashlib import sha256
import html
import json
from pathlib import Path
import re

from mkdocs.structure.files import File

ROOT = Path(__file__).resolve().parents[1]
TRANSLATIONS = ROOT / "translations"


def parallel(slug, source):
    rows = json.loads((TRANSLATIONS / f"{slug}.json").read_text())
    by_hash = {row["sha256"]: row for row in rows}
    if len(by_hash) != len(rows):
        raise ValueError(f"{slug}: duplicate source fingerprint")
    linked = set()
    pending = []
    ko, en = [], []
    fence = False
    for block in source.rstrip().split("\n\n"):
        digest = sha256(block.encode()).hexdigest()
        # Code and headings are shared across editions.
        is_prose = bool(block.strip()) and not fence and not block.startswith(("#", "```", "<", "|"))
        fence ^= bool(len(re.findall(r"(?m)^```", block)) % 2)
        if not is_prose:
            ko.append(block)
            en.append(block)
            continue
        anchor = "edition-" + digest[:16]
        row = by_hash.get(digest)
        if row:
            linked.add(digest)
            translation = html.escape(row["english"])
        else:
            pending.append((anchor, block[:80].replace("\n", " ")))
            translation = block
        ko.append(f'<a id="{anchor}"></a>\n\n' + block + f'\n\n[English](en-{slug}.md#{anchor})')
        en.append(f'<a id="{anchor}"></a>\n\n' + translation + f'\n\n[한국어]({slug}.md#{anchor})')
    stale = [r['key'] for r in rows if r['sha256'] not in linked]
    return "\n\n".join(ko), "\n\n".join(en), pending, stale


def on_files(files, config, **kwargs):
    queue = ["# 번역 검토 대기열", "", "영어판은 번역이 준비된 문단부터 제공한다. 나머지는 한국어 정본을 표시한다."]
    for path in sorted(TRANSLATIONS.glob("*.json")):
        slug = path.stem
        page = files.get_file_from_path(f"{slug}.md")
        ko, en, pending, stale = parallel(slug, page.content_string)
        page.content_string = ko
        english = File.generated(config, f"en-{slug}.md", content=en)
        files.append(english)
        queue.append(f"## [{slug}]({slug}.md) · [English](en-{slug}.md)")
        if stale:
            queue.append("변경된 원문 지문 · " + ", ".join(stale))
        for anchor, sample in pending:
            plain = re.sub(r"[^가-힣a-zA-Z0-9 ,·]", " ", sample)
            queue.append(f"- [원문]({slug}.md#{anchor}) · {plain}")
    files.append(File.generated(config, "translation-queue.md", content="\n\n".join(queue)))
