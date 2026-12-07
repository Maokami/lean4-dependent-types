"""Verify the reader-facing table after a strict MkDocs build."""
from pathlib import Path
import json
import re
from xml.etree import ElementTree as ET

records = json.loads(Path("tools/chapter_reviews.json").read_text())
page = Path("site/curriculum/index.html").read_text()
table = next((t for t in re.findall(r"<table>.*?</table>", page, re.S)
              if "<th>원고 상태</th>" in t), "")
if not table:
    raise SystemExit("과정표의 검토 표 누락")
rows = ET.fromstring(table).findall("./tbody/tr")
if len(rows) != 20:
    raise SystemExit(f"20장 필요, 실제 {len(rows)}행")
for n, row in enumerate(rows, 1):
    cells = row.findall("td")
    slug = cells[0].find("a").attrib["href"].strip("/").split("/")[-1]
    chapter = Path(f"docs/{slug}.md").read_text()
    issue = re.search(r"https://github.com/Maokami/lean4-dependent-types/issues/\d+", chapter)[0]
    commit = records.get(slug, {}).get("reviewed")
    if not chapter.startswith(f"# {n}.") or cells[1].find("a").attrib["href"] != issue:
        raise SystemExit(f"{n}장 실습 이슈 불일치")
    if commit and cells[2].find("a").attrib["href"].split("/")[-1] != commit:
        raise SystemExit(f"{n}장 검토 커밋 불일치")
    if not (cells[3].text or "").startswith(("미검토", "갱신 필요", "검토 판본과 일치", "검토 자료 없음")):
        raise SystemExit(f"{n}장 상태 누락")
print("검토 과정표의 20개 장·학습 이슈·판본·상태 확인")
