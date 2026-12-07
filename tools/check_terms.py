"""Check reader-visible Korean prose against the workbook glossary."""
from html.parser import HTMLParser
from pathlib import Path
import sys
import re

import markdown


class Prose(HTMLParser):
    def __init__(self):
        super().__init__()
        self.literal_depth = 0
        self.text = []

    def handle_starttag(self, tag, attrs):
        if tag in {"code", "pre"}:
            self.literal_depth += 1
        if tag in {"p", "li", "td", "br", "h1", "h2", "h3"}:
            self.text.append("\n")

    def handle_endtag(self, tag):
        if tag in {"code", "pre"}:
            self.literal_depth -= 1
            self.text.append("\n")

    def handle_data(self, data):
        if not self.literal_depth:
            self.text.append(re.sub(r"\s+", " ", data))


def visible(source):
    parser = Prose()
    parser.feed(markdown.markdown(source, extensions=["fenced_code", "tables"]))
    return "".join(parser.text)


def violations(source, terms):
    prose = visible(source)
    found = []
    for term in terms:
        pattern = re.escape(term) + r"(?=$|[^가-힣]|들(?![가-힣])|(?:들)?(?:으로|에서|에게|부터|처럼|이다|이며|인|이|가|을|를|에|의|로|와|과|은|는|도|만)(?:도|만|는|의)?(?![가-힣]))"
        for block in re.split(r"[.!?。\n]+", prose):
            if term == "판정식" and not re.search(r"(?:타입|평가)\s+판정식|판정식(?:을|이)\s*유도|judgment\s*[(（]판정식[)）]", block):
                continue
            if re.search(pattern, block):
                found.append(term)
                break
    return found


def main():
    glossary = Path("docs/glossary.md")
    rows = [line.strip("|").split("|") for line in glossary.read_text().splitlines()
            if line.startswith("|")]
    terms = {term.strip(): row[1].strip() for row in rows[2:]
             for term in row[4].split(",") if term.strip() != "—"}
    if not terms:
        raise ValueError("용어집 표에 검사할 표기가 없습니다")
    failed = False
    for path in sorted(Path("docs").rglob("*.md")):
        if path == glossary:
            continue
        for term in violations(path.read_text(), terms):
            print(f"{path}: {term} → {terms[term]}")
            failed = True
    return failed


if __name__ == "__main__":
    sys.exit(main())
