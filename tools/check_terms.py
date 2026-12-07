"""Check reader-visible Korean prose against the workbook glossary."""
from html.parser import HTMLParser
from pathlib import Path
import sys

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
            self.text.append(data)


def visible(source):
    parser = Prose()
    parser.feed(markdown.markdown(source, extensions=["fenced_code", "tables"]))
    return "".join(parser.text)


def violations(source, terms):
    prose = visible(source)
    return [term for term in terms if term in prose]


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
