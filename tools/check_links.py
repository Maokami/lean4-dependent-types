"""Check file and fragment targets in the rendered workbook."""
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit

root = Path("site").resolve()


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.targets = set()
        self.links = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            self.targets.add(attrs["id"])
        for name in ("src", "href"):
            if attrs.get(name):
                self.links.append(attrs[name])


pages = {}
for html in root.rglob("*.html"):
    page = Page()
    page.feed(html.read_text())
    pages[html] = page
if root / "index.html" not in pages:
    raise SystemExit("먼저 mkdocs build --strict를 실행하세요")

for html, page in pages.items():
    base = "https://workbook.invalid/" + html.relative_to(root).as_posix()
    for link in page.links:
        url = urlsplit(urljoin(base, link))
        if url.hostname != "workbook.invalid":
            continue
        target = root / unquote(url.path).lstrip("/")
        if target.is_dir():
            target /= "index.html"
        if not target.is_file():
            raise SystemExit(f"{html}: {link}")
        if target in pages and url.fragment and unquote(url.fragment) not in pages[target].targets:
            raise SystemExit(f"{html}: {link}")
print(f"HTML {len(pages)}개 내부 링크와 앵커 통과")
