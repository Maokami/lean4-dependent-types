"""Add addressable passages to Verso's chapter HTML, before adding reader controls."""
import hashlib
from html import unescape
import re

# Verso emits paragraphs and plain code listings as complete p/pre elements.
ELEMENT = re.compile(r'<h[1-3]\b[^>]*\bid="(?P<section>[^"]+)"[^>]*>|'
                     r'<(?P<tag>p|pre)(?P<attrs>\s[^>]*|)>(?P<body>.*?)</(?P=tag)>', re.S)
LABEL = re.compile(r'<strong>\s*(Definition|Lemma|Theorem|Proposition|Corollary|Example|Exercise)'
                   r'\s+(\d+(?:\.\d+)+)\b')
# Exercises and their solutions are labelled by number alone, for example *3.2.*
NUMBERED = re.compile(r'<strong>\s*(\d+\.\d+)\.\s*</strong>')


# Keep the public IDs for these revised passages, including their feedback registry keys.
PUBLISHED_PASSAGE_IDS = {
    'ch04-v2-s9-p-86a01bf7ed15': 'ch04-v2-s9-p-72f979508bcf',
    'ch04-v2-s9-p-d65eb0591b35': 'ch04-v2-s9-p-2060427310b6',
    'ch04-v2-s9-p-57eaf315c4a4': 'ch04-v2-s9-p-b8c180eddf38',
    'ch08-v2-s5-p-40fc1ccf53cc': 'ch08-v2-s5-p-827a1d51ea75',
    'ch09-v2-s2-p-c299f401736f': 'ch09-v2-s2-p-e7e0caf019ee',
    'ch09-v2-s8-p-52d1d633466b': 'ch09-v2-s8-p-14eddfd8c977',
    'ch09-v2-s7-p-16865cf21f2f': 'ch09-v2-s7-p-ff464babdb46',
}


def address_passages(page):
    start = page.index('<section>', page.index('<main>'))
    end = page.index('</main>', start)
    section = None
    example = None
    counts = {}

    def address(match):
        nonlocal section, example
        if match['section']:
            section = match['section']
            example = None
            return match[0]
        if not section or re.search(r'\bid="', match['attrs']):
            return match[0]
        content = match['body'].strip()
        text = ' '.join(unescape(re.sub(r'<[^>]+>', '', content)).split())
        if not text:
            return match[0]
        label = LABEL.match(content)
        numbered = NUMBERED.match(content)
        key = (label[1].lower() + '-' + label[2].replace('.', '-') if label
               else 'exercise-' + numbered[1].replace('.', '-') if numbered
               else hashlib.sha256(text.encode()).hexdigest()[:12])
        # Sections carry the edition (chNN-v2-sK); passages before the first section get it here, so no
        # second-edition address coincides with a first-edition one.
        base = f'{section}-v2-p-{key}' if re.fullmatch(r'ch[0-9]{2}', section) else f'{section}-p-{key}'
        counts[base] = count = counts.get(base, 0) + 1
        if label:
            example = base if label[1] == 'Example' else None
        anchor = base if count == 1 else f'{base}-{count}'
        if example and content.startswith('<code class="math display">'):
            # Keep addresses for example equations across TeX formatting edits.
            semantic = example + '-equation'
            counts[semantic] = counts.get(semantic, 0) + 1
            stable = f'{semantic}-{counts[semantic]}'
            alias = f'<span id="{anchor}" data-current-passage="{stable}"></span>'
            return f'<{match["tag"]} id="{stable}" data-passage{match["attrs"]}>{alias}{match["body"]}</{match["tag"]}>'
        anchor = PUBLISHED_PASSAGE_IDS.get(anchor, anchor)
        return f'<{match["tag"]} id="{anchor}" data-passage' + match[0][len(match['tag']) + 1:]

    return page[:start] + ELEMENT.sub(address, page[start:end]) + page[end:]
