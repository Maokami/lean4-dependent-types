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
    'ch01-v2-p-879a9e052935': 'ch01-v2-s1-p-d73a47344dd6',
    'ch01-v2-s10-p-128b59750492': 'ch01-v2-s5-p-500b69193dcf',
    'ch01-v2-s10-p-21a39cb56e2d': 'ch01-v2-s5-p-c162fd36a93d',
    'ch01-v2-s2-p-4725bd3940d0': 'ch01-v2-s2-p-bfcfc1826842',
    'ch01-v2-s2-p-b67b1ac58e2b': 'ch01-v2-s2-p-db24399580f8',
    'ch01-v2-s5-p-dda185afd953': 'ch01-v2-s5-p-dacd388d5710',
    'ch01-v2-s9-p-1a948f1b4374': 'ch01-v2-s9-p-1a948f1b4374-4',
    'ch01-v2-s9-p-1a948f1b4374-2': 'ch01-v2-s9-p-9f29a130438b',
    'ch01-v2-s9-p-1a948f1b4374-3': 'ch01-v2-s9-p-9f29a130438b-2',
    'ch01-v2-s9-p-8f65223004a7': 'ch01-v2-s9-p-ec6c168f4411',
    'ch01-v2-s9-p-8f65223004a7-2': 'ch01-v2-s9-p-ec6c168f4411-2',
    'ch01-v2-s9-p-9f29a130438b': 'ch01-v2-s9-p-1a948f1b4374',
    'ch01-v2-s9-p-9f29a130438b-2': 'ch01-v2-s9-p-1a948f1b4374-2',
    'ch01-v2-s9-p-9f29a130438b-3': 'ch01-v2-s9-p-1a948f1b4374-3',
    'ch01-v2-s9-p-9f29a130438b-4': 'ch01-v2-s9-p-1a948f1b4374-5',
    'ch01-v2-s9-p-ec6c168f4411': 'ch01-v2-s9-p-9f29a130438b-3',
    'ch01-v2-s9-p-ec6c168f4411-2': 'ch01-v2-s9-p-9f29a130438b-4',
    'ch02-v2-p-b43ae65302c8': 'ch02-v2-p-4804f7a88af8',
    'ch02-v2-s9-p-9bcc6a22e9bc': 'ch02-v2-s9-p-e931bf4ec92a',
    'ch02-v2-s9-p-df56926d5bfd': 'ch02-v2-s9-p-299fc0e6851f',
    'ch03-v2-p-c81cd1718618': 'ch03-v2-p-3ae3338685ca',
    'ch04-v2-p-2d9651d30fc0': 'ch04-v2-p-a821215de470',
    'ch04-v2-s1-p-a9323842bae1': 'ch04-v2-s1-p-fb61f58f48db',
    'ch04-v2-s1-p-ed735253f6f5': 'ch04-v2-s1-p-0070b5f55d01',
    'ch04-v2-s5-p-fb2e529c45b9': 'ch04-v2-s5-p-9b2a249a0e37',
    'ch04-v2-s7-p-74732ad17f1c': 'ch04-v2-s7-p-0a2cdc9e308f',
    'ch04-v2-s7-p-aa7b765cfedb': 'ch04-v2-s7-p-4514ed66d41a',
    'ch04-v2-s8-p-e03797856594': 'ch04-v2-s8-p-4b4328a4c5f9',
    'ch04-v2-s9-p-0a0081deb7bb': 'ch04-v2-s9-p-5a3849689f97',
    'ch04-v2-s9-p-d0d825aaac82': 'ch04-v2-s9-p-1175e669736a',
    'ch04-v2-s9-p-da6f3aa06a59': 'ch04-v2-s9-p-d894f4550f2d',
    'ch05-v2-p-5c042848756f': 'ch05-v2-p-acb15f123039',
    'ch05-v2-p-c1da9dfe3eed': 'ch05-v2-p-d1bb28d24bb6',
    'ch05-v2-p-dd4132432049': 'ch05-v2-p-76b6dbf87ecf',
    'ch05-v2-s1-p-11854af722b0': 'ch05-v2-s1-p-bb28cb8db8a3',
    'ch05-v2-s1-p-9705d9f7f0ea': 'ch05-v2-s1-p-de9d27affc22',
    'ch05-v2-s4-p-4b13acf57178': 'ch05-v2-s4-p-7bcff9facdd0',
    'ch05-v2-s7-p-896fae791608': 'ch05-v2-s7-p-5c3364a214db',
    'ch05-v2-s9-p-7d32a0aeab48': 'ch05-v2-s9-p-f0baeb02d9bb',
    'ch05-v2-s9-p-9a108ea15050': 'ch05-v2-s9-p-781c762f0dd6',
    'ch06-v2-p-e3fb3e7c81bd': 'ch06-v2-p-bf878f7448b0',
    'ch06-v2-s1-p-65e341865bcd': 'ch06-v2-s1-p-24e2fb54af07',
    'ch06-v2-s1-p-880c84f12ea0': 'ch06-v2-s1-p-645171e38a63',
    'ch06-v2-s1-p-bee8cd88cd39': 'ch06-v2-s1-p-ac0eec272d6a',
    'ch06-v2-s2-p-d63c637fe4a7': 'ch06-v2-s2-p-6018da13699b',
    'ch06-v2-s4-p-0dda7391be6a': 'ch06-v2-s4-p-306a691331ad',
    'ch06-v2-s4-p-cc290b4e99a9': 'ch06-v2-s4-p-b3aacd499590',
    'ch06-v2-s4-p-d2141470a6c4': 'ch06-v2-s4-p-e283dc0c63bb',
    'ch06-v2-s5-p-3ca77971e8ea': 'ch06-v2-s5-p-94b341efe852',
    'ch06-v2-s6-p-47951b606123': 'ch06-v2-s6-p-38d9c4c73f1f',
    'ch06-v2-s8-p-62c52bace02b': 'ch06-v2-s8-p-8c4db0295415',
    'ch07-v2-p-a842a6f6aa35': 'ch07-v2-s1-p-455387350ee8',
    'ch07-v2-s6-p-69e44ac43fc9': 'ch07-v2-s6-p-67cfadf2985c',
    'ch07-v2-s8-p-879f7c6faf8f': 'ch07-v2-s8-p-0fc1b8ca41f0',
    'ch08-v2-p-e26805084cfe': 'ch08-v2-s1-p-d6fcab6431ba',
    'ch08-v2-s2-p-2f939a5ed8f7': 'ch08-v2-s2-p-36d486a6b9b2',
    'ch08-v2-s2-p-af7861a86a46': 'ch08-v2-s2-p-22b2bc0f68b1',
    'ch08-v2-s7-p-37f161eb6f2d': 'ch08-v2-s7-p-5b47159dcc3b',
    'ch08-v2-s9-p-0ac6c13f99bf': 'ch08-v2-s9-p-d19c38d1600e',
    'ch09-v2-p-9ac36e80c60f': 'ch09-v2-s1-p-cf325c36bbce',
    'ch09-v2-s1-p-88380d81f600': 'ch09-v2-s1-p-4ed4145523fe',
    'ch03-v2-s7-p-2280845405e1': 'ch03-v2-s7-p-69231de0b439',
    'ch03-v2-s7-p-d750b5a584a4': 'ch03-v2-s7-p-da3e9b0b66b1',
    'ch06-v2-s1-p-3a42ed8c51ef': 'ch06-v2-s1-p-5ed26b1fce53',
    'ch07-v2-s7-p-d895ed3c5137': 'ch07-v2-s7-p-a377e41d11e0',
    'ch04-v2-s2-p-57a6e6ac4ec7': 'ch04-v2-s2-p-d6fe2857d6d1',
    'ch09-v2-s7-p-880b060b2c80': 'ch09-v2-s7-p-33d5cfed9199',
    'ch09-v2-s7-p-7790ade209ef': 'ch09-v2-s7-p-22b835d761b4',
    'ch09-v2-s7-p-e2f5edc5f6bb': 'ch09-v2-s7-p-24f164523f2c',
    'ch09-v2-s8-p-bcb240adf3ec': 'ch09-v2-s8-p-35e730248c53',
    'ch09-v2-s8-p-08a65d1f4feb': 'ch09-v2-s8-p-6903acc312fd',
    'ch09-v2-s7-p-dc07fb34e71b': 'ch09-v2-s7-p-6b72a4654a9e',
    'ch04-v2-s9-p-7927d54a2e4c': 'ch04-v2-s9-p-f8a3a50d7131',
    'ch05-v2-s10-p-f77e4b6bf952': 'ch05-v2-s10-p-e2b93a54d686',
    'ch09-v2-s2-p-ddced231de7d': 'ch09-v2-s2-p-e7e0caf019ee',
    'ch10-v2-s9-p-6f6939d18d03': 'ch10-v2-s9-p-05ec02e1f86f',
    'ch11-v2-s7-p-cc4c24994666': 'ch11-v2-s7-p-db8a5f980037',
    'ch09-v2-s7-p-e3e510001ec7': 'ch09-v2-s7-p-02c44709d674',
    'ch09-v2-s1-p-09a2a49d28d3': 'ch09-v2-s1-p-4ed4145523fe',
    'ch09-v2-s8-p-58aba55da555': 'ch09-v2-s8-p-ff9d6c0b350e',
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
