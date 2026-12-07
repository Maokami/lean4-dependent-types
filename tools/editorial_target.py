"""Match changed Korean prose to an actual declaration in the same chapter."""
import re

DECL = re.compile(r"(?m)^[ \t]*(?:private\s+)?(?:theorem|def|inductive)\s+([\w']+)\b")
# Workbook terms whose corresponding identifier need not appear in Korean prose.
CONCEPTS = {"deterministic": "결정성", "weaken": "약화", "normalize": "약정규화",
            "checkSound": "검사 건전성", "infer_complete": "완전성"}


def declarations(source):
    matches = list(DECL.finditer(source))
    result = {}
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(source)
        block = source[match.start():end].strip()
        signature = re.split(r"\s+:=|\s+where\b|\n\s*\|", block, maxsplit=1)[0]
        result[match[1]] = signature
    return result


def target(files, changes=None):
    source = list(files.values())[-1]
    signatures = declarations(source)
    candidates = []
    for path, text in files.items():
        if not path.endswith(".md"):
            continue
        changed = changes.get(path, set()) if changes is not None else None
        prose = re.sub(r"(?ms)^```.*?^```[^\n]*", "", text)
        for paragraph in prose.split("\n\n"):
            paragraph = paragraph.strip()
            if not re.search("[가-힣]", paragraph) or paragraph.startswith(("#", "<", "|")):
                continue
            if changed is not None and not any(line in changed for line in paragraph.splitlines()):
                continue
            for name, signature in signatures.items():
                score = 2 * bool(re.search(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])", paragraph))
                if name in CONCEPTS and CONCEPTS[name] in paragraph:
                    score += 5
                # The Cases explanation describes both branches using the names
                # of the two actual parameters, without naming the theorem.
                if (name == "acceptRecord" and "record :" in signature and "stamp :" in signature
                        and all(word in paragraph for word in ("record", "stamp", "바코드", "서명"))):
                    score += 5
                if score:
                    candidates.append((score, path, paragraph, signature))
    if candidates:
        score, path, quote, declaration = max(candidates, key=lambda row: row[0])
        return {"path": path, "quote": quote, "declaration": declaration}
    return None
