"""Publish DTBook's checked Lean 4 modules as grouped HTML pages alongside standalone sheets."""
from pathlib import Path

from lean_sources_ui import discover_lean_modules, write_grouped_lean_sources

ROOT = Path(__file__).resolve().parent
BOOK_TITLE = "Dependent Types by Construction"

MODULE_GROUPS = (
    (
        "part-1",
        "Part 1 · Execution and Types",
        "1부 · 실행과 타입",
        (
            (
                "Simple",
                1,
                "Ch. 1–3",
                "1–3장",
                "Simple language syntax, one-step evaluation, and typing",
                "1부 단순 언어 문법·한 걸음 의미론·단순 타입 규칙",
            ),
            (
                "SimpleMeta",
                2,
                "Ch. 2–3",
                "2–3장",
                "Renaming, weakening, and simultaneous substitution",
                "이름 바꾸기·약화·동시 치환 보존성",
            ),
            (
                "Ch02",
                2,
                "Ch. 2",
                "2장",
                "Values do not step and one-step determinism",
                "값의 정지와 한 걸음 결정성",
            ),
            (
                "Ch03",
                3,
                "Ch. 3",
                "3장",
                "Canonical forms, progress, preservation, and type safety",
                "정준형·진행·보존·타입 안전성",
            ),
        ),
    ),
    (
        "part-2",
        "Part 2 · Types That Depend on Values",
        "2부 · 값에 의존하는 타입",
        (
            (
                "Dep",
                4,
                "Ch. 4–9",
                "4–9장",
                "Dependent syntax, universes, conversion, and typing",
                "통합 의존 문법·우주·변환·의존 타입 규칙",
            ),
            (
                "DepMeta",
                4,
                "Ch. 4–9",
                "4–9장",
                "Renaming, substitution, and syntactic metatheory for Dep",
                "Dep의 이름 바꾸기·치환·구문 메타이론",
            ),
            (
                "Ch04",
                4,
                "Ch. 4",
                "4장",
                "Embedding the simple language into dependent types",
                "단순 언어의 의존 타입 매장",
            ),
            (
                "Ch05",
                5,
                "Ch. 5",
                "5장",
                "Dependent functions, counterexamples, and context order",
                "의존 함수·반례·문맥 순서",
            ),
            (
                "Ch06",
                6,
                "Ch. 6",
                "6장",
                "Dependent pairs and projection rules",
                "의존 쌍과 사영 규칙",
            ),
            (
                "Ch07",
                7,
                "Ch. 7",
                "7장",
                "Identity types, transport, and stuck-term examples",
                "동일성 타입·수송·막힌 항 반례",
            ),
        ),
    ),
    (
        "part-3",
        "Part 3 · A Type Checker",
        "3부 · 타입 검사기",
        (
            (
                "Ch08",
                8,
                "Ch. 8",
                "8장",
                "Bidirectional type checker, WHNF reduction, and certificates",
                "양방향 타입 검사기·약두 정규형·변환 증거",
            ),
            (
                "Ch09",
                9,
                "Ch. 9",
                "9장",
                "Soundness of synthesis, checking, and conversion comparison",
                "합성·검사·비교의 건전성 증명",
            ),
        ),
    ),
    (
        "part-4",
        "Part 4 · Induction and Safety",
        "4부 · 귀납과 안전성",
        (
            ("Ch10", 10, "Ch. 10", "10장", "Natural number elimination, tuples and induction",
             "자연수 제거·튜플·귀납"),
            ("Ch11Parallel", 11, "Ch. 11", "11장", "Parallel reduction and complete development", "병렬 환원과 완전 전개"),
            ("Ch11", 11, "Ch. 11", "11장", "Confluence and constructor separation", "합류성과 생성자 분리"),
            ("Ch11Safety", 11, "Ch. 11", "11장", "Progress, preservation, and checker safety", "진행·보존과 검사기 안전성"),
            ("Ch11Comparison", 11, "Ch. 11", "11장", "Normal forms and comparison mismatch", "정규형과 비교 불일치"),
        ),
    ),
)

# Proofs can be built and audited before their chapter appears in the book.
PUBLISHED_MODULES = frozenset(item[0] for *_, items in MODULE_GROUPS for item in items)


def write_lean_sources(site, root=None):
    """Render grouped lean/index.html and lean/<Module>.html while preserving sheet downloads."""
    book_dir = (Path(root) if root is not None else ROOT) / "DTBook"
    if not book_dir.is_dir():
        return set()
    modules, titles = discover_lean_modules(book_dir)
    modules = {name: source for name, source in modules.items() if name in PUBLISHED_MODULES}
    if not modules:
        return set()
    return write_grouped_lean_sources(
        site,
        modules,
        titles,
        book_title=BOOK_TITLE,
        module_groups=MODULE_GROUPS,
    )
