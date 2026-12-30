# PL 교재 구조 대조와 Verso 이전 판단

기준 판본

- 이 교재: `Maokami/lean4-dependent-types` main `424f4309` (비공개, mkdocs, Lean v4.36.0). 열린 PR #52·#53·#54는 보류 상태로 함께 대조한다.
- 참조 교재: `Maokami/programming-languages` 기본 브랜치 `curriculum-v1.2` (공개, Verso v4.35.0, GitHub Pages). 이하 "PL"이라고 쓴다.
  - 파일은 로컬 clone `f3edbf0`(#109)에서 읽었다.
  - 원격에만 있는 9커밋(#110 Template drift, #111 사이트 안 접수, #107, 현재 `2ae8cd28`)은 `gh`로 확인했다.
- 이 문서는 이전 판단의 근거만 정리한다. 이전 작업 자체는 다루지 않는다. 표의 경로는 PL 저장소 루트 기준이다.

## 1. 요약: #48–#54가 "이상해" 보인 이유

1. PL의 기능은 **Verso 원고 → Lean 정교화(elaboration) → HTML 후처리(Python) → 공개 Pages → 공개 Discussions·Issue → gh-aw 에이전트가 PR 작성**이라는 하나의 흐름에서 나온 것이다. #48–#54는 그 결과물의 겉모양만 mkdocs hook(`tools/review_index.py`, `tools/paragraphs.py`, PR #53의 `tools/editions.py`)으로 따로 만들었다. 기능마다 독립된 장치가 생겼고, 서로를 이어 주는 흐름은 없다.
2. **게시처가 없다.** 이 저장소는 비공개이고 Pages가 없다. README는 "외부 게시 워크플로는 없다"고 밝힌다. 과정표 상태는 비공개 artifact `private-workbook`을 내려받아야 볼 수 있다(`docs/curriculum.md` 마지막 문단). PL에서 이런 상태 표시는 공개 사이트에 함께 게시된다.
3. **독자 의견 경로가 반대다.** #51은 문단마다 비공개 저장소의 `issues/new` 링크를 단다. 협업자가 아니면 이 링크를 열 수 없다. 결정 이력은 사람이 이슈 댓글에 직접 적는다. PL은 작성 창(`verso/static/composer.js`)에서 공개 Discussions Q&A와 `textbook feedback` Issue를 만든다. 이후 처리는 Continuous reader feedback(gh-aw)이 제안 PR을 만들고, 결정은 `feedback/reviews/*.json`에 남겨 문단 옆에 다시 게시하는 흐름이다.
4. **"Continuous AI"의 실체가 다르다.** #52(와 main의 `pilot.yml`)는 hosted CPU 러너에서 `Qwen/Qwen2.5-1.5B-Instruct`를 transformers로 직접 실행한다. 결과는 `report.json` artifact로만 남긴다. 중복 억제는 이슈 #45 댓글 원장, artifact 이름, Codex 커넥터 댓글을 정규식으로 긁어 처리한다. PL은 `gh aw compile`로 만든 `.lock.yml`, Claude 엔진, safe-outputs(이슈·PR·댓글 상한), `review_capacity.py`의 일일 상한, `check_workflow_locks.py`의 잠금 검증을 쓴다. 공통점이 거의 없다.
5. **번역 모델이 다르다.** #53은 한국어 원문 문단의 sha256을 키로 장마다 영어 문단 **하나씩**을 JSON에 넣는다. 그리고 HTML의 문단 단위로 영어/한국어 토글을 끼운다. PL은 영어 정본 `PLBook/ChNN.lean`과 장 전체 번역 `PLBook/Translations/ChNN.lean`을 둔다. 번역 파일 머리에는 영어·용어 SHA-256 헤더가 있다. 두 판은 별도로 렌더되고, `korean_site.py`가 문단 수와 제목 수 일치를 검사해 같은 문단 주소를 공유한다. 판 전환은 장 제목 아래의 **English / 한국어** 하나뿐이다.
6. **브라우저 Lean이 다르다.** #54는 학습자 PC에서 Python 루프백 HTTP 서버(`tools/browser_lab.py`, 194줄)를 띄워 로컬 Lean을 실행한다. PL은 고정 리비전의 공개 실습 저장소 파일을 `live.lean-lang.org` iframe에 싣는다(`verso/static/workbook.js`). Codespaces 링크도 함께 둔다. 책 안의 Lean은 Verso 빌드(`lake build +PLBook`)가 정교화하며 검사한다.
7. **규모와 순서가 뒤집혔다.** 21개 장 본문은 모두 합쳐 866줄(장당 21–56줄)이다. 그런데 7개 PR이 용어 검사, 검토 커밋 추적, 문단 앵커 별칭, 일일 상한, 번역 대기열, 로컬 편집기를 연달아 쌓았다. PL은 장당 200–420줄의 원고를 먼저 쓰고 그 위에 자동화를 얹었다(§6의 커밋 순서 참고).

결론: #48–#51의 **의도**(용어 근거, 장별 검토, 문단 질문)는 PL에도 대응물이 있어 Verso 구조로 다시 만든다. #52–#54의 **구현**은 버린다. 이전은 PL 파일을 경로만 바꿔 복제하는 방식이 기본이다. 이 교재가 실제로 다른 곳(실습형 Lean 파일과 채점기, 비공개 저장소, 한국어 원고)만 맞춰 바꾼다.

## 2. 영역별 대조표

판정 기준: **가져온다**는 PL 파일과 동작을 경로·이름만 바꿔 복제한다. **맞춰 바꾼다**는 구조를 따르되 이 교재의 차이를 반영한다. **안 가져온다**는 이 교재에 해당하지 않는 구체적 이유가 있을 때만 쓴다.

### 2.1 구조와 빌드

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재(main + #52–#54)가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `verso/lakefile.toml`, `verso/lake-manifest.json`, `verso/lean-toolchain` | Lake 패키지 `plStudy`. `verso` `rev = "v4.35.0"`, 라이브러리 `PLBook`, 실행 파일 `textbook`(root `Main`)을 고정한다. | Lake 프로젝트가 없다. `lean` 단일 파일 실행과 `tools/prepare.py`가 선행 모듈을 임시로 컴파일한다. | 맞춰 바꾼다 | `verso/` 아래에 같은 구조를 만든다. 툴체인은 이 교재의 v4.36.0을 유지한다. Verso 태그 `v4.36.0`(`6674cf83`, `git ls-remote`로 확인)을 쓴다. 라이브러리 이름은 이하 `DTBook`로 쓴다(§7-8). |
| `verso/PLBook.lean` | 루트 `#doc (Manual)`이다. 서문, 읽는 법, `{include 1 PLBook.ChNN}` 38개, 카드 3개, 용어집을 둔다. | `mkdocs.yml` nav와 `docs/index.md`가 맡는다. | 가져온다 | 서문에 "읽는 법"(1–6장은 Lean 기초, 7–20장은 객체언어, 보충 실험)과 1장 진입 문장을 둔다. 장 21개 + 용어집 + (선택) 언어 카드를 include한다. |
| `verso/Main.lean`, `verso/MainKo.lean` | `manualMain`, `htmlDepth := 1`, `emitHtmlMulti`, `extraFiles static`, `reader.css/js` head. MainKo는 이전 한국어판 `PLBook.Korean`용이다. | 없음 | 가져온다(Main) / 맞춰 바꾼다(MainKo) | Main은 그대로 둔다. PL의 현행 한국어판은 MainKo가 아니라 `Translations/` + `korean_site.py`로 만든다. MainKo·`PLBook/Korean.lean`·`PLBook/Ko/`는 PL에서 "이전 판 자료"(`docs/korean-translation.ko.md` 1항)이므로 복제하지 않는다. |
| `verso/PLBook/ChNN.lean` (38개, 장당 약 200–420줄) | 장 원고다. 머리에 `tag := "chNN"`, `file := "chapter-NN"`, 절마다 `tag := "chNN-sK"`가 있다. 끝 네 절(Exercises, Reading for the Seminar, Solutions and Further Reading, Sources and Formalization)은 `number := false`다. | `docs/<slug>.md` 21개(장당 21–56줄), `docs/hints/*.md`, `docs/solutions/*.md`가 장마다 세 파일로 나뉜다. | 맞춰 바꾼다 | 장마다 `DTBook/ChNN.lean` 하나로 합친다. 힌트는 Exercises 안의 `:::disclosure`로, 풀이는 Solutions 절로 옮긴다. slug(`signals` 등)는 `file :=`에 남겨 기존 링크 대응표를 만든다. §5의 장 구성 패턴을 적용한다. |
| `verso/PLBook/Disclosure.lean` | `:::disclosure`(펼침 힌트)와 `::::proofExercise` 블록 확장. | 힌트가 별도 페이지다. | 가져온다 | 그대로 복제한다. |
| `verso/PLBook/IMP/*.lean` (Language, Arithmetic, Determinacy, Paths, Fold, Denotation, Correspondence, Equivalence, Hoare + LICENSE.md) | 장이 `import`하는 공유 Lean 개발이다. 빌드할 때 검사되고 `lean_sources.py`가 HTML로 게시한다. | 공유 정의가 `docs/solutions/*.lean`에 장별로 흩어져 있다. 의존은 `tools/prepare.py`의 `PREREQUISITES`로 이어 붙인다. | 맞춰 바꾼다(내용은 안 가져온다) | IMP는 PL 고유 내용이므로 복제하지 않는다. 대신 `docs/solutions/*.lean`을 `DTBook/Workbook/<Unit>.lean` 모듈로 옮기고 `PREREQUISITES`를 실제 `import`로 바꾼다. 장 원고가 이 모듈을 import하면 Verso 빌드가 풀이를 검사한다. |
| `verso/PLBook/LanguageCard.lean`, `MachineCard.lean`, `LambdaCard.lean` | 언어별 정의·규칙·출처를 한곳에 모은 참조 부록(A.x, C.x 번호). | 없음. `docs/curriculum.md`의 "공유할 정의 → 사용처" 열이 일부를 대신한다. | 맞춰 바꾼다 | IMP·스택 기계 카드는 해당하지 않는다. 7–20장의 객체언어(Bool 조건식 → de Bruijn Tm → HasType → System F → Π/우주 → 검사기)를 모은 **객체언어 카드**와 1–6장의 **Lean 기초 카드**(전술·명제 대응)를 만든다. |
| `verso/PLBook/Glossary.lean` (1447줄, 머리 행 포함 표 행 278개) | 부별 용어 표(영어·한국어·뜻·첫 사용 위치). 검사 표시 범례도 둔다. `translation.py`가 이 표를 파싱한다. | `docs/glossary.md`(24줄, 표 행 약 18개). 정의 위치 열이 **PL 사이트의 장**을 가리킨다. | 맞춰 바꾼다 | 이 교재의 장을 첫 사용 위치로 하는 자체 `Glossary.lean`을 만든다. 표 형식(`:::table +header`, 행 4칸)을 PL과 똑같이 맞춰 `translation.py`를 그대로 쓴다. |
| `verso/term-evidence.json` | 용어별 금지 변형(`forbidden`), 근거(`evidence`: source/locator/kind/url), `source_aliases`, `check_mentions`. | `docs/glossary.md`의 "피할 표기" 열과 `tools/check_terms.py`(#48)가 PL `2ae8cd28` 판의 근거를 링크로만 가리킨다. | 가져온다 | 같은 스키마로 이 교재의 파일을 만든다. 공통 용어(생성자, 귀납가정, 판단 등)는 PL 항목을 그대로 복사하고 근거 URL을 유지한다. |
| `verso/build_site.py` | `lake build +PLBook` → `lean --run Main.lean` → viewport 보정, marked 로컬화 → `update_pages` → `publish`(한국어) → `finish_chapters` → `write_lean_sources` → `release.json`과 `<meta name="book-source-commit">` → 원자적 교체. | `mkdocs build --strict` + hook 3개(#53 포함). | 가져온다 | 거의 그대로 복제한다. `--edition` 인자, 이전 출력 원자 교체, `release.json` 기록을 유지한다(§6의 #106 교훈). |
| `verso/editions.py` | 부(Part) 구분, 사이드바 `course_nav`, 이전/다음 버튼, 장 제목 `id` 부여, 현재 장 목차를 책 목차 앞에 배치, `address_passages` 호출. | mkdocs 기본 테마의 nav. #53의 `tools/editions.py`는 이름만 같고 하는 일(문단 토글)이 전혀 다르다. | 가져온다 | `PARTS`를 이 교재 묶음(1–6 Lean 기초, 7–12, 13–18, 19–20, 보충)으로 바꾼다. "Session" 표기는 "장"으로 바꾼다. |
| `verso/passages.py` | 렌더된 `<p>/<pre>`에 `chNN-sK-p-<hash>` 주소를 붙이고, 정의·정리 번호(`definition-1-4` 등) 별칭을 만든다. 공개된 1장 키를 보존한다(`CH01_PUBLISHED_KEYS`). | `tools/paragraphs.py`(#51)가 mkdocs treeprocessor에서 `p-<sha12>`를 만든다. 별칭은 `tools/paragraph_aliases.json`에 둔다. | 가져온다 | PL 것으로 교체한다. 기존 별칭 1건(`solutions/signals`)은 장 통합 후 주소가 모두 바뀌므로 이전 대응표 하나로 처리한다. |
| `verso/lean_sources.py` | 검사된 Lean 모듈을 `lean/<Module>.html`로 게시한다. 선언에 앵커를 단다(Sources 절의 "Checked in Lean" 링크 대상). | 풀이 `.lean`을 mkdocs가 원문 파일로 복사한다. | 가져온다 | 대상 폴더를 `DTBook/Workbook`으로 바꾼다. 시작 파일(구멍 있음)도 별도 목록으로 게시한다. |
| `verso/print_book.py` | Playwright로 장별 handout과 북마크 PDF를 만든다(uv script, Chrome 필요). | 없음 | 가져온다(선택) | 세미나에서 인쇄본을 쓰면 복제한다. 우선순위는 낮다. |
| `curriculum.typ`, `style.typ` | `docs/curriculum.ko.md` §4 회차표를 Typst로 1쪽 회차표 PDF로 만든다. | 없음 | 맞춰 바꾼다(선택) | 과정표 PDF가 필요할 때만 쓴다. 표 파싱 기준(`## 4. 회차표`)을 이 교재 과정표에 맞춘다. |
| `verso/README.md`, `verso/chapter-review.ko.md` | 빌드 명령(`lake build +PLBook.Ch03`, `build_site.py --edition en`)과 장별 검토 기준(새 용어 가리고 읽기 등). | README의 mkdocs 명령 | 가져온다 | 검토 기준 5줄은 그대로 쓸 수 있다. |
| `verso/static/slides/**` (reveal.js, KaTeX, s1) | PL 세미나 1회 발표 슬라이드. | 없음 | 안 가져온다 | PL 1회 발표 전용 자산이다. 이 교재에 발표 자료가 생기면 그때 따로 판단한다. |
| `verso/PLBook/Translations/home.html` | 한국어판 첫 화면 템플릿. | 없음 | 가져온다 | 문구만 바꾼다. |

### 2.2 판본과 번역

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| 영어 정본 원칙(`AGENTS.md` 1항, 커밋 `e5a8e87` "Make English the source edition") | 영어가 정본이고 한국어는 번역이다. 수정은 영어 먼저, 한국어는 같은 PR이나 번역 PR에서 따라간다. | 한국어가 원문이다. #53은 한국어를 정본으로 두고 영어 문단 21개만 추가한다. | 맞춰 바꾼다(소유자 결정 필요) | §7 결정 1. PL을 그대로 따르면 21장을 먼저 영어 정본으로 다시 써야 한다. 한국어 정본을 유지하면 아래 도구의 방향(EN→KO)을 뒤집어야 한다. |
| `verso/PLBook/Translations/ChNN.lean` | 장 전체 번역이다. 머리 두 줄 `-- English SHA-256:`과 `-- Terminology SHA-256:`이 원문·용어의 지문이다. Lean import, 태그, 수식, 외부 링크는 원문과 같다. | `translations/<slug>.json`(#53)에 문단 sha256, 영어 한 문단, `terms_sha256`이 있다. | 가져온다 | 같은 헤더 형식을 쓴다. 번역 단위는 장 전체다. 문단 단위 JSON은 버린다. |
| `verso/translation.py` (206줄) | 용어집 파싱, 관련 용어 추출, `stamps`, 장 상태(`missing`/`current`/`stale`), `--chapter NN`(헤더 갱신), `--check NN`. | 없음(#53 `editions.py`의 `terms_for`가 비슷한 일을 HTML 단계에서 한다). | 가져온다 | `BOOK`/`KOREAN` 경로만 바꾼다. |
| `verso/korean_site.py` (184줄) | 번역 장을 영어 페이지 틀에 넣는다. `<p>/<pre>` 개수·종류와 제목 수를 맞춰 같은 문단 주소를 쓴다. 한국어 검색 폼, `ko/` 링크 재작성, 장 제목 아래 **English / 한국어** 전환, 번역 대기 페이지를 처리한다. | #53이 문단마다 "English"/"한국어" 링크와 `edition-<hash>` 앵커를 단다. | 가져온다 | 그대로 복제한다. 정렬이 실패하면 빌드를 실패시키는 성질을 유지한다(문단 대응이 깨진 번역은 게시하지 않는다). |
| `verso/check_translation.py` | 이전 판 `Ko/`의 구조 지문과 금지 표기를 검사한다. | 없음 | 안 가져온다 | PL의 `Ko/` 보관본 전용 검사다. 이 교재에는 보관할 이전 번역판이 없다. 현행 번역 검사는 `translation.py --check`가 맡는다. |
| `verso/static/korean-search.js` | Verso 전문 검색 색인은 영어만 다루므로 한국어판에 별도 검색을 붙인다. | mkdocs 기본 검색(한국어 토큰화 약함). | 가져온다 | 그대로 쓴다. |
| `docs/korean-translation.ko.md` | 번역 출판 절차: 대기열 선택, 봇 PR, 사람 승인, 병합, Pages 게시. | 없음(#53 README 문단) | 가져온다 | 경로와 장 수(38→21)만 바꾼다. |
| `.github/workflows/korean-translation.md` / `.lock.yml` | Continuous Korean translation(§3). | 없음 | 가져온다 | §3. |
| `.github/workflows/translation-review.yml`, `translation-merge.yml`, `scripts/translation_intake.py`, `scripts/merge_translation.py` | 번역 PR 검토 요청과 승인된 head의 병합. | #53에 같은 이름의 `translation-merge.yml`과 `tools/merge_translation.py`(57줄)가 있다. `workflow_dispatch` 수동 병합, `translations/*.json` 전용 PR만 허용한다. | 가져온다 | PL 판(93줄, 509줄 intake, 테스트 6종)으로 교체한다. #53판은 테스트가 없고 번역 단위도 다르다. |

### 2.3 연습문제, 풀이, 채점

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| 장 끝 `# Exercises` (번호 `NN.k`, `::::proofExercise` + `:::disclosure` "Proof outline") | 종이 증명 문제와 펼침 힌트. | `## 독립 실습`의 번호 단계와 `docs/hints/<slug>.md` | 맞춰 바꾼다 | 독립 실습 단계를 `NN.k` 문제로 바꾸고 힌트를 disclosure로 옮긴다. 이 교재의 핵심은 Lean 실습이므로 각 문제에 "시작 파일 · 검사 이름 · 채점 명령"을 붙인다. |
| `# Solutions and Further Reading` | 문제별 해설과 더 읽을거리. | `docs/solutions/<slug>.md` + `docs/solutions/<Unit>.lean` | 맞춰 바꾼다 | 해설 문단은 이 절로, Lean 답안은 모듈로 옮긴다. `study.py`가 이 절을 접힘으로 처리하므로 답이 먼저 보이지 않는다. |
| `# Sources and Formalization` + 용어집의 검사 표시 범례(Checked in Lean, Paper proof only 등) | 결과 번호마다 출처와 검증 상태를 적고, Lean 선언에 링크한다. | 본문 첫 문단에 출처가 섞여 있다(예: `docs/signals.md:9`, `docs/soundness.md:5`). 원서 판권 메모는 `docs/sources.md`와 `docs/curriculum.md`에 흩어져 있다. | 가져온다 | 원서 절 번호(P/T/N)와 이용 조건은 장 끝 Sources로 옮기고, 본문 도입은 문제 제기에 집중시킨다. |
| `verso/study.py`의 `practice()` + `verso/static/workbook.js` | 1–3회에만 "Lean workbook" 상자를 둔다. 공개 저장소 `Maokami/pl-semantics-labs`의 고정 리비전에서 파일을 받아 `live.lean-lang.org/#project=lean-v4.35.0` iframe에 싣는다. Codespaces 링크도 있다. | 시작 파일을 복사해 로컬에서 `lean` + `tools/grade.py`를 실행한다. #54는 로컬 루프백 서버 편집기를 쓴다. | 맞춰 바꾼다 | 장마다 실습 상자를 둔다(시작 파일 링크, 채점 명령). live.lean-lang.org 연동은 **저장소가 공개일 때만** 가능하다. raw 파일을 비인증으로 받아야 하기 때문이다. 해당 프로젝트에 `lean-v4.36.0`이 있는지는 확인하지 못했다. 7장 이후는 다중 모듈이라 iframe 대상이 아니다. PL처럼 "자족 장에만 편집기"를 적용한다. |
| (PL에 없음) `tools/grade.py`, `tools/check.py`, `tools/prepare.py`, `tools/checkpoints/*.lean`, `tools/checkpoint_tests`, `tools/Audit.lean`, `tools/DeclarationAudit.lean` | — | 공개 계약 채점(`CONTRACTS`), sorry·추가 공리 거부, 시작 파일 미통과·풀이 통과·반례 진단 검사, 확인 문제 체크포인트. | 유지(이 교재 고유) | PL은 종이 증명 중심이라 학습자 Lean 채점기가 없다. 이 교재의 핵심 자산이므로 그대로 유지한다. 경로만 Verso 배치(`DTBook/Workbook`, `start/`)에 맞춘다. `scripts/verify.sh`에서 호출한다. |
| `docs/start/*.lean` | — (PL은 별도 저장소 `pl-semantics-labs`에 학습지를 둔다) | 구멍 있는 시작 파일 21개 | 유지 | 시작 파일은 일부러 실패하므로 Verso 빌드에 import할 수 없다. `start/` 디렉터리로 두고 `tools/check.py`가 "미완성 거절"을 검사한다. 별도 저장소로 분리할지는 §7 결정 5. |

### 2.4 장 집필 방식

자세한 내용은 §5에 정리했다.

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| 장 도입 1–3문단(예: `Ch01.lean:12-14`, `Ch10.lean:12`, `Ch20.lean:11`, `Ch22.lean:11`) | 구체적인 식·프로그램을 손으로 계산해 보이고, 앞 장에서 무엇을 이어받는지, 이 장이 무엇을 정의하고 증명하는지 문장으로 밝힌다. | "**시작 파일을 열기 전에** … [학습 이슈]에 예측과 근거를 한 줄 적은 뒤"로 시작한다(1–20장 20개 파일). 비유(소포·표시판)와 원서 절 번호가 바로 이어진다. | 맞춰 바꾼다 | §5 패턴. |
| 정의·정리 번호(Definition 10.1 등)와 `chNN-sK` 절 태그 | 번호로 서로 참조하고 Sources에서 대응시킨다. | 번호가 없다. 선언 이름(`deterministic`)으로 참조한다. | 가져온다 | 선언 이름은 유지하되 "정리 7.1 (`deterministic`)"처럼 함께 쓴다. |
| `# Reading for the Seminar` (Definitions 10분 · Joint proof 30분 · Proof review 20분 · Facilitator's hint) | 한 시간 세미나 진행표. `study.py`가 접힘 패널로 렌더한다. | 장별 비공개 "학습 기록" 이슈(#1–#38)에 예측을 적는다. | 맞춰 바꾼다(결정 필요) | 이 교재를 세미나로 운영하면 가져온다. 개인 학습용이면 "확인 문제 채점과 복기"를 이 절 이름으로 바꾸고 짧게 유지한다. §7 결정 6. |
| `docs/curriculum.ko.md`(212줄), `docs/imp-alignment.ko.md` | 확정 커리큘럼(조건, 회차표, 원전)과 IMP 정의의 원전 대조. | `docs/curriculum.md`(59줄 + #50 hook 표), `docs/sources.md` | 맞춰 바꾼다 | 과정표는 저장소 문서 `docs/curriculum.ko.md`로 옮긴다(책 안에는 서문과 부 소개만). `imp-alignment`에 해당하는 것은 "객체언어 정의의 원전 대조(P/T/N)"다. |

### 2.5 용어

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `Glossary.lean` + `term-evidence.json` + `translation.py`의 용어 지문 | 공개 용어집이 표기를 정하고, 금지 변형과 근거를 json에 둔다. 용어가 바뀌면 해당 용어를 쓰는 장의 번역이 `stale`이 된다. | #48: `check_terms.py`가 Markdown → HTML → 정규식으로 한국어 조사까지 고려해 금지어를 찾는다. 예외 규칙(`판정식`)이 코드에 박혀 있다. #50: 용어집 표 행이 바뀌면 그 용어를 쓴 장을 "갱신 필요"로 표시한다. | 맞춰 바꾼다 | 용어 변경의 영향은 PL처럼 **번역 지문**으로 추적한다(`stale`). 한국어 금지 표기 검사는 PL `translation.py`의 `forbidden`·`check_mentions` 검사를 쓴다. #48의 조사 정규식 같은 특수 처리는 실제 오검출 사례가 생길 때만 추가한다. |

### 2.6 독자 의견

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `verso/static/composer.js` / `composer.css` (153줄) | 문단을 선택하면 작성 창(dialog)이 열린다. 절 선택, 인용, 제목 120자, 수식 삽입·미리보기, 긴 초안 복사를 지원한다. 질문은 `/discussions/new?category=q-a`, 정정은 `/issues/new?template=correction.md`로 보낸다. | #51: 문단마다 "질문/정정/처리 이력" 링크가 비공개 `issues/new?title=[원고 질문] slug#p-…`로 간다. | 가져온다 | 그대로 쓴다. 단, 비공개 저장소에서는 협업자만 쓸 수 있다(§7 결정 2). Discussions 활성화가 필요하다(현재 `hasDiscussionsEnabled=false`). |
| `verso/static/study.js`, `study-math.js`, `study-threads.json`, `verso/study.py` | 장 끝 "Reader questions and discussion" 패널(공개 Discussions 스레드 읽기·답글), 세미나 자료, 연습·해답 disclosure, 학습 상자. | 장별 학습 이슈 링크만 있다. | 가져온다 | `study-threads.json`은 장별 Discussion 번호 대응표다. 이 교재의 Discussions를 새로 만들어 채운다. |
| `verso/static/reader.js` / `reader.css` | `file:` 링크 보정, 모바일 목차 접근성, 문단 링크 복사, 저장한 문단 등. | mkdocs 기본 | 가져온다 | 그대로 쓴다. |
| `.github/ISSUE_TEMPLATE/correction.md` | `textbook feedback` 라벨을 붙이는 정정 양식(Session, 링크·리비전, 현재 문구, 제안). | 템플릿 v0.3.0 `static-pages` 프로필의 149바이트 양식 | 가져온다 | 템플릿 프로필을 `verso-translated`로 바꾸면 이 양식이 생성된다(§2.11). |
| `feedback/reviews/*.json` (8건) + `verso/review_index.py` | 결정 기록(`key`, `source_url`, `disposition` change/no-change/needs-discussion, `reason_ko`, `target`, `sections`, `validation`, `previous_anchors`). 문단 옆 "Published correction / Reviewed · no change"로 게시한다. | #51: 이슈 댓글에 사람이 "수정/유지/추가 논의"를 적는다. #50: `tools/chapter_reviews.json`에 장별 검토 커밋을 적는다. | 가져온다 | 결정을 저장소 파일로 남기고 빌드가 검증·게시한다(대상 앵커가 없으면 빌드 실패). `chapter_reviews.json`의 "장 검토 커밋"은 PL에 대응물이 없다. 장 단위 검토는 PR 리뷰와 `Translations` 지문으로 대체한다. |
| `feedback/submissions/chapter01-review.ko.md`, `scripts/approved_feedback.py`, `scripts/publish_approved_feedback.py`, `.github/workflows/publish-chapter01-feedback.yml` | PL 1장 검토문 한 건을 Discussion #1에 고정 게시한 일회성 경로. | 없음 | 안 가져온다 | PL 1장의 특정 검토문(고정 SHA)만 게시하는 일회성 장치다. 일반 흐름은 reader-feedback이 맡는다. |
| `reader-intake/worker.mjs`, `wrangler.toml`, `docs/reader-intake.ko.md`, `tests/reader-intake.test.mjs` (#111, 원격) | GitHub로 이동하지 않고 작성 창에서 바로 `textbook feedback` Issue를 등록한다. Cloudflare Worker, Turnstile, Issues 전용 App, SQLite Durable Object로 중복 없이 처리하고, 응답이 유실되면 같은 요청 ID로 재확인한다. Pages 변수 `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY`가 있을 때만 켜진다. | 없음 | 맞춰 바꾼다(결정 9) | 외부 계정(Cloudflare)과 별도 App이 필요하다. PL에서도 실제 공개 전환은 PR 시점에 확인되지 않았다. |
| `docs/reader-guide.ko.md`, `docs/feedback-maintenance.ko.md`, `docs/review-recovery.ko.md` | 독자 이용 안내, 관리자 처리 절차(Merge/Comment and close, CODEOWNERS 승인), 모델·Actions가 멈췄을 때 수동 절차(`reader_feedback.py --queue`). | `docs/index.md`의 "문단에서 질문하거나 정정을 요청할 때" 한 절 | 가져온다 | 저장소 이름, 기본 브랜치, 장 수만 바꾼다. |

### 2.7 검토·학습 링크·문단 검사

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `verso/check_study.py` (148줄) | 빌드된 장 HTML에서 문단 주소, 학습 패널(`aside data-session`), 스크립트, 링크가 렌더된 장과 일치하는지 검사한다. 번역 상태도 함께 본다. | `tools/check_links.py`(45줄, 내부 링크·앵커), `tools/check_course_table.py`(과정표 20행) | 가져온다 | `check_links.py`의 역할을 흡수한다. `check_course_table.py`는 #50 표가 사라지면 함께 지운다. |
| `scripts/check_reader_browser.py` + `tests/reader-smoke.js` | Chrome에서 빌드된 장을 열어 DOM 회귀(작성 창, 판 전환, 접힘)를 검사한다. 외부 요청은 차단한다. | 없음 | 가져온다 | 그대로 쓴다. |
| `tools/review_index.py`(#50), `tools/chapter_reviews.json`, `tools/check_course_table.py` | — | 장별 "검토 커밋"과 현재 파일·용어집을 `git show`로 비교해 과정표에 "갱신 필요"를 표시한다. 얕은 checkout에서는 결과가 달라진다. | 버린다 | §4. |
| `tools/paragraphs.py`(#51), `tools/paragraph_aliases.json`, `docs/feedback.css` | — | mkdocs 문단 앵커와 비공개 이슈 링크 | 버린다 | `passages.py` + `review_index.py`(PL) + `previous_anchors`로 대체한다. |

### 2.8 CI

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `scripts/verify.sh` | 단위 테스트 → `check_translation.py` → `translation.py` → JS 6종 `node --check` → `check_workflow_locks.py` → (`--automation-only`가 아니면) `build_site.py` → `check_study.py`. | README에 명령 5개가 나열되고, `check.yml`이 직접 실행한다. | 가져온다 | 이 교재의 `tools/check.py`(채점 회귀)와 `grade.py` 계약 검사를 `build_site.py` 앞에 추가한다. |
| `.github/workflows/feedback-tests.yml` (job 이름 `Textbook verification`) | PR·push마다 범위(book/automation)를 판정한다. `leanprover/lean-action`, `gh extension install github/gh-aw --pin v1.2.2`, verify.sh를 실행한다. 미리보기 artifact도 만든다. | `.github/workflows/check.yml`(Workbook checks): elan 직접 설치, `check.py`, 단위 테스트, `check_terms.py`, mkdocs strict, 링크·과정표·템플릿 드리프트, `private-workbook` artifact | 맞춰 바꾼다 | PL 파일을 기반으로 한다. job 이름 `Textbook verification`을 유지해야 PL 스크립트(병합 게이트, 상태판)가 그대로 동작한다. `check_template_drift.py --strict` 단계는 이 교재 것을 유지한다. |
| `.github/workflows/template-drift.yml` (#110, 원격) | PR·push마다 `python3 -IB .github/check_template_drift.py --strict`를 실행한다. 비필수 체크 `Template drift`. | `check.yml`의 마지막 단계에 섞여 있다. | 가져온다 | 별도 체크로 분리한다. 템플릿 차이가 교재 검증 실패로 보이지 않게 한다. |
| (PL에 없음) `.github/workflows/pilot.yml` | — | 주 1회(`37 1 * * 1`) Qwen 1.5B CPU 검토. #52가 확장한다. | 버린다 | §4. |

### 2.9 배포

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `.github/workflows/pages.yml` (Publish textbook) | 기본 브랜치에 `feedback/reviews/**`, `verso/**`가 push되면 빌드 → `check_study.py` → `upload-pages-artifact` → `deploy-pages`(environment `github-pages`) → **게시된 `release.json`의 `source_commit`이 push SHA와 같은지 최대 36회 확인**한다. | 게시하지 않는다. `private-workbook` artifact(7일 보존)만 남는다. | 가져온다(조건부) | 공개 저장소이거나 비공개 Pages를 지원하는 요금제여야 한다(§7 결정 2). 게시 확인 단계는 #106의 교훈이다. |
| `verso/build_site.py`의 `release.json` / `book-source-commit` 메타 | 게시본이 어느 커밋인지 독자 의견과 상태판이 확인한다. | `tools/paragraphs.py`가 `git branch -r --contains`로 "원격에 있는 커밋인지" 판단해 버튼을 숨긴다. | 가져온다 | — |

### 2.10 Continuous AI와 운영 워크플로(워크플로마다 한 행)

세부 사양은 §3에 정리했다.

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `reader-feedback.md` / `.lock.yml` (Continuous reader feedback) | `textbook feedback` Issue·Q&A 댓글을 읽고, 원고 수정 PR(`[Reader feedback]`, 라벨 `reader proposal`)을 만든다. 사람이 병합한다. | 없음. #51은 사람이 이슈에 직접 기록한다. | 가져온다 | §3. 경로 `verso/PLBook/ChNN.lean` → `verso/DTBook/ChNN.lean`. 이 교재에서는 Lean 실습 파일(`Workbook/`, `start/`)도 수정 범위에 넣고 `verify.sh` 통과를 요구한다. |
| `reader-feedback-followup.yml` | 제안 PR의 병합·닫힘·게시를 원래 Issue/Discussion에 알리고, 게시 후 Issue를 닫는다. | 없음 | 가져온다 | §3. |
| `reader-correction.md` / `.lock.yml` (Reader correction review) | 수동 실행. `textbook feedback` Issue 하나에 응답 초안을 Haiku로 준비한다(읽기 전용). | 없음 | 가져온다 | §3. |
| `korean-translation.md` / `.lock.yml` (Continuous Korean translation) | 영어 장·용어 변경 시 한 장씩 번역 PR을 만든다. | #53은 수동 JSON 편집 | 가져온다(결정 1에 따라 방향 조정) | §3. |
| `translation-review.yml` | 번역 PR의 검토 상태와 대기열을 관리한다. | 없음 | 가져온다 | §3. |
| `translation-merge.yml` | 사람이 현재 head를 승인하고 검증이 통과하면 번역 PR을 병합한다. | #53의 수동 dispatch판 | 가져온다(PL판으로 교체) | §3. |
| `pr-revision.md` / `.lock.yml` (Continuous PR revision) | 관리자가 `/revise` 댓글을 달면 AI PR에 수정 커밋을 추가한다. | 없음 | 가져온다 | §3. |
| `maintenance-triage.md` / `.lock.yml` (Continuous issue and PR triage) | 현황 Issue(#27)에 다음 행동, 중복·종료 후보를 추천한다. 닫거나 병합하지는 않는다. | 없음 | 가져온다 | §3. |
| `maintenance-status.yml` (Refresh repository status) | AI 없이 현황 댓글 하나를 매시간 갱신한다. | 없음 | 가져온다 | §3. |
| `maintenance-dispatch.yml`, `maintenance-publication.yml` | triage 실행 요청 전달과 게시 결과 반영. | 없음 | 가져온다 | §3. |
| `seminar-brief.md` / `.lock.yml` (Seminar reading brief) | 목요일 09:13 KST, 장 원고와 열린 질문으로 발표 주제 최대 3개를 `seminar agenda` Issue로 만든다. | 없음 | 가져온다(결정 6에 따라) | 세미나를 운영하면 가져온다. 개인 학습용이면 끈다. |
| `publish-chapter01-feedback.yml` | PL 1장 검토문 일회 게시 | 없음 | 안 가져온다 | PL 1장 전용 일회성 작업이다. |
| `.github/aw/actions-lock.json` | gh-aw가 쓰는 액션의 SHA 고정 | 없음 | 가져온다 | `gh aw compile`이 생성한다. 수동 편집하지 않는다. |

### 2.11 저장소 관리(AGENTS, CODEOWNERS, 템플릿)

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `AGENTS.md` | 영어 정본 보존, 사람의 PR 검토 원칙, 작업마다 한국어로 단계·검증·다음 자동화·남은 사용자 행동 보고, 로컬 검사·CI·병합·Pages 게시 구분, `Translations/Ch*.lean`·CODEOWNERS 변경에 `@Maokami` 승인 필요. | 없음 | 가져온다 | 경로만 바꾼다. "Pages 게시"는 결정 2에 따라 "게시"로 일반화한다. |
| `.github/CODEOWNERS` | `/verso/PLBook/Translations/Ch*.lean @Maokami`, `/.github/CODEOWNERS @Maokami` | 템플릿 v0.3.0 static-pages판(52바이트) | 가져온다 | 템플릿 `verso-translated` 프로필이 생성한다. 번역 경로가 바뀌므로 템플릿 답에 `lean_module`을 넣는다. |
| `.github/pull_request_template.md` | 출처 링크, `Closes`/`Refs` 규칙, `<!-- reader-closes:managed -->` 표지, `close after publication` 라벨, 검증 기록. | 159바이트 static-pages판 | 가져온다 | 템플릿 프로필 전환으로 생성한다. |
| `.github/book.json`, `.github/template-manifest.json`, `.github/check_template_drift.py`, `.copier-answers.yml` | `Maokami/textbook-template` v0.1.0, `profile: verso-translated`, `chapter_count: 38`, `lean_module: PLBook`, `default_branch: curriculum-v1.2`. 관리 파일 6개의 SHA-256을 봉인하고 드리프트를 검사한다. | 같은 템플릿 **v0.3.0**의 `static-pages` 프로필이다(`chapter_count`·`lean_module` 없음). | 맞춰 바꾼다 | 이전 PR에서 `copier update`로 `profile: verso-translated`, `chapter_count: 21`, `lean_module: <이름>`을 지정한다. v0.3.0에도 `verso-translated` 분기가 있음을 템플릿 트리에서 확인했다. PL은 v0.1.0이라 버전은 이 교재가 더 새롭다. |
| `.gitattributes`, `.gitignore` | 줄 끝·빌드 산출물(`verso/.lake`, `site/`) 제외 | — | 가져온다 | — |

### 2.12 scripts/ (스크립트마다 한 행)

| PL 항목(경로) | PL에서 하는 일 | 현재 이 교재가 어떻게 다른가 | 판정 | 이유·적용 방법 |
|---|---|---|---|---|
| `scripts/verify.sh` | 전체 검증 진입점(§2.8) | 없음 | 가져온다 | 채점 회귀를 추가한다. |
| `scripts/check_workflow_locks.py` (34줄) | gh-aw 원본을 격리된 곳에서 다시 컴파일해 커밋된 `.lock.yml`·`actions-lock.json`과 비교한다. | 없음 | 가져온다 | §3.4. |
| `scripts/reader_feedback.py` (256줄) | 독자 의견 대기열의 결정적·페이지네이션 접수. 독자 글은 데이터로만 다룬다. `--queue`로 수동 확인한다. | 없음 | 가져온다 | §3. |
| `scripts/feedback_actions.py` (392줄) | 신뢰된 base에서 제안 PR 알림과 검사를 처리한다. PR 코드는 실행하지 않는다. | 없음 | 가져온다 | §3. |
| `scripts/review_capacity.py` (245줄) | 과금 에이전트를 시작하기 전에 자동/수동 검토를 고른다(UTC 일일 상한). | #52의 `editorial_intake.py`가 "UTC 하루 2회"를 Actions 실행 수로 센다. | 가져온다 | §3. |
| `scripts/automation_reconcile.py` (297줄) | 누락된 워크플로 전이를 신뢰 가능한 저장소 상태에서 복구한다. | 없음 | 가져온다 | §3. |
| `scripts/maintenance_intake.py` (150줄) | 읽기 전용 대기열 스냅숏. PR을 checkout하지 않는다. | 없음 | 가져온다 | §3. |
| `scripts/maintenance_status.py` (243줄) | AI 키 없이 사실 현황 댓글 하나를 유지한다. | 없음 | 가져온다 | §3. |
| `scripts/pr_revision.py` (96줄) | 소유자의 명시적 보완 요청만 같은 저장소 AI PR에 받아들인다. | 없음 | 가져온다 | §3. |
| `scripts/translation_intake.py` (509줄) | 열린 사람·에이전트 번역 제안을 통틀어 최대 한 장을 선택한다. | 없음 | 가져온다 | §3. |
| `scripts/merge_translation.py` (93줄) | 검증되고 관리자가 승인한 AI 번역 장을 검토한 커밋에서 병합한다. | #53 `tools/merge_translation.py`(57줄) | 가져온다 | PL판으로 교체한다. |
| `scripts/check_reader_browser.py` (65줄) | 러너의 Chrome에서 장 DOM 회귀 검사 | 없음 | 가져온다 | — |
| `scripts/approved_feedback.py` (22줄) | PL 1장 승인 검토문 하나만 인식한다. | 없음 | 안 가져온다 | PL 1장 일회 게시 전용이다. |
| `scripts/publish_approved_feedback.py` (56줄) | 고정 승인문을 Discussion #1에 게시한다. | 없음 | 안 가져온다 | 위와 같다. |

### 2.13 tests/ (모두 가져온다)

`tests/`의 Python 단위 테스트 18개와 `reader-smoke.js`는 위 스크립트의 계약을 고정한다. 스크립트를 가져오면 테스트도 함께 가져와 경로와 장 수만 바꾼다. `tests/fixtures/*.json`(PR #70·#85 스냅숏 등)은 PL 저장소의 실제 이벤트를 기록한 것이다. 형식은 유지하되 저장소 이름과 번호는 합성 값으로 바꾼다. 테스트별 대상은 다음과 같다.

| 테스트 | 대상 | 판정 |
|---|---|---|
| `test_approved_feedback.py` | `approved_feedback.py` | 안 가져온다(대상 스크립트 제외) |
| `test_automation_reconcile.py` | `automation_reconcile.py` | 가져온다 |
| `test_build_site.py` | `build_site.py`, `release.json`, 메타 | 가져온다 |
| `test_closed_translation_decisions.py` | 닫힌 번역 PR의 소유자 결정 복구(#97) | 가져온다 |
| `test_feedback_closing.py` | 게시 후 Issue 닫기, `reader-closes:managed` | 가져온다 |
| `test_feedback_events.py` | 독자 의견 이벤트 필터(봇·무관 라벨 제외) | 가져온다 |
| `test_maintenance_intake.py`, `test_maintenance_status.py` | 현황 스냅숏·댓글 | 가져온다 |
| `test_pr_revision.py` | `/revise` 허용 조건 | 가져온다 |
| `test_reader_feedback.py` | 대기열 접수 | 가져온다 |
| `test_review_recovery.py` | 상한·수동 복구 시나리오 | 가져온다 |
| `test_translation_history.py`, `test_translation_merge.py`, `test_translation_squash.py`, `test_translation.py`, `test_translation_queue.py` | 번역 지문, 병합 게이트, squash 트리 비교, 대기열 | 가져온다 |
| `test_triage_capacity.py` | triage 일일 상한(#101) | 가져온다 |
| `test_workflow_recovery.py` | Actions·Python 경계의 복구 계약 | 가져온다 |
| `reader-smoke.js` | 브라우저 DOM 회귀 | 가져온다 |

이 교재 고유의 `tools/test_check_terms.py`, `test_paragraphs.py`, `test_review_index.py`는 대상 도구와 함께 삭제한다. 채점기 회귀는 `tools/check.py`에 이미 있다.

## 3. Continuous AI 상세

근거: 로컬 clone(`f3edbf0`)의 `.github/workflows/*.md`·`.lock.yml`, `scripts/*.py`, `docs/*.ko.md`. 원격 기본 브랜치에만 있는 #110·#111은 `gh`로 읽었다.

### 3.1 여섯 gh-aw 워크플로의 공통 구조

- **컴파일러와 lock**: 모든 `.lock.yml`의 1행에 `# gh-aw-metadata: {"schema_version":"v4","frontmatter_hash":…,"body_hash":…,"compiler_version":"v1.2.2","strict":true,"agent_id":"claude",…,"engine_versions":{"claude":"2.1.317"}}`가 있다. 2행 `# gh-aw-manifest:`에는 사용하는 secret, 고정 액션, 컨테이너 digest, MCP 도구 허용 목록, `"threat_detection":{"mode":"enabled"}`가 있다. 본문은 "DO NOT EDIT … run: gh aw compile"로 시작한다.
- **엔진**: frontmatter는 `engine: {id: claude, model: sonnet|haiku}`이고, lock은 `ANTHROPIC_MODEL: sonnet|haiku` 별칭이다. 정확한 모델 ID는 저장소에 없고 Claude Code CLI 2.1.317이 실행할 때 정한다(확인하지 못함). threat detection job은 여섯 개 모두 haiku다(#101에서 전환).
- **job 순서**: `pre_activation → activation → agent → detection → safe_outputs → conclusion`. 워크플로 수준 `permissions: {}`, 러너는 `ubuntu-slim`이다. agent job은 `daily_ai_credits_exceeded != 'true'`일 때만 실행된다.
- **사전 단계 패턴**: 기본 브랜치를 `persist-credentials: false`로 checkout한다. `python3 scripts/review_capacity.py <workflow-id>`(env `GH_TOKEN`, `HAS_KEY=${{ secrets.ANTHROPIC_API_KEY != '' }}`, `TEXTBOOK_AI_MODE=${{ vars.TEXTBOOK_AI_MODE }}`)를 실행하고, `ready=true`일 때만 워크플로별 intake 스크립트를 실행한다. intake의 출력이 activation job의 `if:`가 된다. **과금 모델은 결정적인 Python 판정을 통과해야만 시작한다.** #52가 모델 단계 안에서 대상을 고르던 방식과 정반대다.
- **safe-outputs 공통**: `noop: report-as-issue: false`(컴파일 결과 noop max 2). PR을 쓰는 출력에는 `protect_top_level_dot_folders: true`, `protected_files_policy: "request-review"`와 기본 보호 파일 목록(README.md, AGENTS.md, CODEOWNERS 등)이 붙는다.
- **고정 액션(모든 lock)**: `github/gh-aw-actions/setup@53d0749e…`(v1.2.2), `actions/checkout@3d3c42e5…`(v7.0.1), `actions/github-script@3a2844b7…`(v9.0.0) 등. PR을 만드는 두 워크플로는 `actions/create-github-app-token@64ab729a…`(v3.3.0)도 쓴다. 컨테이너는 `ghcr.io/github/gh-aw-firewall/*:0.29.11`, `gh-aw-mcpg:v0.5.6`, `github-mcp-server:v2.1.0`(digest 고정)이다.
- **secret(lock 헤더 기준)**: 여섯 개 모두 `ANTHROPIC_API_KEY`, `COPILOT_GITHUB_TOKEN`, `GH_AW_DEFAULT_OTLP_ENDPOINT`, `GH_AW_DEFAULT_OTLP_HEADERS`, `GH_AW_GITHUB_MCP_SERVER_TOKEN`, `GH_AW_GITHUB_TOKEN`, `GITHUB_TOKEN`을 참조한다. PR을 쓰는 세 개(korean-translation, pr-revision, reader-feedback)는 `GH_AW_CI_TRIGGER_TOKEN`도 참조하고, korean-translation과 reader-feedback은 `TEXTBOOK_APP_PRIVATE_KEY`도 참조한다. 운영 문서가 소유자에게 요구한 것은 `ANTHROPIC_API_KEY`와 App 두 값(`vars.TEXTBOOK_APP_CLIENT_ID`, `secrets.TEXTBOOK_APP_PRIVATE_KEY`)뿐이다. `COPILOT_GITHUB_TOKEN`은 gh-aw의 일반 OAuth 점검 단계만 참조한다. 나머지 `GH_AW_*`는 비어 있어도 기본 토큰으로 대체되는 것으로 보인다(문서 기준, 실행으로는 확인하지 못함).
- **저장소 변수**: 교재 고유 변수는 `TEXTBOOK_AI_MODE`(기본 `auto`, `manual`이면 모든 AI 보류), `TEXTBOOK_APP_CLIENT_ID`, `RECONCILE_DRY_RUN`이다. gh-aw 런타임 변수(`GH_AW_DEFAULT_MAX_DAILY_AI_CREDITS` 기본 5000, `GH_AW_DEFAULT_DETECTION_MAX_AI_CREDITS` 기본 400 등)는 기본값으로 둔다.

### 3.2 워크플로별 사양과 이 교재의 대응

#### (1) Continuous reader feedback: `reader-feedback.md`

- **트리거**: `issues`(opened, edited, reopened, labeled), `issue_comment`(created, edited, deleted), `schedule: "37 0 * * *"`(09:37 KST), `workflow_dispatch`(입력 `smoke_test` boolean). `roles: all`.
- **사전 단계**: `review_capacity.py reader-feedback` → `scripts/reader_feedback.py`(env `FEEDBACK_DEBOUNCE_SECONDS: '60'`, `SMOKE_TEST`, `HAS_KEY`). 출력은 `run`과 `items`(최대 3건)다. `if: eligible == 'true'`, concurrency `reader-feedback`.
- **엔진·한도**: sonnet, `--max-budget-usd 2.00`, `max-turns: 35`, `timeout-minutes: 20`, `max-ai-credits: 100`.
- **권한·도구**: contents, issues, discussions, pull-requests 모두 read. 도구는 edit, `bash [":*"]`, GitHub MCP 읽기 전용 `[repos, issues, discussions, pull_requests]`.
- **safe-outputs**: `create-pull-request`.
  - `max: 1`, `title-prefix: "[Reader feedback] "`, `labels: [reader proposal]`, `reviewers: [Maokami]`, `draft: false`.
  - `auto-close-issue: false`, `fallback-as-issue: false`.
  - `allowed-files`: `verso/PLBook/Ch*.lean`, `Glossary.lean`, 세 카드, `Translations/Ch*.lean`, `feedback/reviews/*.json`.
  - `max-patch-files: 8`, `max-patch-size: 256`. App 토큰(`ignore-if-missing: true`)을 쓴다.
- **검사 대상**: 열린 `textbook feedback` Issue와 그 사람 댓글. 승인된 Discussion #1 봇 댓글(PL 고유)도 본다.
- **결과 형식**: 항목마다 `feedback/reviews/<key>.json`을 만든다. 필드는 `key`, `source_url`, `disposition`(`change`·`no-change`·`needs-discussion`), `reason_ko`, `target`(`chapter-NN/#…`, 번역 수정은 `ko/` 접두), `sections[]`, `validation[]`이다. PR 본문은 한국어로 쓰고 닫힘 키워드는 넣지 않는다. 제목에는 `[Session NN]`을 넣는다. 본문 표식 `<!-- reader-feedback: KEY -->`와 `<!-- reader-source: KIND:NUMBER -->`가 필요하다. gh-aw가 프롬프트의 HTML 주석을 지우므로(§6 교훈) 표식 형식은 `docs/feedback-maintenance.ko.md`에 적어 두고 에이전트가 그 문서에서 복사한다.
- **중복 억제**:
  - 키는 `{kind, number, title, body, 사람 댓글(id순)}` JSON의 sha256이다(`updated_at` 제외).
  - 기본 브랜치에 `feedback/reviews/<key>.json`이 있거나, 봇 PR 본문에 같은 표식이 있거나, 신뢰된 PR이 리뷰 기록을 추가했으면 처리된 것으로 본다.
  - 열린 신뢰 `reader proposal` PR이 있으면 시작하지 않는다(미결 제안은 최대 1개).
  - gh-aw 1.2.2의 fallback Issue 버그를 막기 위해 `<!-- gh-aw-workflow-id: reader-feedback -->`가 있는 열린 Issue가 있어도 멈춘다.
  - UTC 하루 6회 상한.
- **이 교재 적용**:
  - 경로를 `verso/DTBook/Ch*.lean`, `Glossary.lean`, 객체언어 카드, `Translations/Ch*.lean`, `feedback/reviews/*.json`으로 바꾼다.
  - 이 교재는 정정이 Lean 실습(`verso/DTBook/Workbook/*.lean`, `start/*.lean`)에 닿는 일이 잦으므로 두 경로를 allowed-files에 추가할지 정한다. 추가한다면 병합 전에 `Textbook verification`(채점 회귀 포함)을 필수로 둔다.
  - PL 에이전트 환경에는 lake가 없다(`feedback/reviews/16142f…json`의 validation: "이 환경에 lake가 없어 실행하지 않음"). Lean 검증은 후속 `book` job이 맡는다.
  - 제목 `[Session NN]`은 `[Chapter NN]`으로 바꾼다. `reader_feedback.py`의 Discussion #1 특수 경로는 지운다.

#### (2) Reader feedback checks and decisions: `reader-feedback-followup.yml` (일반 워크플로)

- **트리거**:
  - `workflow_run`: Continuous reader feedback, Continuous Korean translation, Continuous PR revision, Publish textbook의 completed.
  - `pull_request_target`(opened, labeled, closed, reopened, synchronize). 템플릿 v0.4.0 적용으로 이 트리거는 PR activity의 `workflow_run`과 `pull_request` 입력 dispatch로 바뀌었다([continuous-ai.ko.md](continuous-ai.ko.md) 「PR 사건의 후속」).
  - `workflow_dispatch`(`published_sha`, `retry_failed`).
- **job**:
  - `plan`: 신뢰된 base checkout에서 `scripts/feedback_actions.py`를 실행한다. PR 코드는 실행하지 않는다. 하는 일은 다음과 같다.
    - pending `Textbook verification` 상태를 단다.
    - `<!-- reader-closes:managed -->` 블록의 `Closes #N`을 동기화한다.
    - 원 Issue·Discussion에 `<!-- reader-proposal: N -->` 댓글을 단다.
    - 게시 뒤 `close after publication` 라벨이 붙은 Issue를 닫는다.
  - `resume_queue`: 대기열을 다시 돌린다.
  - `book`: PR SHA 행렬에서 `verify.sh`와 `check_reader_browser.py`를 실행하고 미리보기 artifact를 3일 보관한다.
  - `status`: 커밋 상태 `Textbook verification`을 단다.
  - `wake_merge`: 번역 병합을 깨운다.
- **권한**: 필요한 job에만 `pull-requests`, `issues`, `discussions`, `statuses` write.
- **이 교재 적용**: 그대로 가져온다. 봇 PR에는 기본 토큰 이벤트로 CI가 붙지 않는다. 그래서 이 job이 같은 이름의 상태를 대신 단다(§6 교훈 44). branch protection의 필수 체크 이름과 일치시켜야 한다.

#### (3) Reader correction review: `reader-correction.md`

- **트리거**: `workflow_dispatch` 전용. 입력은 `issue`(필수)다.
- **사전 단계**: `review_capacity.py reader-correction`을 거친 뒤 bash로 Issue 번호 형식, `HAS_KEY`, 열린 Issue 여부, PR이 아님, `textbook feedback` 라벨을 확인한다. 관련 없는 Issue는 모델을 호출하기 전에 건너뛴다.
- **엔진·한도**: haiku, `--max-budget-usd 0.50`, `max-turns: 8`, `timeout-minutes: 8`, `max-ai-credits: 20`.
- **권한·도구**: contents·issues read. bash와 edit는 없고 GitHub MCP `[repos, issues]`만 쓴다.
- **safe-outputs**: `staged: true`(미리보기 전용), `add-comment max: 1`.
- **결과 형식**: 발표자용 한국어 응답 초안 하나.
- **중복 억제**: 수동 실행이라 없다. 일일 상한도 없다.
- **이 교재 적용**: 그대로 가져온다.

#### (4) Continuous Korean translation: `korean-translation.md`

- **트리거**:
  - `push`: 기본 브랜치의 `verso/PLBook/Ch*.lean`, `Translations/**`, `Glossary.lean`, `verso/term-evidence.json`.
  - `schedule: "19 3 * * *"`(12:19 KST), `workflow_dispatch`.
  - `bots: ["github-actions[bot]", "maokami-pl-textbook[bot]"]`.
- **사전 단계**: `review_capacity.py` → `scripts/translation_intake.py`. 출력은 `chapter=NN`, `key=<sha>`, `blocked_by=`다. `if: chapter != ''`, concurrency `korean-translation`.
- **엔진·한도**: sonnet, `--max-budget-usd 2.00`, `max-turns: 45`, `timeout-minutes: 30`, `max-ai-credits: 100`.
- **네트워크**: `defaults, terms.tta.or.kr, docs.python.org, prl.korea.ac.kr, kwangkeunyi.snu.ac.kr`(용어 근거 조회용).
- **safe-outputs**: `create-pull-request`.
  - `max: 1`, `draft: true`, `title-prefix: "[Korean translation] "`.
  - `allowed-files`: `Translations/Ch*.lean`, `term-evidence.json`, `Glossary.lean`.
  - `max-patch-files: 3`, `max-patch-size: 128`. App 토큰을 쓴다.
- **결과 형식**: 선택된 장 하나의 `Translations/ChNN.lean`. 머리 지문은 `translation.py --chapter NN`이 출력하고, `translation.py --check NN`이 통과해야 한다. PR 본문은 한국어이고 표식은 `<!-- translation: KEY -->`다.
- **중복 억제**:
  - 키는 영어·용어 지문이다.
  - 닫힌 PR의 결정은 표식이나 head의 번역 헤더에서 복원한다(#97). 소유자가 닫은 키는 `translation: retry` 라벨이 없으면 다시 제안하지 않는다.
  - 사람 활동이 없는 낡은 단일 장 봇 초안은 24시간에 최대 3건 교체한다(`<!-- translation-superseded: pr=N -->`, #78).
  - 이력 조회는 10쪽, 120요청, 30초로 제한한다. UTC 하루 6회 상한.
- **이 교재 적용**: 정본 언어 결정(§7-1)에 따라 방향이 정해진다.
  - 영어 정본(PL과 동일): 경로만 바꿔 그대로 쓴다.
  - 한국어 정본: 워크플로 이름, 대상 언어, `translation.py`의 정규식(`KOREAN_CHAR`), 네트워크 허용 목록(영어 용어 근거 사이트)을 바꾼다. 영어 문장 검토를 누가 할지도 정해야 한다.
  - 장 수는 38에서 21로 바꾼다.

#### (5) Korean translation review submitted, Merge reviewed Korean translation: `translation-review.yml`, `translation-merge.yml`

- **translation-review**: `pull_request_review` submitted 때 실행되고 권한은 `{}`다. base가 기본 브랜치이고, 작성자가 봇, 제목이 `[Korean translation]`, 리뷰어가 소유자, 상태가 approved일 때만 한 줄을 출력한다. `translation-merge`가 이 실행의 `workflow_run`을 받으려고 둔 중계 워크플로다.
- **translation-merge**:
  - 트리거: 위 실행, followup, feedback-tests의 `workflow_run`. `pull_request_target`(ready_for_review), `workflow_dispatch`. 템플릿 v0.4.0 적용 뒤 ready_for_review는 PR activity의 `workflow_run`으로 받는다.
  - concurrency `merge-reviewed-translation`.
  - `scripts/merge_translation.py`가 다음을 모두 확인한 뒤 `PUT pulls/N/merge merge_method=squash sha=<검토 SHA>`를 실행한다: 현재 head에 대한 소유자 승인, `Textbook verification` 성공, 장 파일만 바뀐 범위, 로컬 3-way squash 예측 트리의 지문 일치(#71).
  - 기본 토큰으로 병합하면 `follow_up`이 Pages, 번역, triage를 직접 dispatch한다.
- **이 교재 적용**: 그대로 가져온다. #53의 수동 dispatch판(`merge_method=merge`)은 버린다.

#### (6) Continuous PR revision: `pr-revision.md`

- **트리거**: `issue_comment` created, `pull_request_review` submitted. `roles: [admin]`.
- **사전 단계**:
  - 발신자가 저장소 소유자일 때만 `scripts/pr_revision.py`를 실행한다.
  - 허용 조건: `^/revise\s+…` 댓글, 또는 현재 head에 대한 CHANGES_REQUESTED 리뷰.
  - 대상 PR: 봇이 연 같은 저장소 PR이고, base가 기본 브랜치이며, 제목이 `[Reader feedback] `(라벨 `reader proposal`)나 `[Korean translation] `로 시작해야 한다.
  - `review_capacity.py pr-revision`은 상한 없이 통과한다.
- **엔진·한도**: sonnet, `--max-budget-usd 2.00`, `max-turns: 40`, `timeout-minutes: 25`, `max-ai-credits: 100`. 기본 브랜치를 `fetch-depth: 0`으로 checkout한다.
- **safe-outputs**:
  - `push-to-pull-request-branch`: `target: triggering`, `required-title-prefix: "["`, `max: 1`, `max-patch-size: 256`. allowed-files는 reader-feedback과 같고 `term-evidence.json`을 더한다.
  - `add-comment`: `target: triggering`, `max: 1`.
- **결과 형식**: head SHA를 확인하고 최소 수정 커밋 하나와 한국어 댓글 하나를 남긴다. 댓글에는 무엇을 바꿨는지, 실행한 검사, 소유자의 다음 행동을 적는다.
- **중복 억제**: concurrency `pr-revision-<PR번호>`.
- **이 교재 적용**: 그대로 가져온다. 슬래시 명령은 gh-aw 기능이 아니라 `pr_revision.py`가 파싱한다.

#### (7) Continuous issue and PR triage: `maintenance-triage.md` + 상태판

- **트리거**:
  - `issues`(6종), `issue_comment`(3종).
  - `workflow_run`: Reader feedback checks and decisions, Publish textbook.
  - `schedule: "17 1 * * *"`(10:17 KST), `workflow_dispatch`. `roles: all`.
  - 사람이 PR 상태를 바꾸면 `maintenance-dispatch.yml`(`pull_request_target`, 발신자가 `User`일 때)이 dispatch한다. 템플릿 v0.4.0 적용 뒤에는 PR activity 완료를 받아 `pr_event`가 상태 변화를 확인할 때 dispatch한다.
- **사전 단계**: `review_capacity.py` → `scripts/maintenance_intake.py`(env `MAINTENANCE_ISSUE: '27'`, `MAINTENANCE_DEBOUNCE_SECONDS: '60'`).
  - #27의 제목은 반드시 `[Maintenance] Issue·PR 정리 현황`이어야 한다.
  - 스냅숏에는 열린 Issue·PR, 댓글, 리뷰, 상태, 체크, 최근 닫힌 PR 20개가 들어간다. 시각 필드는 뺀다.
  - 키는 `digest({queue, guidance: 두 운영 문서})`다.
- **엔진·한도**: sonnet, `--max-budget-usd 1.00`, `max-turns: 24`, `timeout-minutes: 12`, `max-ai-credits: 60`. `checkout: false`.
- **권한·도구**: actions, contents, issues, pull-requests, checks 모두 read. bash와 edit는 없고 GitHub MCP `[repos, issues, pull_requests, actions]`만 쓴다.
- **safe-outputs**: `update-issue`(`target: '27'`, `body: true`, `required-title-prefix: '[Maintenance] '`, `max: 1`), `allowed-domains: [maokami.github.io]`, `create-issue: false`.
- **결과 형식**: #27 본문 전체를 한국어로 교체한다. KST 스냅숏 시각, 실행 링크, 사실 댓글 링크, 결정이 필요한 열린 항목(우선순위 최대 3)을 담는다. 끝 줄은 정확히 `[검토 기록](…/actions/runs/<id>#maintenance-snapshot-<key>)`이다. 닫기, 병합, 라벨, 댓글은 하지 않는다.
- **중복 억제**: #27 본문에 같은 `#maintenance-snapshot-<key>`가 있으면 건너뛴다. UTC 하루 12회 상한(#101: 11/26–12/03 비용 USD 45.50 중 78%가 triage였다).
- **게시 확인**: `maintenance-publication.yml`이 triage 성공 뒤 #27 본문에 이번 실행 링크가 있는지 검사한다. 어느 AI 워크플로든 실패하면 `docs/review-recovery.ko.md` 안내를 step summary에 남긴다.
- **사실 상태판**: `maintenance-status.yml`(Refresh repository status)이 담당한다.
  - 트리거: Discussion·Issue·PR 이벤트, 주요 워크플로의 `workflow_run`, `schedule: '43 * * * *'`, `workflow_dispatch(dry_run 기본 true)`.
  - `refresh` job: `scripts/maintenance_status.py`가 AI 없이 #27에 `<!-- maintenance-live-status -->` 댓글 하나를 유지한다. 내용이 같으면 갱신하지 않는다. 내용은 열린 항목, 번역 대기열 지문 상태, 답 없는 Q&A, 최근 닫힌 PR 10개, AI 워크플로의 실제 실행 여부다.
  - `reconcile` job: `scripts/automation_reconcile.py`가 유실된 전이를 복구한다. Pages 재게시, 번역 재요청, 검증 상태 재요청, 번역 병합 깨우기, 인프라 시작 실패 재실행을 처리하고 SHA당 최대 3회까지만 시도한다. `RECONCILE_DRY_RUN`을 지원한다.
- **이 교재 적용**:
  - 새 현황 Issue를 만들고 그 번호로 `MAINTENANCE_ISSUE`와 `target`을 바꾼다. 제목은 같게 둔다.
  - 프롬프트의 "#6(gh-aw 탐지 기록)을 닫으라고 권하지 말 것"은 이 저장소의 해당 Issue 번호로 바꾼다.
  - `allowed-domains`는 게시 도메인으로 바꾼다. 게시하지 않으면 지운다.

#### (8) Seminar reading brief: `seminar-brief.md`

- **트리거**: `schedule: "13 0 * * 4"`(목 09:13 KST), `workflow_dispatch`(입력 `session`).
- **사전 단계**: `review_capacity.py`. 이어서 bash로 `HAS_KEY`를 확인하고, 최근 7일 갱신된 `textbook feedback` Issue나 댓글이 있거나 `q-a` 범주인 Discussion이 있을 때만 실행한다. 수동 실행은 항상 실행한다.
- **엔진·한도**: haiku, `--max-budget-usd 0.50`, `max-turns: 10`, `timeout-minutes: 10`, `max-ai-credits: 20`.
- **권한·도구**: contents, issues, discussions read. GitHub MCP `[repos, issues, discussions]`만 쓴다.
- **safe-outputs**: `create-issue`(`max: 1`, `labels: [seminar agenda]`, `title-prefix: "[Seminar brief] "`).
- **결과 형식**: 한국어 발표 주제 최대 3개와 "Session NN".
- **중복 억제**: 프롬프트 지시뿐이다("같은 항목의 기존 브리프를 확인"). 일일 상한은 없다.
- **이 교재 적용**: §7-6에서 세미나를 운영하기로 하면 가져오고, 아니면 가져오지 않는다.

#### (9) 그 밖의 일반 워크플로

| 워크플로 | 트리거 | 하는 일 | 이 교재 |
|---|---|---|---|
| `feedback-tests.yml` (job `Textbook verification`) | PR, push(`scripts/**`, `tests/**`, `.github/**`) | 범위 판정 → lean-action → `gh extension install github/gh-aw --pin v1.2.2` → `verify.sh` 또는 `--automation-only` → 브라우저 회귀 → 미리보기 artifact | `check.yml`을 대체한다(§2.8). |
| `pages.yml` (Publish textbook) | push(`feedback/reviews/**`, `verso/**`) | 빌드, 게시, `release.json` SHA 확인, 봇 push이면 `reader-feedback-followup` 호출 | 결정 2에 따라 가져온다. |
| `maintenance-dispatch.yml` | `pull_request_target`(사람 발신). v0.4.0 적용 뒤 PR activity의 `workflow_run` | App 토큰(slug `maokami-pl-textbook` 검사)으로 triage를 dispatch | slug를 바꿔 가져온다. |
| `maintenance-publication.yml` | 네 AI 워크플로의 `workflow_run` | #27 게시 확인, 실패 시 복구 안내 | 가져온다. |
| `template-drift.yml` (#110, 원격에만 있음) | PR, push | `python3 -IB .github/check_template_drift.py --strict`(비필수 체크) | 가져온다(현재 `check.yml`의 한 단계를 분리). |
| `publish-chapter01-feedback.yml` | 수동 | PL 1장 검토문을 Discussion #1에 게시 | 안 가져온다. |

### 3.3 일일 상한과 보류 판정: `scripts/review_capacity.py`

| 워크플로 | 자동 실행 상한(UTC 하루) |
|---|---|
| `korean-translation` | 6 |
| `reader-feedback` | 6 |
| `maintenance-triage` | 12 |
| `reader-correction`, `seminar-brief`, `pr-revision` | 없음 |

보류 판단은 아래 순서로 한다.

1. `TEXTBOOK_AI_MODE != auto`이면 보류한다.
2. 키가 없으면 보류한다.
3. `pr-revision`은 여기서 통과한다.
4. 사람의 dispatch나 사람이 누른 재실행은 아래 조건을 건너뛴다.
5. 같은 SHA에서 24시간 안에 실패했으면 보류한다. 인프라 시작 단계(컨테이너 다운로드 등)의 실패는 제외한다.
6. 그날 자동 실행이 상한에 도달했으면 보류한다.
   - 집계 기준은 "Execute Claude Code CLI" 단계가 실제로 시작된 실행이다.
   - 이력 조회 예산은 32요청이고, 조회에 실패하면 `HISTORY_UNAVAILABLE`로 보류한다.

보류하면 step summary에 "**Manual review available** · 사유"와 수동 대기열 링크를 남긴다. #52의 `editorial_intake.py`는 `pilot.yml`의 당일 실행 수가 2를 넘으면 멈춘다. 이 방식은 모델이 실제로 실행됐는지, 사람이 실행했는지, 인프라 실패인지 구분하지 못한다.

### 3.4 lock 생성과 검증

- 원본은 `.github/workflows/<name>.md`이고, `gh aw compile`이 `<name>.lock.yml`과 `.github/aw/actions-lock.json`(PL에서는 `github/gh-aw-actions/setup@v1.2.2` → `53d0749e…` 한 항목)을 만든다. 둘 다 커밋한다.
- `scripts/check_workflow_locks.py`(34줄)가 하는 일은 다음과 같다.
  1. `gh aw version` 출력이 정확히 `gh aw version v1.2.2`인지 확인한다.
  2. `.github/`를 임시 디렉터리로 복사하고 `git init`, `remote add origin https://github.com/Maokami/programming-languages`를 한 뒤 `gh aw compile --no-check-update`를 실행한다.
  3. 생성된 `actions-lock.json`과 모든 `*.lock.yml`이 커밋본과 바이트 단위로 같은지 확인한다.
  4. `.md` 하나에 lock 하나가 정확히 대응하는지 확인한다.
- 이 검사는 `scripts/verify.sh`(`--automation-only` 포함)에서 실행되고, `feedback-tests.yml`과 followup의 `book` job이 그 전에 `gh extension install github/gh-aw --pin v1.2.2`를 실행한다.
- **이 교재 적용**:
  - 같은 v1.2.2를 고정한다. PL의 우회 코드(fallback Issue 감시, HTML 주석 제거 대응)가 이 버전의 버그를 전제로 한다.
  - 스크립트의 remote URL을 `https://github.com/Maokami/lean4-dependent-types`로 바꾼다. 컴파일 결과가 저장소 이름에 의존하는지는 확인하지 못했다.
  - 두 PR이 같은 lock을 건드리면 rebase한 뒤 다시 컴파일한다(§6).

### 3.5 소유자가 설정해야 하는 저장소 설정과 비밀값

| 항목 | 종류 | 필요한 워크플로 | 비고 |
|---|---|---|---|
| `ANTHROPIC_API_KEY` | Actions secret | 여섯 gh-aw 모두 | 없으면 `review_capacity.py`가 모두 보류한다(사실 상태판은 계속 동작). |
| 전용 GitHub App(webhook 끔, 이 저장소에만 설치; Contents RW, Pull requests RW, Actions RW, Metadata R) | App | reader-feedback, korean-translation, maintenance-dispatch, translation-merge | 봇 PR에 CI가 붙게 한다(#76). PL slug `maokami-pl-textbook`이 스크립트와 `bots:`에 하드코딩되어 있으므로 새 slug로 바꾼다. |
| `TEXTBOOK_APP_CLIENT_ID` / `TEXTBOOK_APP_PRIVATE_KEY` | Actions variable / secret | 위와 같음 | 없으면 기본 토큰으로 대체되지만 후속 연결이 줄어든다. |
| Settings → Actions → "Allow GitHub Actions to create and approve pull requests" | 저장소 설정 | App 없이 PR을 만들 때 | — |
| `pull_request_target` 허용 정책 | Actions 정책 | followup, maintenance-dispatch, maintenance-status | PL에서는 12-02부터 기본 차단되어 `startup_failure`가 났다(#71). 이 저장소도 공개 전환 뒤 2026-12-08에 네 워크플로가 `startup_failure`로 끝났다. 소유자는 정책을 허용하지 않고 템플릿 v0.4.0으로 트리거를 바꾸기로 했다. 정책은 기본(차단)으로 둔다. |
| `TEXTBOOK_AI_MODE`(`auto`/`manual`), `RECONCILE_DRY_RUN` | Actions variable | 전체 / reconcile | 처음에는 `RECONCILE_DRY_RUN=true`를 권한다. |
| 라벨 `textbook feedback`, `reader proposal`, `seminar agenda`, `close after publication`, `translation: retry` | 라벨 | — | `translation: retry`는 수동으로 만든다. |
| 현황 Issue `[Maintenance] Issue·PR 정리 현황` | Issue | triage, status | 번호를 워크플로와 스크립트에 반영한다. |
| Discussions 활성화 + `q-a` 범주 | 저장소 기능 | composer, study 패널, seminar-brief, status | 현재 `hasDiscussionsEnabled=false`. |
| branch protection(main): 필수 체크 `Textbook verification`(non-strict), CODEOWNERS 리뷰, 새 커밋 때 승인 무효화 | 보호 규칙 | 병합 게이트 | PL `docs/review-recovery.ko.md`에 기록된 설정과 같게 한다. |
| GitHub Pages(source: Actions), environment `github-pages` | 저장소 설정 | pages | 비공개 저장소는 요금제에 따라 다르다(§7-2). |
| (선택) `READER_INTAKE_ENDPOINT`, `READER_INTAKE_SITEKEY` + Cloudflare Worker·Turnstile + Issues 전용 App | variable, 외부 계정 | 사이트 안 접수(#111) | §7-9. |

### 3.6 이 교재에서 복제하는 순서

1. Verso 빌드, `verify.sh`, `feedback-tests.yml`, branch protection을 먼저 만든다. AI 없이도 PR마다 검증이 돌게 한다.
2. 게시(`pages.yml`, `release.json` 확인)와 composer, Issue 양식, `feedback/reviews` 렌더를 만든다.
3. `review_capacity.py`, `check_workflow_locks.py`, `maintenance-status.yml`을 만든다. 이 단계도 AI 없이 동작한다.
4. `reader-feedback` + followup을 `smoke_test=true`로 확인한다. PL에서도 #21·#41·#88 스모크 PR을 병합하지 않고 닫았다.
5. `pr-revision`, `maintenance-triage`, `reader-correction`을 붙인다.
6. 번역(`korean-translation`, review, merge)을 붙인다. 정본 결정과 첫 번역 장이 준비된 뒤에 한다.
7. `seminar-brief`는 운영 방식을 정한 뒤 붙인다.

PL은 이 기능들을 11-26부터 12-04까지 9일 동안 PR 약 40개로 만들었다. 그 과정의 교훈이 §6이다. 이 교재는 결과 파일을 가져오므로 순서만 지키면 같은 문제를 다시 겪지 않는다.

## 4. #48–#54 기능별 판정

| PR · 기능 | 판정 | PL 대응물 | 이유 |
|---|---|---|---|
| #48 PL 용어 10개를 실습집 용어집에 연결(정의 위치가 PL 사이트) | Verso 구조로 다시 만든다 | `Glossary.lean`, `term-evidence.json` | 다른 책의 정의 위치를 가리키는 용어집은 독자가 쓸 수 없다. 이 교재의 장을 첫 사용 위치로 하는 자체 용어집을 만들고, 근거 URL은 PL `term-evidence.json` 항목을 복사한다. |
| #48 `check_terms.py` 금지 표기 정규식(조사·복수형·`판정식` 예외) | 버린다 | `translation.py`의 `forbidden`·`check_mentions` | 조사 결합 정규식과 단어별 예외를 코드에 하드코딩하면 유지할 수 없다. PL 방식(용어집·json이 기준, 검사기는 범용)으로 충분하다. |
| #48 "귀납가설 → 귀납가정" 원고 통일 | 유지(원고 내용) | PL 용어집 표기 | 원고 변경이라 Verso 이전 때 그대로 옮긴다. |
| #49 20개 장 실습 앞에 전제·결론 대조 문장 추가, 힌트·풀이 표기 교정 | 유지(원고 내용) → §5 패턴으로 재배치 | 장 본문의 정리 진술과 Exercises | 원고 교정 자체는 유효하다. 다만 "실습 앞의 계약 문장"은 PL에서는 정리 진술(Theorem N.k)과 증명 개요가 맡는다. Verso로 옮기면서 정리 블록으로 바꾼다. |
| #50 과정표의 장별 학습 이슈·검토 커밋·원고 상태(`review_index.py`, `chapter_reviews.json`, `check_course_table.py`) | 버린다 | 번역 지문(`stale`), `feedback/reviews`, PR 리뷰, 현황 Issue | PL에는 "장 검토 커밋"이라는 개념이 없다. 원고 변경은 PR 리뷰로, 용어 영향은 번역 지문으로, 독자 결정은 리뷰 기록으로 추적한다. Git 이력 전체가 있어야 표가 맞고 비공개 artifact로만 볼 수 있어 실용성도 낮다. |
| #50 장별 비공개 학습 이슈 링크 | 버린다(결정 6에 따라 일부 유지) | Discussions 장 스레드(`study-threads.json`) | 학습 기록을 남기려면 공개 Discussions 장 스레드로 옮긴다. 개인 기록이 목적이면 책 본문에서는 링크하지 않는다. |
| #51 문단별 질문·정정 링크(비공개 `issues/new`) | Verso 구조로 다시 만든다 | `composer.js`, `passages.py`, `ISSUE_TEMPLATE/correction.md`, Discussions Q&A | 문단 주소와 판본 기록이라는 의도는 같다. 작성 창과 공개 경로로 다시 만든다. |
| #51 처리 이력·결정(수정/유지/추가 논의)을 이슈 댓글로 기록 | Verso 구조로 다시 만든다 | `feedback/reviews/*.json` + `review_index.py` + reader-feedback-followup | 결정을 파일로 남겨 빌드가 검증하고 게시한다. |
| #51 `paragraph_aliases.json` | Verso 구조로 다시 만든다 | 리뷰 기록의 `previous_anchors`, `passages.py`의 공개 키 표 | 주소 보존은 공개 리뷰 기록이 있는 문단에만 필요하다. |
| #52 hosted CPU `Qwen2.5-1.5B-Instruct` 장별 교정 제안(`pilot.py`, `editorial_intake.py`, `editorial_target.py`) | 버린다 | gh-aw `reader-feedback`, `reader-correction`, `seminar-brief` | 1.5B 모델은 Lean 선언과 한국어 문장을 대조할 능력이 부족하다. artifact로만 결과를 남기고, 원고를 고치는 PR을 만들지 않는다. PL은 Claude 엔진과 safe-outputs로 PR·Issue를 만든다. |
| #52 UTC 일 2회 상한(Actions 실행 수 계산), 재시도 차단 | Verso 구조로 다시 만든다 | `review_capacity.py`, `test_triage_capacity.py`, #108 | 상한이라는 의도는 같다. PL의 검증된 구현을 쓴다. |
| #52 기각 지문·`editorial_decisions.json`·이슈 #45 원장 댓글로 중복 억제 | 버린다 | reader-feedback의 신뢰된 PR 기록 기반 억제(`reader_feedback.py` 문서화 원칙: "Only trusted automation PR records suppress a revision") | 세 군데(artifact 이름, 이슈 댓글, json)를 동시에 보는 억제는 깨지기 쉽다. |
| #52 Codex 커넥터 댓글의 `codex-review-state:v1` 파싱 | 버린다 | 없음(PL은 `Textbook verification` 체크와 CODEOWNERS 승인을 본다) | 외부 앱 댓글 형식에 의존한다. 병합 판단은 CI 체크와 사람 승인으로 한다. |
| #53 문단별 영어/한국어 토글, `edition-<hash>` 앵커 | 버린다 | 장 단위 `korean_site.py` 전환 | PL은 판을 통째로 바꾸고 문단 주소만 공유한다. 문단마다 번역 상태 링크가 붙은 혼합 페이지는 PL에 없다. |
| #53 `translations/<slug>.json` 장당 영어 한 문단 | 버린다 | `Translations/ChNN.lean` 장 전체 | 21개 문단은 "영어판"이 아니다. 판을 내려면 장 전체를 번역해야 한다. |
| #53 번역 검토 대기열 페이지 | Verso 구조로 다시 만든다 | `korean_site.py`의 번역 대기 페이지 + `translation-review.yml` 상태판 | 대기열 표시라는 의도는 같다. |
| #53 `translation-merge.yml`, `merge_translation.py`(수동 dispatch) | Verso 구조로 다시 만든다(PL판으로 교체) | `translation-merge.yml`, `scripts/merge_translation.py`, 테스트 5종 | PL판이 squash 트리 비교, 닫힌 PR 결정 복구 등 실제로 겪은 문제를 반영했다(§6). |
| #54 로컬 루프백 브라우저 편집기(`browser_lab.py`, `tools/browser/*`) | 버린다 | `workbook.js` + live.lean-lang.org + Codespaces | 학습자 PC에 Lean과 Python 서버가 모두 필요하다. 그럴 바에는 편집기(VS Code)에서 여는 편이 낫다. PL은 설치 없는 공개 편집기를 쓰고, 다중 파일은 Codespaces로 보낸다. |
| #54 `grade.py`·`prepare.py` 수정(자족/의존 장 구분) | Verso 구조로 다시 만든다 | — (이 교재 고유) | `PREREQUISITES`를 Lake 모듈 import로 바꾸면 이 구분이 필요 없어진다. |
| #54 장마다 "브라우저에서 실습하기" 절 추가 | 버린다 | Exercises의 실습 상자 | 장 구조 패턴(§5)의 실습 상자로 통일한다. |

## 5. 장 구성 개선

### 5.1 PL 장이 여는 방식

PL의 장은 첫 절 앞의 도입 1–3문단에서 세 가지를 한다.

1. **손으로 해 볼 구체적인 대상을 먼저 준다.** `Ch01.lean:12`는 "Let us design a language for a calculator"로 시작해 `(x+4)-(y+1)`에 `x=3`, `y=1`을 넣어 5를 얻는다. `Ch10.lean:12`는 `while x<2 do x:=x+1`과 `x=0`인 상태로 시작한다. `Ch20.lean:11`은 `y := x + 1; z := y + 2; x := w`에서 z만 읽는 상황, `Ch22.lean:11`은 `λy.x y`에서 x를 y로 바꾸면 포획되는 상황으로 시작한다.
2. **앞 장에서 무엇을 이어받는지 밝힌다.** `Ch10.lean:12`는 "The rules of Session 2 derive… The meaning computed in Session 9 returns the same state"라고 쓴다. PR #84는 "2장 마지막의 유일성 질문을 3장 첫 문단에서 이어받습니다"를 재구성 원칙으로 삼았다.
3. **이 장이 정의하고 증명할 것을 한두 문장으로 말한다.** "This session connects the operational and denotational semantics of IMP…"(`Ch10`), "This session defines that substitution and proves… which variables are free after a substitution"(`Ch22`), "A correctness theorem must say which names are compared at the end"(`Ch20`).

이어지는 첫 절은 도입의 예를 정의로 일반화한다. 예: `Ch10` §10.1 "Two accounts of one loop"는 같은 루프의 유도 세 줄과 근사값 `w_1, w_2, w_3`을 나란히 둔다. 그다음 정의·정리 번호, 연습문제(`10.1`–`10.3`, Further problem), 증명 개요 disclosure, 세미나 진행표, 해답, 출처 순이다. PL은 이 형식을 한 번에 얻지 않았다. #42("worked question으로 시작"), #46, #47("용어를 예제로 도입"), #56, #59–#60, #74, #84(학습 목표 표 10개를 PR 본문에 두고 커밋별로 대응), #103(5장 재구성과 독립 검토 후속)을 거쳐 다듬었다.

### 5.2 이 교재의 현재 장

- **모든 장이 같은 지시문으로 시작한다.** "**시작 파일을 열기 전에** … [학습 이슈](…/issues/N)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다." 1–20장 본문 20개 파일이 모두 이 문장으로 시작한다(19개는 3행, 1개는 5행. 예: `docs/first.md:3`, `docs/signals.md:3`, `docs/binding.md:3`, `docs/soundness.md:3`). 독자는 아직 정의를 보지 못한 채 비공개 이슈에 예측을 적으라는 요청부터 받는다.
- **비유가 객체언어보다 먼저 나온다.** 1장 "스캔한 소포는 포장할 수 있고…"(`docs/first.md:5`), 3장 "같은 번호의 두 라벨"(`docs/equal.md`), 7장 "두 갈래 선로의 표시판이 한 번 깜빡일 때"(`docs/signals.md:5`). 7장 본문은 이어서 `Term.gate`를 "화면", `Step`을 "깜빡임"으로 읽게 한다(`docs/signals.md:11-15`). 정작 7–20장이 쌓아 가는 객체언어(조건식 → λ항)의 연속성은 이 비유에 가려진다.
- **원서 절 번호가 도입 문단을 채운다.** 7장 셋째 문단(`docs/signals.md:9`)에는 Mimram §1.4.3 그림 1.1(35쪽), Pierce §3.5, Mimram §3.2.5가 한 문단에 들어 있다. 8장(`docs/binding.md:5`)은 "P §3.1.4·3.6.2, T §6.1–2와 N §1.4–6에서 자유 변수와 대입을 확인한다"로 시작하고, 20장(`docs/soundness.md:5`)도 마찬가지다.
- **앞 장과의 연결이 한 문장뿐이다.** "7장의 조건식에 변수, 함수, 적용을 더한다"(`docs/binding.md:5`), "8장의 Tm과 Ty를 그대로 가져온다"(`docs/typing.md:5`). 무엇이 부족해서 확장하는지(7장의 조건식으로는 무엇을 표현할 수 없는지) 보여 주는 예가 없다.
- **절 구성이 틀로 고정되어 있다.** 8–20장은 거의 모두 "손으로 따라가기(또는 계산과 유도) / Lean에서 목표 열기 / 독립 실습 / 확인 문제 채점과 복기" 네 절이다(`grep '^## '` 결과). 1–20장의 마지막 절 "확인 문제 채점과 복기"는 문구가 같다("작업본 끝의 `…` 정리를 완성한다. `python3 tools/grade.py …`로 채점하고 …").
- **분량이 적다.** 3장 본문은 21줄, 15장은 25줄이다. 정리의 진술은 Lean 선언 이름으로만 등장하고, 수학적 진술과 증명 개요는 힌트·풀이 파일로 흩어져 있다.

### 5.3 제안하는 장 패턴 (Verso `DTBook/ChNN.lean`)

~~~text
#doc (Manual) "N. <제목: 이 장의 결과를 말하는 명사구>" =>
%%% tag := "chNN"  file := "chapter-NN" %%%

[도입 1] 앞 장의 언어로 쓴 구체적 항 하나를 손으로 실행·검사한다.
[도입 2] 그 언어로는 표현·증명할 수 없는 것 하나를 보인다 → 이 장이 더하는 구문/판단 하나.
[도입 3] "이 장에서는 …을 정의하고 …을 증명한다." 대표 정리를 말로 진술한다.
        (원서 절 번호는 여기 쓰지 않는다 → Sources 절)

# <도입 예를 정의로 일반화> (tag chNN-s1)
  정의 N.1 … 예제 N.2 … (```lean 블록은 DTBook.Workbook.<Unit>을 import해 정교화)
# <대표 정리와 증명 개요> (tag chNN-s2)
  정리 N.3 (`deterministic`). 진술 → 증명 개요 → 경계 사례(반례)
# <정리가 말하지 않는 것> (선택, PL Ch10 "Scope of the theorem"과 같은 역할)
  끝 문장: 이 장의 결과로도 답하지 못하는 질문 하나 → 다음 장 도입 2가 이어받는다
  (PL #84: "2장 마지막의 유일성 질문을 3장 첫 문단에서 이어받는다")
# 연습문제 (number := false)
  N.1 … N.k: 각 문제에 [실습 상자] 시작 파일 · 검사 이름 · grade 명령
  ::::proofExercise + :::disclosure 힌트 (기존 docs/hints/*.md)
# 세미나 읽기 (number := false; 결정 6)
# 해답과 더 읽을거리 (number := false; 기존 docs/solutions/*.md)
# 출처와 형식화 (number := false)
  P/T/N 절, 판권 메모, 결과별 "Lean으로 검사됨"(lean/<Module>.html#decl 링크)
~~~

7–20장 도입이 이어받을 사슬(현재 `docs/curriculum.md` 표의 "공유할 정의 → 사용처" 열을 서술로 바꾼 것)은 다음과 같다.

| 장 | 앞 장에서 가져올 구체적 항 | 그 언어로 안 되는 것 → 이 장이 더하는 것 |
|---|---|---|
| 7 | 6장 `checkedSlot`의 분기(검사 결과에 따른 선택) | 분기를 Lean 함수가 아니라 **객체언어 항** `gate`로 쓰면 한 걸음 규칙 `Step`이 필요하다. |
| 8 | 7장 `probe` | 조건식에는 변수가 없어 "같은 계산을 다른 입력에" 쓸 수 없다 → λ, 변수(#i), 적용, rename/subst |
| 9 | 8장 `(λ.#0) true` | 문법상 맞지만 `true true`처럼 의미 없는 항도 만들어진다 → 타입과 `HasType` |
| 10 | 9장 빈 문맥의 Bool 항등 함수 | 가정을 하나 추가하면 기존 유도가 깨지는가? → 약화·치환 보존 |
| 11 | 7장 `Step` + 9–10장 | 타입이 있는 항은 멈추지 않는가? → 값, 값 우선 Step, progress·preservation |
| 12 | 9장 유도를 손으로 찾기 | 유도를 찾는 프로그램 → `infer`와 그 정확성 |
| 13 | 11장 안전성(멈추지 않음) | 안전성은 "끝난다"를 말하지 않는다 → 논리관계로 값 도달 |
| 14 | 9장 `λx:Bool.x`와 `λx:Bool→Bool.x` | 같은 모양의 함수를 타입마다 다시 써야 한다 → 타입 추상화 |
| 15 | 14장 `Λ`(타입에 의존하는 항) | 다른 두 의존 방향 → 람다 큐브의 세 축 |
| 16 | 15장 "항에 의존하는 타입" 축 | 결과 타입이 인자에 따라 바뀐다 → Π와 결과 치환 |
| 17 | 16장 `f a : B a`의 `B a`를 계산해야 하는 예 | 구문이 다른 두 타입 → β·δ 변환 |
| 18 | 16–17장 `U0` | `U0 : U0`를 허용하면? → 우주 계층 |
| 19 | 12장 `infer` + 16–18장 | 의존 타입에서 추론만으로는 부족하다 → infer/check 양방향, 연료 |
| 20 | 19장 검사기의 성공 응답 | 성공 응답이 무엇을 보장하는가 → 건전성 |

1–6장은 하나의 객체언어가 없는 Lean 기초 묶음이다. 같은 원칙을 쓰되 "앞 장의 증명 하나를 가져와 새 연결사·전술이 필요한 지점을 보인다"로 바꾼다. 예: 2장은 1장의 `A → B → C` 증명에서 "둘 다 필요한 경우"를 보이고 `∧`/`∨`로 넘어간다. 비유(소포·라벨)는 도입 1에 짧게 남기되, 둘째 문단부터는 명제와 증명 항으로 바로 말한다.

## 6. PL 이력에서 얻은 교훈

PL은 11-24 Verso 원고 도입(`89f705a`)에서 12-04 템플릿 적용(#109, `f3edbf0`)까지 136개 커밋을 쌓았다. 원격에는 그 뒤 #110·#111·#107이 더 있다. 기능이 들어온 순서는 다음과 같다.

1. Verso 원고(`89f705a`)
2. 영어 정본 전환(`e5a8e87`)
3. 원고 다듬기(11-25~26)
4. 독자 토론·Pages·gh-aw 첫 도입(`5773ffb` #4, `3bd09fc`)
5. 작성 창(#5)과 문단 주소(#9)
6. reader feedback AI(#14)와 triage(#28)
7. 사실 상태판(#35)
8. 새 한국어판(#39)과 번역 병합(#48)
9. PR revision(#64)
10. App 토큰(#76)
11. 일일 상한(#101, #108)
12. 게시 SHA 확인(#106)
13. 템플릿 적용(#109)

**원고가 먼저였다.** 아래는 PL이 실제로 겪고 고친 문제와, 이 교재에서 같은 문제를 피하는 방법이다.

### 6.1 Verso 빌드와 판

| 문제 | PL의 해결 | 이 교재에서 피하는 방법 |
|---|---|---|
| 판마다 장 번호와 탐색이 달랐다 | `30d58fa`, `0c64dd3`: 읽기 순서로 번호를 매기고 `editions.py`·`print_book.py`가 같은 함수를 쓰게 했다 | 처음부터 `editions.py` 하나로 두 판의 탐색을 만든다. |
| 이전 한국어판이 개정된 정본과 어긋났다 | #39 `c52e6de`: 이전 판을 `Ko/`에 보관하고, 새 번역에 영어·용어 SHA-256 헤더를 넣었다 | 이 교재에는 보관할 이전 판이 없다. 첫 번역부터 헤더 방식을 쓴다. |
| 한국어 첫 화면에서 책 레이아웃이 사라졌다 | #44 `4314983`: 같은 Verso 틀에 넣고 `check_study.py`가 두 판의 구성을 검사하게 했다 | `korean_site.py`·`check_study.py`를 함께 가져온다. |
| f-string 안의 중첩 따옴표가 Python 3.12 미만에서 실패했다 | `df965b6` | CI의 Python을 3.12로 고정한다(현재 `check.yml`과 같다). |
| 게시된 사이트가 어느 커밋인지 알 수 없었다(CDN 지연) | #106 `d670845`: `release.json`과 메타 태그, 36회 확인 | `pages.yml`의 verify job을 함께 가져온다. #51의 "원격에 있는 커밋인지 확인" 로직은 버린다. |
| 인쇄본에 접힌 부록과 대화형 UI가 섞였다 | `cdfa171` | `print_book.py`를 가져오면 그대로 해결된다. |
| 같은 PR의 오래된 검사가 겹쳐 돌았다 | `17ab7d2`: PR별 concurrency + `cancel-in-progress`, 미리보기 3일 보관 | `feedback-tests.yml` 설정을 그대로 쓴다. |
| 미리보기 artifact 다운로드가 403이었다(실행 환경 프록시 문제) | #37 `1dbca8f`: 원인을 기록하고 소스 빌드 절차를 문서화했다 | pod에서 미리보기를 확인할 때 같은 제약이 있을 수 있다. worktree에서 직접 빌드한다. |

### 6.2 번역

| 문제 | PL의 해결 | 이 교재에서 피하는 방법 |
|---|---|---|
| 번역이 수학적 의미를 바꿀 위험 | #39: 문단·목록 구조, 수식·코드·링크 수, 결과 번호, 금지 용어를 비교한다. 문장의 논리는 검사하지 못하므로 사람 승인을 필수로 했다 | 같은 검사를 쓰고 CODEOWNERS 승인을 필수로 둔다. #53처럼 문단 하나만 번역하는 방식으로는 이 검사가 성립하지 않는다. |
| 용어 근거가 없었다 | #39: `term-evidence.json` 273항목. 근거 없는 항목은 "편집 선택"으로 표시하고, 번역 PR 본문에도 밝힌다 | 공통 용어는 PL 항목을 복사하고, 새 용어(우주, 의존 곱, 변환 등)만 근거를 추가한다. |
| 영어 교정 뒤 낡은 번역 초안이 대기열을 막았다(#49, #75) | #78 `41468ee`: 사람 흔적이 없는 봇 초안만 근거를 남기고 교체한다. 24시간에 3건 상한 | `translation_intake.py`를 그대로 쓴다. |
| 소유자가 닫은 번역이 다시 제안됐다(gh-aw가 PR 본문 표식을 지움) | #97 `b0a2721`: 닫힌 PR head의 번역 헤더로 키를 복원하고, `translation: retry`로만 재시도한다 | 같은 gh-aw 버전을 쓰므로 이 우회가 필요하다. |
| 병합 직전 지문 판정이 틀렸다(Myers 병합, 서버의 오래된 merge ref) | #71: 로컬 3-way(ort) squash로 결과 트리를 예측하고, 12건을 재생해 검증했다 | `merge_translation.py`와 `test_translation_squash.py`를 함께 가져온다. |
| push 유실이나 병합 직후 경합으로 같은 번역이 중복 요청됐다 | #95 `648c46d`: 입력이 바뀐 뒤 10분 유예하고, 차단이 풀리면 즉시 재요청한다 | 그대로 가져온다. |
| 번역 대기 사유가 보이지 않았다 | #90 `5a42a0f`: 상태판에 보류 사유와 재시도 시각을 표시한다 | 그대로 가져온다. |

### 6.3 독자 화면, 목차, 검색

| 문제 | PL의 해결 | 이 교재에서 피하는 방법 |
|---|---|---|
| 부별 긴 장 목록이 현재 장의 절 목차를 가렸다 | #58 `dac4804`: 현재 장 목차를 먼저 두고 부 목록은 접었다. 한국어 사이드바에서 영어로 열리는 장에는 EN 표시 | `editions.py`의 순서 재배치를 유지한다. |
| 한국어판 검색이 영어 색인만 찾았다 | #57 `5af3f8a`: `korean-search.js`, 확대 제한 제거, 키보드 목차, 작성 창을 닫으면 원래 문단으로 복귀 | 그대로 가져온다. 한국어 정본으로 가면 Verso 기본 검색이 한국어를 어떻게 토큰화하는지 먼저 확인해야 한다(확인하지 못함). |
| 장 끝 동선이 정리되지 않았다 | #42: 연습 → 해답 → 세미나 → 출처 순서, 장 제목 아래 English/한국어 | §5 장 패턴에 반영했다. |
| 저장소 이름을 바꾼 뒤 캐시된 스크립트가 옛 저장소를 가리켰다 | #52 `cadb3a8`: 스크립트 URL에 리비전을 넣었다 | 처음부터 리비전 쿼리를 붙인다. |
| 패널을 토글하면 초안이 사라지고, 긴 초안이 잘리고, 모바일 제목이 넘쳤다 | `930facd`, `b4f3a40`, `3cbfdde`, #12 | `composer.js`·`reader.css`를 가져오면 해결된다. `reader-smoke.js`가 회귀를 검사한다. |

### 6.4 독자 의견

| 문제 | PL의 해결 | 이 교재에서 피하는 방법 |
|---|---|---|
| 문단 링크가 개정 후 깨졌다 | #9: 번호 있는 결과는 고정 앵커, 나머지는 절 범위 지문. #34 `13e9562`: 예제 수식 주소와 이전 주소 대응 | `passages.py` + 리뷰 기록 `previous_anchors`. #51의 장 전역 해시보다 안정적이다. |
| 제목이 본문 앞 72자로 잘렸다 | #54: 제목과 본문을 따로 받는다 | `composer.js`(제목 120자)를 쓴다. |
| 외부 커넥터가 Discussion 쓰기에서 403이었다 | #31: 범위를 좁힌 Actions 게시 경로 | 이 교재에서는 해당 없음(일회성 경로는 가져오지 않는다). |
| 봇 댓글 수정이 `FORBIDDEN`이었고 GraphQL 오류가 가려졌다 | #38 `8a1b6d3`, `532d036` | `feedback_actions.py`를 그대로 가져온다. |
| 병합 뒤 Issue를 수동으로 닫아야 했다 | #89에서 `Closes` 관리 블록을 도입했다. #93에서 무관한 Issue를 닫는 위험을 막으려고 라벨·열림·키 일치를 검증한다. #98에서 제외 사유를 표시한다 | PR 양식의 `<!-- reader-closes:managed -->` 규칙과 함께 가져온다. |
| GitHub 계정 없이는 접수할 수 없었다 | #111(원격): Cloudflare Worker + Turnstile + Issues 전용 App + SQLite Durable Object로 중복 없이 접수한다 | §7-9. 비공개 저장소를 유지하면 오히려 이 방식이 외부 독자의 유일한 접수 경로가 된다. |

### 6.5 검사와 CI

| 문제 | PL의 해결 | 이 교재에서 피하는 방법 |
|---|---|---|
| 회귀가 생길 때마다 검사가 따로 늘었다 | `check_study.py`를 확장(#12, #44, #52, #58)하고, #34에서 `verify.sh` 단일 진입점을 만들었다 | 처음부터 `verify.sh` 하나로 묶는다. 현재 README의 명령 5개와 `check.yml` 단계를 이 파일로 옮긴다. |
| 테스트가 실제 용어집에 묶여 원고가 바뀌면 깨졌다 | #71 F3: 합성 fixture. 실제 API 응답을 fixture로 기록해 `KeyError`를 재현했다 | 테스트를 가져올 때 PL fixture를 합성 값으로 바꾼다. |
| lock 파일이 원본과 어긋났다 | #34 `check_workflow_locks.py`. 두 PR이 같은 lock을 바꾸면 rebase 후 재컴파일(#76, #78) | 같은 검사를 필수 체크에 포함한다. |
| 공개 저장소에서 `pull_request_target`이 기본 차단되어 `startup_failure`가 났다 | #71에 기록, 소유자가 Actions 정책을 설정한 것으로 보인다(설정 시점은 확인 불가) | 이 저장소도 같은 실패가 났다. 정책을 허용하지 않고 템플릿 v0.4.0으로 트리거를 바꿨다. `--strict` 검사가 재도입을 막는다. |
| 운영 문서가 실제 보호 규칙과 어긋났다 | #92, #94: API 응답과 문서를 대조했다 | 이전이 끝나면 같은 대조를 한 번 한다. |
| 템플릿 관리 파일이 바뀌어도 알 수 없었다 | #109 적용, #110 `Template drift` 비필수 체크 | 현재 `check.yml` 단계를 `template-drift.yml`로 분리한다. |

### 6.6 Continuous AI

| 문제 | PL의 해결 | 이 교재에서 피하는 방법 |
|---|---|---|
| 첫 엔진은 Copilot이었다 | `3bd09fc`의 copilot-reading을 `de1a503`(#8)에서 Claude `reader-correction`으로 교체했다(이유는 PR 본문에 없음) | 처음부터 Claude 엔진을 쓴다. #52의 로컬 Qwen 1.5B는 PL이 시도조차 하지 않은 방향이다. |
| 스모크 실행에서 셸 명령이 거부됐다 | #16, #20: gh-aw 공식 workspace shell 설정 | `bash: [":*"]` 설정을 그대로 쓴다. |
| PR 생성이 차단돼도 성공으로 보고됐다(fallback Issue 버그) | #18: 그 Issue를 차단 신호로 보고 intake를 멈춘다 | `reader_feedback.py`의 감시를 유지한다. |
| 한국어 경로가 safe-outputs 허용 목록에 없어 쓰기가 거부됐다 | #23 | 이 교재의 실습 경로(Workbook, start)를 넣을지 처음에 정한다(§3.2-1). |
| AI가 기계 판독 표식을 빠뜨렸다 | #25: 파일명이 SHA-256인 리뷰 JSON에서 연결을 복구한다 | 같은 구조를 쓴다. |
| gh-aw가 HTML 주석과 외부 링크를 지웠다 | #29, #30: 키는 평문 Markdown 링크로, 게시 도메인은 `allowed-domains`에, 운영 문서는 intake가 직접 프롬프트에 넣는다. 게시 확인 job 추가 | 게시 도메인과 현황 Issue 번호를 이 저장소 값으로 바꾼다. |
| 기본 토큰 이벤트가 다른 워크플로를 시작하지 않아 봇 PR에 CI가 붙지 않았다 | #14(신뢰 job이 별도로 빌드), #48·#64(후속 dispatch), #76 전용 GitHub App 토큰 | App을 처음부터 만든다. |
| AI 비용: 8일 동안 USD 45.50, triage가 78% | #101: triage 하루 12회, 탐지는 Haiku. #108: 번역·의견 각 6회 | 같은 상한으로 시작한다. #52의 "하루 2회 pilot"보다 정교하다. |
| 사람의 PR 보완 요청이 AI에 전달되지 않았다 | #64: `/revise`와 Request changes로 같은 PR만 갱신한다 | 그대로 가져온다. |
| AI가 멈추면 상태판이 낡았다 | #35: AI 없는 사실 댓글 | 그대로 가져온다. |
| push 유실, 검증 누락, 인프라 실패를 재시도하지 않았다 | #71: reconcile R1–R4, 같은 SHA에서 3회 실패하면 멈춤 | 그대로 가져온다. 처음에는 `RECONCILE_DRY_RUN=true`로 둔다. |

### 6.7 배포와 운영

| 문제 | PL의 해결 | 이 교재에서 피하는 방법 |
|---|---|---|
| 미러 사이트(ChatGPT Sites)가 최대 약 6시간 지연됐다 | `d2d6547`에서 기록하고 `8110d35`에서 Pages를 유일한 게시처로 정했다 | 게시처를 하나로 정한다(§7-2). |
| 저장소 이름을 바꾼 뒤 옛 주소가 끊겼다 | #50: 계정 Pages에 63쪽 redirect | 공개하기 전에 저장소 이름과 장 slug를 확정한다. |

### 6.8 병합하지 않고 닫은 PR

| PR | 이유 |
|---|---|
| #21, #41, #88 | 독자 의견 파이프라인 스모크 PR. 병합하지 않고 닫는 것이 의도된 결과다. |
| #49 | 영어 교정(#69) 뒤 낡은 번역이 되어 #80으로 대체했다. |
| #75 | 낡은 초안이 대기열을 막았다. 이 일이 #78과 #97로 이어졌다. |
| #100 | #78의 첫 자동 교체 사례. |

PR 없이 버린 접근도 있다. ChatGPT Sites 미러(`8110d35`), Copilot 엔진(`de1a503`), `close after publication` 라벨 중심 닫기(#89로 대체)다.

## 7. 소유자가 정할 일

| # | 결정 사항 | 선택지와 영향 | 권고 |
|---|---|---|---|
| 1 | **정본 언어** | (A) PL과 같이 영어 정본 + 한국어 번역: 도구를 그대로 쓴다. 대신 21장을 먼저 영어로 집필해야 하고, 그동안 한국어판은 "번역 대기"가 된다. (B) 한국어 정본 + 영어 번역: 지금 원고를 살리지만 `translation.py`, `korean_site.py`, `korean-translation` 워크플로의 방향과 정규식을 뒤집어야 한다. PL과 diff가 커진다. | PL의 "있는 그대로" 원칙을 따르려면 A다. 단, 장 구조 재작성(§5)과 영어 집필을 한 번에 하는 계획이 필요하다. |
| 2 | **공개 여부와 게시처** | 저장소는 현재 PRIVATE이고 Pages와 Discussions가 꺼져 있다. PL은 PUBLIC이고 Pages와 Discussions를 쓴다. (A) 공개 전환 + Pages: PL 흐름을 모두 쓸 수 있다. 이 경우 원서 이용 조건을 먼저 확인해야 한다(`docs/curriculum.md`: P 무료본의 번역·재배포 포괄 허가 미확인, N 판권면의 서면 허가 요구, T의 MIT Press 절차). 본문 인용과 그림 재현이 없는지 점검한다. (B) 비공개 유지 + Pages: GitHub 문서상 비공개 저장소의 Pages는 유료 요금제가 필요하고, 접근 제어는 Enterprise Cloud에서만 된다(이 계정의 요금제는 확인하지 못함). (C) 비공개 + 게시 없음: 작성 창, Discussions 패널, 게시 확인, reader-feedback 일부가 협업자 전용이 되고 독자 의견 흐름이 사실상 없다. | A가 PL과 가장 가깝다. 공개 전 원서 인용 점검을 별도 작업으로 둔다. |
| 3 | **AI 비밀값과 예산** | `ANTHROPIC_API_KEY`가 필수다. 전용 GitHub App(새 slug)과 `TEXTBOOK_APP_CLIENT_ID`/`TEXTBOOK_APP_PRIVATE_KEY`가 필요하다. 실행당 USD 0.50–2.00, 일일 상한 6/6/12. PL은 8일 동안 USD 45.50을 썼다(#101). PL과 같은 키를 쓸지 별도 키를 쓸지도 정한다. | PL과 같은 상한으로 시작하고 `TEXTBOOK_AI_MODE=manual`로 켠 뒤 스모크 실행 후 `auto`로 바꾼다. |
| 4 | **#52–#54 정리와 기존 도구 철거** | #52·#53·#54를 닫고 추적 Issue #45·#46·#47을 이전 작업으로 다시 정의한다. main에 병합된 #48·#50·#51의 mkdocs 도구(`check_terms.py`, `review_index.py`, `chapter_reviews.json`, `check_course_table.py`, `paragraphs.py`, `paragraph_aliases.json`, `feedback.css`)와 `pilot.yml`, `tools/pilot.py`는 Verso 이전 PR에서 지운다. #48·#49의 원고 교정 내용은 보존한다. | 닫는다. |
| 5 | **학습자 Lean 파일의 위치** | (A) 이 저장소의 `start/`와 `Workbook/` 유지: 채점기와 한 저장소에 둔다. (B) PL처럼 별도 공개 실습 저장소(`pl-semantics-labs` 같은)로 분리: live.lean-lang.org 편집기와 Codespaces 링크를 쓸 수 있다. 저장소가 비공개이면 브라우저 편집기 연동은 불가능하다. | 결정 2가 공개(A)이면 이 저장소에 둔다. 1–6장 자족 장에만 편집기를 붙인다. live.lean-lang.org에 `lean-v4.36.0` 프로젝트가 있는지 먼저 확인한다. |
| 6 | **세미나 운영 여부** | 운영하면 장마다 "세미나 읽기" 절, `seminar-brief`, Discussions 장 스레드를 가져온다. 개인 학습용이면 기존 학습 기록 Issue(#1–#38 중 21개)를 정리하고 장 끝에 짧은 복기 절만 둔다. | 소유자 결정. |
| 7 | **기본 브랜치와 하드코딩된 식별자** | PL 스크립트와 워크플로에는 `curriculum-v1.2`, `Maokami/programming-languages`, `maokami-pl-textbook`, Issue #27·#6, Discussion #1, 장 수 38이 박혀 있다. 이 교재는 `main`, 21장이다. | 복제 PR에서 한 번에 치환하고 `grep`으로 남은 것이 없는지 검사하는 테스트를 추가한다. |
| 8 | **템플릿 프로필 전환** | `.copier-answers.yml`을 `profile: static-pages`(v0.3.0)에서 `verso-translated`로 바꾸고 `chapter_count: 21`, `lean_module`을 지정한다. `copier update`로 관리 파일 6개를 다시 생성한다. | 전환한다. Lean 모듈 이름(`DTBook`)을 정한다. |
| 9 | **사이트 안 접수(PL #111)** | Cloudflare Worker, Turnstile, Issues 전용 App이 필요하다. PL에서도 공개 전환은 아직 확인되지 않았다(PR 본문). 비공개 저장소라면 GitHub 계정이 없는 독자의 유일한 접수 경로가 된다. | 1단계 이전에서는 제외하고, 공개 여부가 정해진 뒤 판단한다. |
| 10 | **Lean·Verso 버전** | 이 교재는 v4.36.0이고 PL은 v4.35.0이다. Verso `v4.36.0` 태그는 있다(`6674cf83`). gh-aw는 PL과 같은 v1.2.2로 고정한다. | 4.36.0을 유지한다. PL과 버전을 맞출 필요는 없다. |
| 11 | **장 재작성의 순서** | (A) 먼저 원고 내용을 그대로 Verso로 옮기고(기계적 이전), 장 패턴(§5)은 장별 PR로 재작성한다. PL의 #84·#103 방식이다. (B) 이전과 재작성을 함께 한다. | A. 이전 PR의 diff를 "형식만 바뀜"으로 검토할 수 있다. |

### 확인하지 못한 사실

- 로컬 PL clone은 `f3edbf0`(#109)이다. 원격 기본 브랜치 `2ae8cd28`은 9커밋 앞서 있다(#110 Template drift, #111 사이트 안 접수, #107 3장 번역). 이 차이는 `gh api compare`와 `gh pr view`로 읽었다.
- `sonnet`과 `haiku` 별칭이 가리키는 정확한 모델 ID, PL 저장소의 실제 secret·variable·branch protection 설정. 운영 문서의 12-03 기록만 근거로 삼았다.
- `gh aw compile` 결과가 저장소 원격 이름에 따라 달라지는지.
- gh-aw 에이전트 샌드박스에서 Lean·Lake를 설치해 실행할 수 있는지. PL 기록상 에이전트 환경에는 lake가 없었다.
- live.lean-lang.org에 `lean-v4.36.0` 프로젝트가 있는지.
- 이 계정의 GitHub 요금제(비공개 저장소 Pages 가능 여부). `pull_request_target` 정책은 공개 전환 뒤 적용됨을 확인했고 트리거를 바꿨다.
- #52–#54는 diff를 읽어 판단했다. 실행해 보지는 않았다.

## 8. 리드 판단 (이 문서를 받아 확정한 이전 방식)

위 대조는 Opus subagent가 작성했다. 리드가 검토해 아래와 같이 확정했다. 위 표와 다른 경우에는 이 절이 우선한다.

| 항목 | 위 표의 제안 | 확정 | 이유 |
|---|---|---|---|
| 정본 언어 | 소유자 결정 1 | **영어 정본 `verso/DTBook/ChNN.lean` + 한국어 `verso/DTBook/Translations/ChNN.lean`**. 기본값으로 진행하고 소유자에게 묻는다. | PL의 번역 검사(`translation.py`), 번역 workflow(`korean-translation.md`), 병합 게이트가 영어→한국어 방향을 전제한다. 한국어 정본으로 바꾸면 이 자동화를 거꾸로 다시 만들어야 한다. |
| Lean 코드 위치 | `DTBook/Workbook/<Unit>.lean` 별도 모듈 | **장 원고 안의 ```lean 블록**. 정의는 남기고, 연습문제 진술은 `-keep` 블록(`sorry`)으로, 풀이는 Solutions 절의 같은 머리 선언으로 둔다. 뒤 장은 `import DTBook.ChMM`으로 앞 장의 풀이를 쓴다. | PL의 IMP는 본문과 별도인 형식화이지만, 이 교재는 Lean 코드가 곧 본문이다. 블록이 Verso 빌드에서 직접 elaboration되므로 "모든 Lean 코드가 Verso에서 검사된다"는 조건을 그대로 만족한다. v4.36.0에서 namespace 유지, `-keep`, 장 간 import가 동작함을 시험 문서로 확인했다. |
| 한국어판 import | — | 한국어 장은 `import DTBook.Translations.ChMM`으로 **평행 모듈 사슬**을 만든다. `check_pair`는 이 import 대응만 구조 차이로 허용한다. | 두 판이 같은 Lean 선언을 정의하므로, 한 판에서 다른 판의 모듈을 import하면 이름이 충돌한다. |
| 채점기(`tools/grade.py`, `check.py`, `checkpoints`) | 유지 | **Verso 검사로 대체**: (1) 공개 계약 `example`을 Solutions 절에 넣어 빌드가 풀이를 검사한다. (2) 빌드 때 장별 시작 파일을 생성해 `lean`으로 elaboration되는지 확인한다. (3) 연습문제 선언 머리와 풀이 선언 머리가 같은지 검사한다. (4) `verso/axiom_audit.py`가 영·한 장 모듈이 내보내는 모든 선언이 propext, Classical.choice, Quot.sound만 쓰는지 확인한다. 옛 `tools/Audit.lean`의 공리 검사에 해당하고, 풀이를 `sorry`로 바꾼 변이는 실패한다. | 계약 검사와 시작 파일 검사가 Verso 빌드와 사이트 검사로 옮겨 가므로, 별도 mkdocs용 도구를 둘 이유가 없다. 학습자 제출을 판정하는 일은 Lean 편집기의 오류·`sorry` 표시가 대신한다. |
| Lean 실습 | 별도 공개 실습 저장소 필요(결정 5) | 빌드 때 시작 파일을 **페이지에 직접 넣어** live.lean-lang.org를 연다. 같은 파일을 사이트에서 내려받을 수도 있다. | PL은 공개 저장소에서 파일을 fetch하지만, 이 저장소는 비공개라 fetch할 수 없다. 코드를 URL에 담으면 공개 저장소가 없어도 된다. |
| 세미나 읽기 절, seminar-brief | 결정 6 | **두지 않는다.** 장 끝 절은 연습문제 / 해답과 더 읽을거리 / 출처와 형식화 세 개다. | 이 교재는 혼자 공부하는 실습집이고, 세미나 일정과 회차가 없다. |
| 장 번호 | — | 1–20장은 기존 순서를 유지한다. 보충 실험은 21장(보충)으로 둔다. | 기존 장 번호와 원서 대조표를 보존한다. |
| 옛 문단 주소(#51 `paragraph_aliases.json`, `solutions/<slug>/#p-…`) | 주소 보존 | **보존하지 않는다.** 새 주소는 `chapter-NN/#chNN-…` 형식이다. | 과거에 공개 Pages가 없었다. 옛 주소는 비공개 Issue와 CI artifact 링크에만 쓰였으므로 영향이 그 범위에 한정된다. PL `CH01_PUBLISHED_KEYS`처럼 고정할 공개 주소가 없다. |
| GitHub App·접수 Worker | 결정 3·9 | **PL 것을 공유한다**(owner 결정, item 131·132). 자동화 App `maokami-pl-textbook`, 접수 Worker `pl-reader-intake`·Turnstile 위젯·접수 App `maokami-pl-reader-intake`를 함께 쓰고, 이 저장소는 설치 범위 추가·변수 등록만 한다. Worker의 교재별 설정은 PL #116과 그 후속 변경에 의존한다. | 교재마다 App과 Worker를 새로 만들면 비밀값·배포·한도 관리가 교재 수만큼 늘어난다. |
| 기존 mkdocs·도구 | 철거 여부는 결정 4 | 이 PR에서 `mkdocs.yml`, `requirements.txt`, `docs/` 원고·힌트·풀이·시작 파일, `tools/`, `pilot.yml`을 제거한다. #52–#54는 건드리지 않는다. 닫을지는 소유자가 정한다. | Verso 원고가 같은 내용을 보존하고 검사하므로 두 파이프라인을 병행할 이유가 없다. |

### 8.1 공개 전환·vNext 플랫폼 이후 확정 사항 (#69)

저장소와 GitHub Pages(`https://maokami.github.io/lean4-dependent-types/`)가 공개로 전환되고 4부 11장(v2) 체제와 `textbook-template` v0.8.0 리더 플랫폼이 정착하면서, 비공개 전제로 보류했던 [#69](https://github.com/Maokami/lean4-dependent-types/issues/69)의 세 항목은 다음과 같이 정리되었다.

1. **Lean 편집기와 URL 길이 한계 해소:** 구형 `verso/static/workbook.js`(비공개 저장소를 우회하려고 시작 파일 전문을 `live.lean-lang.org` URL 해시에 싣던 스크립트)는 은퇴했다(`verso/check_study.py`가 부재를 강제). 공개 사이트는 장별 독립 시트(`lean/chapter-NN-{exercise,homework,solutions}.lean`, 한국어 주석판 `lean/ko/…`)와 워크북 디스크립터(`workbooks/chapter-NN-{exercise,homework}-{en,ko}.json`)를 정적 파일로 서빙하고, `static/workbook-views.mjs`·`static/workbook-drafts.mjs`·`static/workbook.html`이 동일 출처 `fetch`로 시트를 읽어 IndexedDB에 초안을 자동 저장한 뒤 `lean4web` Playground iframe에 `postMessage`로 전달한다. 따라서 의존 정의가 펼쳐진 후반부 장에서도 URL 길이 한계가 사라졌다.
2. **독자 의견·질문 경로의 공개 기준 정리:** 비공개 저장소 전제 문구와 구형 giscus 장 토론 임베드를 정리했다. 공개 Pages 독자는 GitHub 계정 없이 인페이지 `composer.js` → 공유 `pl-reader-intake` Worker(`maokami-pl-reader-intake[bot]`)로 질문·정정 Issue를 제출하거나, 공개 GitHub Issues(`question.md`, `correction.md`) 및 Discussions Q&A를 직접 열 수 있다. 공개 질문·답변은 `verso/review_index.py`와 `static/reader.js`가 정적 4상태 카드로 렌더링한다.
3. **구판 학습 기록과 장 토론 범위:** 세미나 읽기 절·`seminar-brief`·giscus 장 스레드는 두지 않는다는 결정을 유지한다. 4부 11장 새 판(`v2`)이 옛 21장(`v1`) 구성을 대체했으며, 구판(`edition: v1`) `study log` Issue 일괄 종료 시점은 저장소 소유자(owner) 판단으로 관리한다.

모델 사용: 이 대조 문서는 Opus(subagent)가 작성했고 리드(Opus)가 검토했다.
