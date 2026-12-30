# 《만들며 배우는 의존 타입》 집필 및 편집 스타일 가이드 (v2)

이 문서는 *Dependent Types by Construction* (영문 정본)과 《만들며 배우는 의존 타입》 (한국어판)의 모든 장(`Ch01`–`Ch11`), 부 도입(`Part1Intro`–`Part4Intro`), 서문(`DTBook.lean` / `Translations/home.html`), 용어집(`Glossary.lean` / `Translations/Glossary.lean`), 출처(`Sources.lean` / `Translations/Sources.lean`), 다이어그램(`DTBook/Diagrams/`), 연습 시트(`DTBook/Sheets/`)를 집필·개정할 때 반드시 준수해야 하는 구체적 규칙을 정의한다.

---

## 1. 장 상단 4단 오리엔테이션 (Chapter-Top 4-Layer Orientation)

모든 장(`Ch01.lean` ~ `Ch11.lean` 및 한국어 대응본)은 제목 바로 아래에 다음 4개 층을 **정확히 이 순서대로** 배치한다.

### 1.1 `:::chapterGuide` 3문장 길잡이 카드

라벨을 책 전체에서 통일한다(`Map position.`, `먼저 읽을 곳.` 등 구형 라벨 금지).

- **1행 (`*In this chapter.*` / `*이 장에서.*`)**: 이 장이 새로 도입하는 문법·판단·알고리즘과 핵심 도달 정리를 한두 문장으로 요약한다.
- **2행**:
  - 장이 직전 장의 표현력·검증 한계를 직접 돌파하는 경우: `*Limit of Chapter N.*` / `*N장의 한계.*` (예: 2장~9장).
  - 여러 앞선 장의 도구를 결합해 새로운 축을 여는 경우: `*Prerequisites.*` / `*선수 지식.*` (예: 1장, 10장, 11장).
- **3행 (`*Next.*` / `*이어지는 내용.*`)**: 이 장의 정의·보조정리가 다음 장(또는 다음 부/전체 보증 사다리)에서 어디에 쓰이는지 명시하고 내부 링크로 연결한다.

### 1.2 조용한 1줄 Lean 4 메타데이터 (`p.lean-meta`)

`:::chapterGuide` 바로 아래에 `*Lean 4* · ...` (국문도 `*Lean 4* · ...`)로 시작하는 단일 문단을 둔다. `polish.py`가 이 문단에 자동으로 `class="lean-meta"`를 부여한다.

- 포함 요소: 이 장의 보조 모듈 링크(`[DTBook.Demo.ChNN](lean/ChNN.html)` 등) 및 독립 실행 시트 3종(`[exercise](lean/chapter-NN-exercise.lean)` / `[연습](lean/ko/chapter-NN-exercise.lean)`, `homework`/`과제`, `solutions`/`해답`).

### 1.3 `:::keyTerms` 4열 핵심 용어 요약 카드

`p.lean-meta` 바로 아래, 첫 번째 `# N.1 ...` 절 제목 앞에 `:::keyTerms` 블록을 배치한다.

- 각 행은 `용어 링크 | 기호($...$) | 한 줄 핵심 의미 | 첫 등장 절 링크`의 4열 파이프(`|`) 형식으로 작성한다.
- 용어 링크는 반드시 `Glossary.lean`의 정규 앵커(`glossary/index.html#term-<slug>` 또는 국문 `ko/glossary/index.html#term-<slug>`)를 가리켜야 한다(`check_study.py`가 모든 링크와 앵커 존재 여부를 전수 검사함).
- 한 장당 4~7개의 핵심 개념을 엄선한다.

### 1.4 구체적 손계산 도입절 (`§N.1`)

첫 번째 절(`# N.1 ...`)은 추상적 문법 선언으로 바로 시작하지 않고, **모드 의존 신호 판독기 스레드의 구체적인 항**을 손으로 한 단계씩 계산하거나 기존 규칙이 어디서 막히는지 직접 보여 준 뒤 형식 정의로 넘어간다.

---

## 2. 6단계 수학적 서술 표준 (6-Stage Mathematical Exposition)

각 장의 핵심 개념과 정리는 다음 6단계를 빠짐없이 갖춘다.

1. **구체적 손계산과 동기 부여 (Concrete Hand Trace)**: 형식 문법을 도입하기 전에 작은 구체 항(예: `T(m)`, `read false true`, `moveReply b c refl r`, `Tuple 2`, `(λx. x) (0 : Nat)`)을 손으로 전개한다.
2. **형식 정의와 번호 붙은 수식 해부 (`:::annotatedFormula`)**:
   - 모든 핵심 정의·보조정리·정리·따름정리·예제는 `*Definition N.k (...).*` / `*정의 N.k (...).*` 형식으로 일관되게 번호 매긴다.
   - 각 장의 대표 판단 규칙이나 핵심 도식에는 `:::annotatedFormula` 콜아웃 상자를 두어 수식의 각 구성 요소(`1. ...`, `2. ...`, `3. ...`)가 맡는 역할(입력 대 출력, 바인더 깊이, 문맥 확장, 값 전제 등)을 해부한다.
3. **시각적 구조화 (`:::figureDiagram`)**:
   - 모든 장(`Ch01`–`Ch11`)은 최소 1개의 순수 Lean 4 이중언어 SVG v2 다이어그램(`:::figureDiagram "chNN-..."`)을 본문 적소에 포함한다.
   - 본문 문단에서 그림의 핵심 대비(예: 좌측 정상 경로 대 우측 포획/막힘/실패 경로)를 직접 지시하여 글과 그림이 서로 맞물리게 한다.
4. **명시적 증명 전략 (`*Proof strategy.*` / `*증명 전략.*`)**:
   - 주요 보조정리와 정리의 `*Proof.*` / `*증명.*` 앞에는 반드시 `*Proof strategy.*` / `*증명 전략.*`으로 시작하는 단락을 둔다.
   - 무엇에 대한 귀납법인지(항 구조, 파생 트리, 실행 단계, 연료 `fuel`), 왜 순진한 문장 그대로는 귀납 가정이 막히는지, 어떤 일반화(예: 단일 대입 대신 모든 문맥 사이의 동시 이름 변경/대입 `RenOK`/`SubOK`, 단일 항 대신 논리 관계식 `Good`, 닫힌 문맥 대신 임의의 적격 문맥)가 그 벽을 뚫는지 먼저 설명한다.
5. **단계별 종이 증명과 접이식 Lean 4 형식화 카드 (`:::disclosure`)**:
   - 본문에는 독자가 종이와 연필로 따라갈 수 있는 자족적인 수학적 증명을 제시한다.
   - 정리 제목에 `(Checked in Lean)` / `(Lean으로 검사됨)` 같은 군더더기 표기를 붙이지 않는다(`polish.py`가 금지함).
   - 대신 주요 정리 아래에 `:::disclosure "Lean 4 formalization · Namespace.decl"` / `:::disclosure "Lean 4 형식화 · Namespace.decl"` 접이식 카드를 두어 Lean 증명 전략 요약과 `[View full proof](lean/ChNN.html#decl)` / `[전체 증명 보기](lean/ChNN.html#decl)` 링크를 제공한다.
6. **반례·경계 분석과 칠판 증명 연습 (`::::proofExercise`)**:
   - 전제를 하나 뺐을 때 무엇이 무너지는지(예: `If-Then`, `App-Shortcut`, `Snd-Shortcut`, `Refl-Shortcut`, 비적격 목표 타입 확인, 무주석 `λ`, 연료 부족)를 명시적인 반례나 경계 절로 다룬다.
   - 모든 장의 본문 말미(새 Lean 구문 요약 절 직전)에 `::::proofExercise` 칠판/종이 증명 연습을 1개 이상 두고, 그 안에 접이식 `:::disclosure`로 증명 개요/해답을 함께 제공하여 독학 독자와 세미나 참가자가 즉시 대조할 수 있게 한다.

---

## 3. 모든 장의 필수 개념 쌍 비교표 (`:::table +header`)

산문으로만 설명하면 헷갈리기 쉬운 인접 개념들은 반드시 **모든 장(1~11장)** 에서 최소 1개 이상의 `:::table +header` 개념 쌍 비교표로 정리한다(장 말미의 Lean 구문 요약표와는 별도의 개념 비교표여야 한다).

| 장 | 필수 개념 쌍 비교표 주제 |
| :--- | :--- |
| **1장** | 추론 규칙·귀납적 관계(`IfStep`) 대 재귀 계산 함수(`step : Tm → Option Tm`) — 결정성, 명세 대 실행, 대응 정리 |
| **2장** | 이름 붙은 변수($\alpha$-동치) 대 de Bruijn 인덱스(`ren`/`up`, `sub`/`lift`) 및 값(`Value`)·환원 가능 항·막힌 항(`Stuck`) |
| **3장** | 진행(`progress`) 대 보존(`preservation`), 그리고 타입 안전성($\neg\mathsf{Stuck}$) 대 종료성($\mathsf{Halts}$, 논리 관계식 `Good`) |
| **4장** | 값 수준 실행(`→ᵥ`) 대 타입 수준 정의적 변환(`≡`) — 방향성, 바인더 내부 환원, 값 전제, `Has.conv`에서의 역할 |
| **5장** | 단순 함수 타입 `A → B` 및 단순 `if` 대 의존 함수 타입 `Π(x : A), B` 및 의존 동기 `if ... return z.P` |
| **6장** | 단순 곱 `A × B` 대 의존 순서쌍 `Σ(x : A), B` (그리고 대상 언어의 $\eta$ 없는 `Σ` 대 Lean `Sigma`/`structure`의 $\eta$ 법칙) |
| **7장** | 정의적 변환 `A ≡ B` (`Has.conv`, 무증거 자동 교체) 대 명제적 등식 `h : Id_A(a, b)` (`transport[P] h r`, 런타임 증거 항) |
| **8장** | 타입 합성 `Γ ⊢ t ⇒ A` (상향 출력) 대 타입 확인 `Γ ⊢ t ⇐ A` (하향 입력) — 도입/제거 형태 정렬과 타입 주석 위치 |
| **9장** | 검사기의 3갈래 응답(`.ok` / `.mismatch` / `.exhausted`) — 건전성 보증, 비동치 보증(11장), 연료·주석 불완전성 한계 |
| **10장** | 상수 동기를 쓰는 값/타입 재귀(`P = Nat`, 큰 제거 `P = U₀`) 대 변수에 의존하는 귀납 증명(`P(z) = Id_Nat(0+z, z)`) |
| **11장** | 단일 단계 실행(`→ᵥ`) · 병렬 환원(`⇒`) · 다단계 환원(`⇒*`) · 변환(`≡`)의 역할 비교, 그리고 1부 STLC 안전성 사슬 대 4부 의존 타입 안전성 사슬 |

---

## 4. 영·한 Lockstep 번역 및 용어 정합성 규칙

1. **줄 단위(Unit-by-Unit) 구조 일치 (`verso/translation.py`)**:
   - 한국어 파일 상단의 2줄 지문 헤더(`-- English SHA-256:`, `-- Terminology SHA-256:`)를 제외한 모든 비공백 줄은 영어 원고와 1:1로 대응해야 한다.
   - Verso 블록 지시자(`:::chapterGuide`, `:::keyTerms`, `:::annotatedFormula`, `:::figureDiagram "..."`, `::::proofExercise`, `:::disclosure`, `:::table +header`, `%%%`), 제목 단계(`#`, `##`), 목록 접두사, 인라인 코드, Lean 코드 블록, 수식(`$...$`, `$$...$$`), 정리 번호(`N.k`), 결과 종류(`Definition`↔`정의`, `Lemma`↔`보조정리`, `Theorem`↔`정리`, `Corollary`↔`따름정리`, `Example`↔`예`)가 정확히 일치해야 한다.
   - 한국어 원고 내부 링크 중 용어집·출처·부 도입 등 국문 페이지가 존재하는 경로는 국문 판본과 정합하게 연결하고 `translation.py` 및 `check_study.py`의 전수 링크 검사를 통과해야 한다.
2. **용어 단일 진실 공급원 (`Glossary.lean` + `Translations/Glossary.lean` + `term-evidence.json`)**:
   - 새 핵심 용어를 도입할 때는 반드시 `Glossary.lean`, `Translations/Glossary.lean`, `term-evidence.json`을 함께 갱신한다.
   - 번역투 직역 대신 자연스럽고 정확한 한국어 수학 산문을 쓴다(예: *by structural induction on $t$* → “$t$에 대한 구조 귀납법으로 증명한다”, *vacuously* → “공허하게 성립한다”, *weak head normal form* → “약머리 정규형”, *complete development* → “완전 전개”).

---

## 5. 순수 Lean 4 이중언어 접근성 SVG 다이어그램 v2 규칙

모든 교과서 도판은 외부 이미지가 아니라 `verso/DTBook/Diagrams/` 아래의 순수 Lean 4 코드로 생성하여 컴파일 타임에 타입 검사를 받는다.

- **캔버스 및 타이포그래피**: 기본 폭 `680` 단위 `viewBox`, 본문·라벨은 SIL OFL `PretendardVariable.woff2`, 코드·수식 기호는 `JuliaMono-Regular.woff2` / `JuliaMono-Bold.woff2`를 `@font-face`로 참조한다.
- **접근성 및 ID 네임스페이스 (`diagram_ids.py`)**: `<figure class="pl-figure syntax-figure" data-diagram="<id>">` 내부의 모든 `id` 속성(`<title>`, `<desc>`, `<marker>`, `<input>` 등)은 반드시 `<id>-` 접두사로 시작해야 한다.
- **테마 및 매체 적응**: CSS 변수(`--dv2-bg`, `--dv2-surface`, `--dv2-ink`, `--dv2-accent`, `--dv2-blue`, `--dv2-amber`, `--dv2-rose` 등)를 통해 라이트 모드, `html[data-textbook-dark]` 다크 모드, `@media print` 흑백/고선명 인쇄, `@media (forced-colors: active)` 고대비 모드를 모두 지원한다.
- **무JS 상호작용 (`traceChoices`)**: 8장(양방향 타입 검사 추적)과 11장(병렬 환원 합류성 다이아몬드 및 안전성 사슬)처럼 단계별 상태 전이가 핵심인 도판은 자바스크립트 없이 순수 CSS `:has(#id:checked)`로 동작하는 라디오 스텝퍼를 제공하며, 인쇄 시에는 핵심 요약 단계가 깔끔하게 출력되도록 설계한다.
