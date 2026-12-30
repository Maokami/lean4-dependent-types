# 《만들며 배우는 의존 타입》 커리큘럼 설계서 (2판 플랫폼 · 4부 11장)

이 문서는 *Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4* (한국어판: 《만들며 배우는 의존 타입: 단순 언어에서 Lean 4로 검증한 타입 검사기까지》)의 전체 교육과정 설계, 6대 핵심 원칙, 3단계 안내 지도, 보증 사다리(Guarantee Ladder), 4개 독서 경로, 그리고 자매 교재 《프로그래밍 언어》(`programming-languages`)와의 연계를 정의하는 정본 문서다.

---

## 1. 커리큘럼의 목표와 중심 질문

의존 타입(dependent types)을 처음 배우는 독자는 흔히 두 가지 벽에 부딪힌다. 하나는 추상적인 추론 규칙 묶음($\Pi$, $\Sigma$, $\mathsf{Id}$, 세계 계층 $\mathcal{U}_i$, 정의적 변환 $\equiv$)이 **왜 그런 전제를 요구하는지** 공학적 동기가 보이지 않는다는 점이고, 다른 하나는 종이 위의 선언적 규칙과 실제 타입 검사기 구현(약머리 정규형 `whnf`, 연료 제한 비교 `compare`, 양방향 합성 $\Rightarrow$ 및 확인 $\Leftarrow$) 사이의 **간극**이다.

이 책은 작은 실행 언어에서 출발하여 의존 타입 언어의 구문, 의미론, 양방향 타입 검사기, 그리고 합류성(confluence)을 통한 실행 안전성까지 **모든 정의와 정리를 Lean 4로 직접 건설하고 기계적으로 검증**함으로써 두 벽을 동시에 넘는다.

교재 전체를 관통하는 중심 질문은 하나다.

> **“반환 타입이 실행 시점의 값에 의존하는 프로그램을 어떻게 명세하고, 유한한 알고리즘으로 검사하며, 합격한 프로그램이 절대 막히지 않음(execution safety)을 끝까지 보장할 것인가?”**

---

## 2. 6대 커리큘럼 설계 원칙

자매 교재 《프로그래밍 언어》의 6대 설계 원칙을 의존 타입 이론과 타입 검사기 검증의 고유한 구조에 맞추어 다음과 같이 적용한다.

### 원칙 1. 하나의 관통 공학 스레드 (Single Running Engineering Thread)

매 장마다 일회성 장난감 예제를 새로 만들지 않고, **모드 의존 신호 판독기(mode-dependent signal reader)** 라는 하나의 공학적 예제를 1장부터 11장까지 점진적으로 확장한다.

| 단계 | 장 | 신호 판독기 스레드의 진화 | 새로 등장하는 형식 장치 |
| :--- | :--- | :--- | :--- |
| 1단계 | 1–3장 | 모드 스위치 `m = if false then false else true`, 비트 반전기 `flip = λx. if x then false else true` | 추상 구문, 작은 걸음 의미론, de Bruijn 인덱스(`ren`/`lift`/`sub`), 진행·보존·종료(`Good`) |
| 2단계 | 4장 | 모드별 응답 규격 `T(b) = if b then Bool else (Bool → Bool)` | 단일 표현식 문법 `Dep.E`, 세계 계층 $\mathcal{U}_i$, 정의적 변환 `≡`, 변환 규칙 `Conv` |
| 3단계 | 5장 | 하나의 판독기 `read = λb. if b return z.T(z) then true else flip : Π(b : Bool), T(b)` | 의존 함수 타입 $\Pi(x:A), B$, 의존 분기 동기(motive) `z.P`, 문맥 적격성 `WF Γ` |
| 4단계 | 6장 | 자기 서술 패킷 `Packet = Σ(b : Bool), T(b)` 및 소비기 `consume : Packet → Bool` | 의존 순서쌍 타입 $\Sigma(x:A), B$, `fst p`에 의존하는 제2 사영 `snd p : B[fst p/x]` |
| 5단계 | 7장 | 모드 변경 증거에 따른 응답 수송 `moveReply : Πb c. Πh : Id Bool b c. T(b) → T(c)` | 명제적 정체성 타입 $\mathsf{Id}_A(a, b)$, `refl`, `transport[P] h r`와 `Transport-Refl` 계산 |
| 6단계 | 8–9장 | 주석 달린 호출 `(read : Πb:Bool. T(b)) false true`의 자동 타입 검사와 건전성 복원 | 양방향 합성 `⇒` / 확인 `⇐`, `whnf`, 연료 제한 `compare`, 인증서 `Certificate`, 건전성 보장 지도 |
| 7단계 | 10장 | 길이 의존 튜플 `Tuple : Nat → U₀` 및 열린 항 위의 귀납 증명 `zeroPlus : Πn:Nat. Id Nat (0+n) n` | 자연수 `Nat`, 큰 제거와 의존 귀납을 통합하는 `natrec[z.P] b (k r. s) t` |
| 8단계 | 11장 | 검사기가 승인한 닫힌 의존 프로그램의 실행 안전성 `check_safe` 및 `mismatch` 거부 정당화 | 병렬 환원 `⇒`, 완전 전개 `cd`, Church–Rosser 합류성, $\Pi$-단사성, 의존 진행·보존 정리 |

### 원칙 2. 3단계 안내 지도 (3-Level Navigation Map)

독자가 세밀한 de Bruijn 인덱스 계산이나 귀납 가정 일반화 속에서도 전체 지형에서 현재 위치를 잃지 않도록 3단계 안내 지도를 제공한다.

1. **1단계 — 서문(Preface / Home)**: 구체적인 신호 판독기 손계산으로 의존 타입의 필요성을 제시하고, **표 P.1(의존 타입 보증 사다리)**, **4개 독서 경로**, **표 P.2(4부 구성과 핵심 질문)** 를 통해 책 전체의 지도를 펼친다.
2. **2단계 — 4개 부 도입 페이지 (`part-1` ~ `part-4`)**: 각 부가 시작되기 전에 독립 페이지(`number := false`)를 두어 해당 부의 중심 질문, 장별 선수·후속 의존 관계 행렬(`●`/`○`), 판단 형태 진화표, 핵심 증명 기법 비교표를 제시한다.
3. **3단계 — 모든 장 상단의 4단 오리엔테이션 (Ch 01–11 공통)**:
   - `:::chapterGuide` 3문장 카드 (`*In this chapter.*` / `*이 장에서.*`, `*Prerequisites.*` 또는 `*Limit of Chapter N.*` / `*선수 지식.*` 또는 `*N장의 한계.*`, `*Next.*` / `*이어지는 내용.*`),
   - 조용한 1줄 Lean 4 모듈 및 시트 메타데이터 (`p.lean-meta`),
   - `:::keyTerms` 4열 핵심 용어 카드 (`Term | Symbol | Meaning | First use`, 용어집 및 인라인 팝오버와 연동),
   - 형식 정의에 앞선 구체적인 신호 판독기 손계산 도입절.

### 원칙 3. 의존 타입 보증 사다리 (The Dependent Type Guarantee Ladder)

이 책은 기능 나열이 아니라 **보증의 강도(strength of guarantee)** 가 단계적으로 올라가는 사다리로 설계되어 있다.

- **1단 (단순 타입 안전성, 1–3장)**: 타입과 항이 분리된 단순 언어에서 $\vdash t : A$이면 실행이 절대 막히지 않고($\neg\mathsf{Stuck}$), 모든 정타입 닫힌 항이 값으로 종료한다($\mathsf{Halts}$). 그러나 반환 타입이 입력 값에 따라 달라질 수 없다.
- **2단 (계산하는 타입과 문맥 의존성, 4–5장)**: 타입과 항이 단일 문법 `Dep.E`로 통합되고 `T(m) ≡ Bool`처럼 타입이 계산된다. $\Pi(x:A), B$와 의존 `if ... return z.P`가 값 의존 반환 타입을 표현하며, 동시 대입 보조정리(`Has.subst`)가 항과 타입 양쪽에 동시에 작용한다.
- **3단 (의존 데이터와 명제적 등식 수송, 6–7장)**: $\Sigma(x:A), B$가 태그와 의존 페이로드를 하나의 값으로 묶고, $\mathsf{Id}_A(a,b)$와 `transport`가 계산만으로 닫히지 않는 열린 변수 사이의 등식 증거를 따라 값을 수송한다.
- **4단 (유한 양방향 검사기와 건전성 보장 지도, 8–9장)**: 비결정적인 `Conv`와 문맥 적격성 규칙을 양방향 합성(`⇒`)·확인(`⇐`)과 연료 제한 `whnf`/`compare` 알고리즘으로 구현하고, 검사기가 `.ok`를 반환하면 선언적 정타입성(`WF Γ` 및 `Has Γ t A`)이 성립함을 증명한다(`infer_ok`, `check_ok`). 동시에 연료 소진(`.exhausted`)과 불일치(`.mismatch`)를 정직하게 구분한다.
- **5단 (자연수 귀납과 합류성 기반 실행 안전성, 10–11장)**: `natrec`으로 타입 수준 재귀(`Tuple`)와 명제 수준 귀납(`zeroPlus`)을 단일 제거자로 통합하고, Takahashi 완전 전개(`cd`)를 통한 병렬 환원 합류성으로 $\equiv$와 공통 환원 가능성($\Leftrightarrow_{\Rightarrow^*}$)을 연결하여 $\Pi$-단사성, 머리 생성자 분리, 의존 진행·보존 정리, 그리고 검사기 승인 프로그램의 최종 실행 안전성(`check_safe`)을 완성한다.

### 원칙 4. 핵심 메타이론의 본문 통합 (No Banishment of Core Metatheory)

의존 타입에서 가장 어렵지만 결정적인 증명들—포획 회피 동시 대입(`HasType.subst`, `Has.subst`), 논리 관계식 종료 증명(`Good`, `fundamental`), 잘못된 지름길 규칙의 반례(`If-Then`, `App-Shortcut`, `Snd-Shortcut`, `Refl-Shortcut`), 알고리즘적 목표 타입 적격성 복원, 그리고 병렬 환원 합류성을 통한 $\Pi$-단사성과 의존 보존 정리—을 부록이나 외부 참고문헌으로 미루지 않고 본문 안에서 **증명 전략(`*Proof strategy.*`) → 단계별 증명 → 접이식 Lean 4 형식화 카드** 순서로 정면에서 다룬다.

### 원칙 5. 선언적 명세와 알고리즘적 검사기의 분리 및 양방향 경계 명시

선언적 타입 체계(`Has`, `Conv`, `WF`)는 *무엇이 정타입인가*를 정의하고, 양방향 타입 검사기(`Check.infer`, `Check.check`, `compare`, `whnf`)는 *어떻게 유한 시간 안에 판정하는가*를 정의한다. 교재는 두 층을 섞지 않으며, 매 단계에서 다음 두 방향의 경계를 모두 밝힌다.

- **건전성(Soundness)**: 검사기가 `.ok`를 반환하면 선언적 파생이 반드시 존재한다(9장 `infer_ok`/`check_ok`), 검사기가 `.mismatch`를 반환하면 두 표현식은 실제로 비동치다(11장 `compare_mismatch_correct`).
- **완전성 한계와 범위(Completeness & Scope Limits)**: 주석 없는 람다 `(λx. x) true`는 합성에 실패하고, 유한 연료 소진 `.exhausted`는 비동치의 증거가 아니며, 엄격 양수성(strict positivity)이나 종료 검사를 강제하지 않는 대상 언어의 정규화 한계가 어디에 있는지 반례와 함께 명시한다.

### 원칙 6. 영·한 100% Lockstep · 순수 Lean 4 이중언어 SVG v2 · 독립 실행 시트

- **영문 정본 + 한국어 1:1 Lockstep**: 영어 원고(`verso/DTBook/ChNN.lean`)와 한국어 번역본(`verso/DTBook/Translations/ChNN.lean`)은 모든 Lean 코드 블록, 수식, 문단 구조, 정리 번호, 다이어그램, 표, 연습문제를 1:1로 공유하며 SHA-256 지문과 `term-evidence.json` / `Glossary.lean` 단일 진실 공급원(SSOT)으로 검증된다.
- **순수 Lean 4 이중언어 접근성 SVG 다이어그램 v2 (`DTBook/Diagrams/`)**: 1장부터 11장까지 모든 장에 핵심 개념을 시각화하는 맞춤형 이중언어 SVG 다이어그램(다크 모드·인쇄·고대비 모드 지원, 8장과 11장에는 자바스크립트 없이 동작하는 CSS 라디오 단계별 추적기 포함)을 수록한다.
- **독립 실행 시트와 브라우저 워크북**: 모든 장은 칠판/종이 증명 연습(`::::proofExercise`)과 함께 독립 실행 가능한 Lean 4 시트 3종(`Exercise.lean`, `Homework.lean`, `Solutions.lean` — 영·한 각 33개) 및 브라우저 내장 워크북(`workbook-views.mjs`, IndexedDB 자동 저장 및 다중 탭 동기화)을 제공한다.

---

## 3. 4부 11장 전체 구조와 핵심 질문

| 부 | 장 | 영문 제목 / 국문 제목 | 핵심 질문과 도달 정리 |
| :--- | :--- | :--- | :--- |
| **Part 1**<br>단순 언어와 타입 안전성 | **1장** | *Rules and Proofs in Lean 4*<br>Lean 4의 규칙과 증명 | 추론 규칙과 귀납적 술어는 어떻게 대응하며, 결정적 작은 걸음 계산기는 어떻게 검증하는가? (`step_complete`, `IfStep` 비결정성 반례) |
| | **2장** | *Functions, Binding, and Small-Step Semantics*<br>함수, 바인딩, 작은 걸음 의미론 | 이름 포획 없이 바인딩과 $\beta$-환원을 어떻게 표현할 것인가? (`ren`/`up`, `sub`/`lift`, 값 호출 `Step`의 결정성 `step_deterministic`) |
| | **3장** | *Simple Types, Type Safety, and Termination*<br>단순 타입, 타입 안전성, 종료 | 단순 타입은 실행에 대해 무엇을 보장하며 무엇을 표현하지 못하는가? (`progress`, `preservation`, `type_safety`, Tait 논리 관계식 `normalize`) |
| **Part 2**<br>의존 타입 | **4장** | *Types That Compute: Universes and Conversion*<br>계산하는 타입: 세계와 변환 | 타입이 값에 따라 계산되려면 문법과 타입 규칙이 어떻게 바뀌어야 하는가? (`Dep.E`, $\mathcal{U}_i$, `Conv`, `Has.conv`, 단순 언어 매장 `embed_typed`) |
| | **5장** | *Dependent Functions ($\Pi$) and Contexts*<br>의존 함수($\Pi$)와 문맥 | 반환 타입이 인자 값에 의존할 때 적용 규칙과 문맥은 어떻게 일반화되는가? (`Π`, 의존 `if`, `WF Γ`, 항·타입 동시 대입 `Has.subst`, `App-Shortcut` 반례) |
| | **6장** | *Dependent Pairs ($\Sigma$)*<br>의존 순서쌍($\Sigma$) | 태그 값과 그 태그에 의존하는 페이로드를 어떻게 하나의 데이터로 묶고 분해하는가? (`Σ`, `fst`, `snd : B[fst p/x]`, `Packet`/`consume`, $\eta$ 유무 비교) |
| | **7장** | *Propositional Equality ($\mathsf{Id}$) and Transport*<br>명제적 등식($\mathsf{Id}$)과 수송 | 계산만으로 같아지지 않는 열린 두 항의 등식을 어떻게 타입으로 표현하고 활용하는가? (`Id`, `refl`, `transport`, `Transport-Refl`, 4가지 같음의 비교) |
| **Part 3**<br>양방향 타입 검사기 | **8장** | *A Bidirectional Type Checker*<br>양방향 타입 검사기 | 임의의 변환 규칙이 있는 의존 타입 체계를 어떻게 유한한 알고리즘으로 검사하는가? (`⇒` 합성 / `⇐` 확인, 연료 제한 `whnf`·`compare`, 인증서 `Certificate`, 3갈래 `Result`) |
| | **9장** | *Soundness of the Type Checker*<br>타입 검사기의 건전성 | 검사기가 `.ok`를 반환했을 때 선언적 정타입성을 어떻게 복원하며, `.exhausted`와 `.mismatch`의 경계는 어디인가? (`compare_sound`, `infer_ok`, `check_ok`, 보장 지도) |
| **Part 4**<br>귀납법, 합류성, 실행 안전성 | **10장** | *Natural Numbers and Dependent Induction*<br>자연수와 의존 귀납법 | 데이터에 대한 재귀 함수, 타입 가족 계산, 귀납 증명은 어떻게 하나의 제거 규칙으로 통합되는가? (`Nat`, `natrec`, `Tuple`, `add`, 열린 등식 증명 `zeroPlus`) |
| | **11장** | *Confluence and Dependent Safety*<br>합류성과 의존 언어의 안전성 | 정의적 변환 `≡`이 서로 다른 머리 생성자를 섞지 않음을 어떻게 증명하여 의존 언어의 실행 안전성을 완성하는가? (`Par`, 완전 전개 `cd`, `confluent`, `pi_inj`, `check_safe`, `compare_mismatch_correct`) |

---

## 4. 4개 독서 경로 (Reading Paths)

독자의 배경과 목표에 따라 서문에서 다음 네 가지 경로를 안내한다.

1. **경로 A — 타입 검사기 최단 경로 (Quick Checker Tour, 6개 장)**:
   `1장 → 2장(§2.1–2.5) → 4장 → 5장 → 8장 → 9장`.
   바인딩의 세부 대수 증명과 $\Sigma$·$\mathsf{Id}$를 잠시 건너뛰고, 계산하는 타입과 $\Pi$ 타입에서 곧바로 양방향 타입 검사기와 건전성 정리까지 도달한다.
2. **경로 B — 의존 타입 이론 핵심 경로 (Type Theory Core, 8개 장)**:
   `1장 → 2장 → 3장(§3.1–3.5) → 4장 → 5장 → 6장 → 7장 → 10장`.
   $\Pi$, $\Sigma$, $\mathsf{Id}$, $\mathcal{U}_i$, `natrec`으로 이어지는 Martin-Löf 의존 타입 이론의 핵심 연결자와 계산 규칙, 그리고 Curry–Howard 명제-타입 대응을 체계적으로 익힌다.
3. **경로 C — 전 과정 기계화 검증 경로 (Full Mechanized Verification, 1–11장 완독)**:
   `1장 → 2장 → 3장 → 4장 → 5장 → 6장 → 7장 → 8장 → 9장 → 10장 → 11장`.
   단순 타입의 논리 관계식 종료 증명부터 의존 대입 보조정리, 양방향 검사기 건전성, Takahashi 병렬 환원 합류성, 최종 의존 실행 안전성(`check_safe`)과 비동치 거부 정당화(`compare_mismatch_correct`)까지 모든 Lean 4 증명을 완주한다.
4. **경로 D — 《프로그래밍 언어》 독자를 위한 연결 경로 (PL Series Bridge)**:
   자매 교재 《프로그래밍 언어》에서 추상 구문, 작은 걸음 의미론, de Bruijn 인덱스 또는 단순 타입 $\lambda$-계산법(STLC)을 이미 읽은 독자는 `1–3장`의 `:::keyTerms`와 Lean 4 구문 요약표만 빠르게 점검한 뒤 **`4장(계산하는 타입)`부터 곧바로 진입**하여 `4장 → 5장 → 6장 → 7장 → 8장 → 9장 → 10장 → 11장` 순서로 읽을 수 있다.

---

## 5. 1판(21장)과의 대응 및 주소 보존 정책

1판의 21개 짧은 장은 2판에서 4부 11장의 완결된 체제로 통합·확장되었다.

- `1–11장` 주소(`chapter-01/` ~ `chapter-11/`)는 현재 원고가 사용하며, 구판 문단 해시(`chNN-sK-...`)로 접근하면 `reader.js`가 1판 원고 아카이브 링크를 상단에 안내한다(`-v2-` 네임스페이스로 2판 문단 ID를 명확히 분리).
- 제거된 `12–21장` 주소(`chapter-12/` ~ `chapter-21/`)는 `editions.py:FIRST_EDITION_MOVED`를 통해 해당 내용을 인수한 2판 장(`5장`, `6장`, `7장`, `8장`, `9장`)과 1판 고정 커밋(`3ffd3062...`)으로 안내하는 영·한 정적 이동 안내 페이지를 유지하여 기존 외부 링크가 절대 깨지지 않도록 보장한다.
