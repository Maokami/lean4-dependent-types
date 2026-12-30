import DTBook.Disclosure
import DTBook.Translations.Glossary
import DTBook.Translations.Sources
import DTBook.Translations.Part1Intro
import DTBook.Translations.Part2Intro
import DTBook.Translations.Part3Intro
import DTBook.Translations.Part4Intro
import DTBook.Translations.Ch01
import DTBook.Translations.Ch02
import DTBook.Translations.Ch03
import DTBook.Translations.Ch04
import DTBook.Translations.Ch05
import DTBook.Translations.Ch06
import DTBook.Translations.Ch07
import DTBook.Translations.Ch08
import DTBook.Translations.Ch09
import DTBook.Translations.Ch10
import DTBook.Translations.Ch11

-- The complete Korean manuscript, rendered by MainKo.lean. Its preface mirrors Translations/home.html.
open Verso.Genre Manual

#doc (Manual) "만들며 배우는 의존 타입: 단순 타입 언어에서 검증된 타입 검사기까지" =>
%%%
shortTitle := "만들며 배우는 의존 타입"
tag := "dt-book-ko"
%%%

두 가지 모드로 동작하는 하드웨어나 프로토콜 신호 판독기를 생각해 보자. 모드 비트가 `true`(*즉시 모드*)일 때는 단일 `Bool` 측정값을 돌려주고, 모드 비트가 `false`(*질의 모드*)일 때는 변환 함수 `Bool → Bool`을 돌려준다.

$$`T(b) = \mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool} \to \mathsf{Bool}), \qquad \mathsf{read}\ b : T(b)`

반환 타입 자체가 실행 시점의 값으로부터 계산될 때, `read true`(`Bool` 값)나 `read false true`(돌려받은 함수를 다시 비트에 적용하는 호출)가 안전한지 실행 *전*에 검사할 수 있을까? 단순 타입 언어에서는 `read` 하나를 분류할 단일 타입이 존재하지 않는다. 이 책은 Lean 4로 의존 타입 언어를 처음부터 직접 건설하고, 연료로 제한된 양방향 타입 검사기를 구현한 뒤, 검사 통과가 컴파일 시점과 실행 시점에 무엇을 보장하는지 끝까지 기계적으로 증명한다.

:::firstExercise
*시트를 연다.* [elan](https://lean-lang.org/install/)을 설치한다. `chapter-01-exercise.lean`을 내려받거나(각 장 안의 브라우저 실습 워크북에서 바로 시작해도 된다) Lean 편집기나 텍스트 편집기로 연다. 내려받은 폴더에서 `elan run leanprover/lean4:v4.36.0 lean chapter-01-exercise.lean`을 실행하면 처음 실행할 때 elan이 고정된 도구 체인을 자동으로 내려받는다.

*연습 1.1을 푼다.* `composeTerm`을 찾는다. `a : A`, `f : A → B`, `g : B → C`가 주어졌을 때 `g`에는 어떤 인자를 넘겨야 할까? [1.4절](chapter-01/index.html#ch01-v2-s10)을 참고해 이 선언의 `sorry`를 증명항으로 바꾸고 명령을 다시 실행한다.

*결과를 읽는다.* `composeTerm`에서 `sorry`를 쓴다는 경고가 사라지고 아직 풀지 않은 문제의 경고만 남는다. 일부러 `g a`라고 적어 보면 `g`가 `B`를 기대하는 자리에 `A` 타입인 `a`가 왔다는 타입 오류를 확인할 수 있다. 확인한 뒤 원래 증명으로 되돌린다.
:::

*표 P.1 · 의존 타입 보증 사다리.* 각 부는 신호 판독기 예제를 구체적으로 유지한 채 표현력과 기계화 보증의 사다리를 한 단씩 올라간다.

:::table +header
*
  * 단계 및 해당 장
  * 신호 판독기 이정표
  * 핵심 판단과 알고리즘
  * 기계화 보증 (및 명시적 한계)
*
  * 1 · 단순 타입 ([1부](part-1/index.html), 1–3장)
  * 스위치 `m`과 반전기 `flip : Bool → Bool`
  * $`t \to_v u`, `ren`/`sub`, $`\Gamma \vdash t : A`, $`\mathrm{Good}_A(t)`
  * 결정성, `¬ Stuck`(`type_safety`), 종료 `Halts`(`normalize`); `read` 타이핑 불가
*
  * 2 · 계산하는 타입과 $`\Pi` ([2부](part-2/index.html), 4–5장)
  * $`T(m) \equiv \mathsf{Bool}` 및 `read : Π(b : Bool), T(b)`
  * 통합 문법 `Dep.E`, 우주 $`\mathsf{U}_i`, `WF Γ`, $`A \equiv B`, `Has.conv`, 의존 `if`
  * 1부 매장(`embed_typed`) 및 항·타입 동시 치환(`Has.subst`); 비알고리즘적 `Conv`
*
  * 3 · 의존 데이터와 동일성 ([2부](part-2/index.html), 6–7장)
  * `Packet = Σ(b : Bool), T(b)`, `consume`, `moveReply`
  * $`\Sigma x{:}A.\,B`, `fst`/`snd`, $`\mathrm{Id}_A(a,b)`, `refl`, `transport`
  * 자기 서술 의존 쌍과 $`\equiv`이 멈추는 열린 등식 위의 값 수송
*
  * 4 · 양방향 타입 검사기 ([3부](part-3/index.html), 8–9장)
  * `(read : Πb:Bool. T(b)) false true` 자동 검사
  * $`\Gamma \vdash t \Rightarrow A`, $`\Gamma \vdash t \Leftarrow B`, `whnf`, `Certificate`, 3갈래 `Result`
  * 모든 연료에서의 건전성(`infer_ok`, `check_ok`); 무주석 `λ` 및 연료 소진 경계 명시
*
  * 5 · 귀납법과 합류성 ([4부](part-4/index.html), 10–11장)
  * `Tuple : Nat → U₀`, `zeroPlus`, `read`의 실행 안전성
  * `Nat`, `natrec`, 병렬 환원 `Par`($`\Rightarrow`), 완전 전개 `cd`
  * Church–Rosser(`conv_iff_join`), $`\Pi`-단사성, `check_safe`(`¬ Stuck`), `compare_mismatch_correct`
:::

*네 가지 독서 경로.* 배경과 학습 목표에 맞추어 경로를 선택할 수 있다.

* *경로 A — 타입 검사기 최단 경로 (6개 장: 1장 → 2장 §§2.1–2.5 → 4장 → 5장 → 8장 → 9장).* `read : Π(b : Bool), T(b)` 스레드를 따라 실행 가능한 양방향 타입 검사기와 건전성 정리까지 가장 빠르게 도달한다.
* *경로 B — 의존 타입 이론 핵심 경로 (8개 장: 1장 → 2장 → 3장 §§3.1–3.6 → 4장 → 5장 → 6장 → 7장 → 10장).* 우주, 변환, $`\Pi`, $`\Sigma`, $`\mathsf{Id}`/`transport`, 큰 제거, 자연수 위의 명제로서의 타입 귀납 증명을 체계적으로 익힌다.
* *경로 C — 전 과정 기계화 검증 경로 (전 11개 장: 1–11장).* 논리 관계 종료 증명(3장), 의존 동시 치환(5장), 변환 인증서 건전성(9장), Takahashi 병렬 환원 합류성과 의존 실행 안전성(11장)까지 모든 메타이론 증명을 Lean 4로 완주한다.
* *경로 D — 《프로그래밍 언어》 독자 연결 경로 (4–11장).* 자매 교재 《프로그래밍 언어》에서 작은 걸음 의미론, de Bruijn 치환, 단순 타입 안전성을 이미 학습한 독자는 1–3장의 `새 용어와 기호` 카드만 점검한 뒤 곧바로 [2부 · 4장](chapter-04/index.html)으로 진입할 수 있다.

*표 P.2 · 4부 구성과 중심 질문.*

:::table +header
*
  * 부
  * 포함 장
  * 중심 공학 및 메타이론 질문
*
  * [1부 · 단순 언어와 안전성](part-1/index.html)
  * 1–3장
  * 추론 규칙, 포획 회피 de Bruijn 치환, 논리 관계는 어떻게 결정성·타입 안전성·종료를 보장하며, 단순 타입은 어디서 한계에 부딪히는가?
*
  * [2부 · 의존 타입](part-2/index.html)
  * 4–7장
  * 항과 타입이 우주 $`\mathsf{U}_i`로 계층화된 단일 문법을 공유할 때, 변환 $`\equiv`, $`\Pi`, $`\Sigma`, $`\mathsf{Id}`/`transport`는 값 의존 프로그램과 증명을 어떻게 명세하는가?
*
  * [3부 · 검증된 타입 검사기](part-3/index.html)
  * 8–9장
  * 합성($`\Rightarrow`), 검사($`\Leftarrow`), 연료 제한 머리 축약 `whnf`, 변환 인증서는 선언적 규칙을 어떻게 정직한 실패 모드를 갖춘 건전한 검사기로 바꾸는가?
*
  * [4부 · 귀납법과 합류성](part-4/index.html)
  * 10–11장
  * `natrec`은 타입 계산과 귀납 증명을 어떻게 하나로 묶으며, 병렬 환원 합류성은 머리 분리·$`\Pi`-단사성·실행 안전성(`check_safe`)을 어떻게 증명하는가?
:::

모든 장은 3문장 길잡이 카드, 1줄 Lean 4 모듈 안내, 그리고 [영한 용어집](glossary/index.html)과 연결된 4열 *새 용어와 기호* 카드로 시작한다. Codespaces에서는 영어 시트 `learn/DTBook/Sheets/Ch01/Exercise.lean`(한국어 시트: `learn/DTBook/Translations/Sheets/Ch01/Exercise.lean`)이 열리며, 각 장 페이지에서 `연습`·`과제`·`해답` Lean 파일 다운로드와 브라우저 내장 실습 워크북을 모두 제공한다. 참고 문헌과 이용 조건은 [출처와 라이선스](sources/index.html)에서 확인하고, [1장에서 질문하거나 정정을 제안할 수 있다](chapter-01/index.html#study-together).

{include 1 DTBook.Translations.Part1Intro}

{include 1 DTBook.Translations.Ch01}

{include 1 DTBook.Translations.Ch02}

{include 1 DTBook.Translations.Ch03}

{include 1 DTBook.Translations.Part2Intro}

{include 1 DTBook.Translations.Ch04}

{include 1 DTBook.Translations.Ch05}

{include 1 DTBook.Translations.Ch06}

{include 1 DTBook.Translations.Ch07}

{include 1 DTBook.Translations.Part3Intro}

{include 1 DTBook.Translations.Ch08}

{include 1 DTBook.Translations.Ch09}

{include 1 DTBook.Translations.Part4Intro}

{include 1 DTBook.Translations.Ch10}

{include 1 DTBook.Translations.Ch11}

{include 1 DTBook.Translations.Glossary}

{include 1 DTBook.Translations.Sources}
