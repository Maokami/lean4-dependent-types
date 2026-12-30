-- English SHA-256: ee941f47b18a0b6638a655fb8b8d9e057c68a27e6a169da1604164777a61387d
-- Terminology SHA-256: 1bdcef57128195d79912e5c8d6bc336057ffa14a6645a8d2da315788ce0c5e5e

import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "1부 · 단순 언어와 타입 안전성" =>
%%%
tag := "part-1"
file := "part-1"
number := false
%%%

:::chapterGuide
*이 부에서.* 불리언과 값 호출 함수로 이루어진 작은 언어(`Simple.Tm`)를 건설하고, 변수 포획을 피하는 de Bruijn 치환(`ren`, `lift`, `sub`)을 형식화한 뒤, 닫힌 정타입 프로그램은 결정적으로 실행되며 절대 막히지 않고 반드시 종료함을 증명한다(`progress`, `preservation`, `type_safety`, `normalize`).

*선수 지식.* 타입 이론이나 Lean 4에 대한 사전 지식을 가정하지 않으며, 1장에서 추론 규칙, 귀납적 술어, Lean 증명 전술을 처음부터 익힌다.

*이어지는 내용.* 1부는 3장 끝에서 의도적인 표현력 장벽에 도달한다. 두 가지가 각각 `Bool`과 `Bool → Bool`을 돌려주는 분기를 분류할 단일 단순 타입이 없음을 확인하고, 이를 돌파하기 위해 [2부](part-2/index.html)의 계산하는 타입으로 나아간다.
:::

1부는 타입이 항에 의존하기 시작할 때 일반화하게 될 모든 증명 기법의 토대를 세운다. 관통 스레드인 신호 판독기 예제에서는 고정된 스위치 회로 $`m = \mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`([1장](chapter-01/index.html))에서 출발하여 재사용 가능한 비트 반전기 $`\mathsf{flip} = \lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`([2장](chapter-02/index.html))로 추상화하고, 모든 단순 타입 프로그램에 대해 실행 시점의 타입 안전성과 약한 정규화를 함께 증명한다([3장](chapter-03/index.html)).

# 1부의 중심 질문
%%%
tag := "part-1-questions"
number := false
%%%

1. *명세 대 실행 ([1장](chapter-01/index.html)).* 종이 위의 추론 규칙은 Lean 4의 `inductive` 관계와 어떻게 대응하며, 재귀 한 걸음 함수가 그 관계와 양방향으로 일치함을 어떻게 증명하는가?
2. *변수 포획 없는 바인딩 ([2장](chapter-02/index.html)).* de Bruijn 인덱스, 이름 바꾸기 `ren`, 올린 동시 치환 `sub`(`lift`)는 어떻게 타입을 보존하면서 값 호출 $`\beta`-환원을 결정적으로 수행하는가?
3. *안전성, 종료, 그리고 단순 타입의 벽 ([3장](chapter-03/index.html)).* 정준형, 진행, 보존은 어떻게 막힌 항을 원천 배제하며, 종료 증명에 왜 타입으로 색인된 논리 관계 `Good`이 필요하고, 왜 단순 타입만으로는 모드 의존 신호 판독기에 타입을 줄 수 없는가?

# 장별 의존 관계와 판단 규칙의 진화
%%%
tag := "part-1-map"
number := false
%%%

아래 표에서 `●`는 직접적인 선수 장을, `○`는 배경 맥락을 뜻한다.

:::table +header
*
  * 장
  * 새로 도입하는 구문과 판단
  * 핵심 기계화 결과
  * 선수 장
*
  * [1장](chapter-01/index.html)
  * 불리언 스위치, $`t \to u`, `step : Tm → Option Tm`
  * 건전성, 완전성, 결정성 및 `If-Then` 분기 반례
  * — (출발점)
*
  * [2장](chapter-02/index.html)
  * `Simple.Ty`, `Simple.Tm` (`#i`, `λ`, 함수 적용), `Value`, $`t \to_v u`, $`\Gamma \vdash t : A`
  * `HasType.rename`, `HasType.weaken`, `HasType.subst`, `step_deterministic`
  * ● 1장
*
  * [3장](chapter-03/index.html)
  * 다단계 실행 $`t \to_v^* u`, `Stuck`, `Halts`, 논리 관계 $`\mathrm{Good}_A(t)`
  * `progress`, `preservation`, `type_safety`, `fundamental`, `normalize`
  * ○ 1장, ● 2장
:::

# 1부에서 확립하는 핵심 증명 기법
%%%
tag := "part-1-techniques"
number := false
%%%

:::table +header
*
  * 증명 기법
  * 1부 첫 등장
  * 순진한 귀납이 막히는 이유와 일반화 전략
  * 2–4부에서의 재사용
*
  * 유도 역전
  * 1장 (`no_step_lit`), 3장 (`canonical_arr`)
  * 고정된 결론 모양으로부터 마지막에 쓰인 추론 규칙을 거꾸로 읽어 냄
  * 4–11장 전반의 타이핑·변환 역전
*
  * 문맥 사상 일반화
  * 2장 (`HasType.rename`, `HasType.subst`)
  * `λ` 아래로 들어가면 $`\Gamma`가 $`A :: \Gamma`로 늘어나므로, 한 변수 치환 대신 문맥을 보존하는 모든 사상 `RenOK` / `SubOK`로 귀납가정을 일반화함
  * 항과 타입 양쪽에 동시에 작용하는 의존 `Has.rename` 및 `Has.subst` (5장)
*
  * 진행 + 보존
  * 3장 (`progress`, `preservation`)
  * “지금 막힌 항이 아님”과 “한 걸음 뒤에도 같은 타입을 유지함”을 두 정리로 분리함
  * 합류성을 거쳐 증명하는 의존 `progress`, `preservation`, `check_safe` (11장)
*
  * 논리 관계 (`Good`)
  * 3장 (`fundamental`, `normalize`)
  * 구문/유도 귀납만으로는 $`\beta` 이후의 $`b[v/x]`를 통제할 수 없어, *타입* $`A \to B`에 대한 재귀로 적용 보존성을 귀납가정에 심음
  * 의존 언어의 정규화가 왜 우주 수준의 환원 가능성을 요구하는지 설명함 (5장, 9장)
:::
