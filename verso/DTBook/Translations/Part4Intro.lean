-- English SHA-256: 8f5fe98ab700c9704a8302a4c477f86d286e365c7416c0b9683d3f2f2b2e56f4
-- Terminology SHA-256: ebe4c2c6675172a501443efd20b5239860ad6f4d3d2c1be58a52b6c8c61dcfac

import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "4부 · 귀납법, 합류성, 실행 안전성" =>
%%%
tag := "part-4"
file := "part-4"
number := false
%%%

:::chapterGuide
*이 부에서.* 의존 언어와 검사기에 자연수와 의존 귀납법(`Nat`, `natrec`, `Unit`, `Empty`)을 더하고, Takahashi의 병렬 환원과 완전 전개(`Par`, `cd`)로 Church–Rosser 합류성 정리를 증명한 뒤, 의존 진행·보존·`check_safe`·`compare_mismatch_correct`로 책 전체의 보증 사슬을 완결한다.

*3부의 한계.* 9장의 건전성 정리는 `.ok`가 `Has [] t A`를 함의함을 보였지만, 합류성이 없으면 아직 `Bool ≡ (A → B)` 같은 붕괴를 배제하지 못해 `Has` 정타입 의존 프로그램이 실행 중 막히지 않는다고 결론 내릴 수 없었다.

*이어지는 내용.* 10장과 11장을 마치면 단순 스위치 회로에서 검증된 의존 언어 실행 안전성까지 이어지는 전 과정의 기계화 증명이 완성된다. 이후 학습과 참조에는 [영한 용어집](glossary/index.html), [출처와 라이선스](sources/index.html), [Lean 소스 색인](lean/index.html)을 활용하라.
:::

4부는 의존 타입 이론의 두 축인 귀납적 가족 프로그래밍과 변환 규칙을 정당화하는 메타이론적 토대를 하나로 묶는다. [10장](chapter-10/index.html)에서는 단일 자연수 제거자 `natrec[z.P] b (k r. s) t`가 모티브로 우주 $`\mathsf{U}_0`를 택할 때 길이 의존 응답 튜플 타입을 계산(큰 제거)하고, 모티브로 동일성 타입을 택할 때 $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(0+n,n)` 같은 열린 산술 등식을 증명(명제로서의 타입)한다. [11장](chapter-11/index.html)에서는 병렬 환원과 완전 전개로 변환 $`\equiv`이 서로 다른 타입 생성자를 절대 섞지 않으며 $`\Pi`·$`\Sigma`·$`\mathrm{Id}`가 단사성을 가짐을 증명하여, 의존 진행·보존, 검사기 승인 프로그램의 종단 간 실행 안전성(`check_safe`), 그리고 `.mismatch` 거부의 정당성(`compare_mismatch_correct`)을 완성한다.

# 4부의 중심 질문
%%%
tag := "part-4-questions"
number := false
%%%

1. *재귀와 귀납을 하나로 묶는 규칙 ([10장](chapter-10/index.html)).* 1-바인더 모티브 `z.P`와 2-바인더 단계식 `k r. s`를 가진 단일 자연수 제거자 `natrec`은 어떻게 일반 값 재귀(`add`), 큰 제거(`Tuple : Nat → U₀`), 의존 귀납 증명(`zeroPlus`)을 모두 표현하는가?
2. *종료를 가정하지 않는 합류성 ([11장](chapter-11/index.html)).* `Conv`에는 대칭성과 추이성이 들어 있는데, 정규화를 미리 가정하지 않고도 어떻게 $`A \equiv B`로부터 공통 순방향 도착항 $`A \Rightarrow^* D \,{}^*\!\Leftarrow B`의 존재를 이끌어 내어 $`\mathsf{Bool} \not\equiv \Pi x{:}A.\,B`와 $`\Pi`-단사성을 증명하는가?
3. *보증 지도의 완결 ([11장](chapter-11/index.html)).* 머리 생성자 분리와 $`\Pi`·$`\Sigma`·$`\mathrm{Id}` 단사성은 어떻게 의존 진행과 보존 정리를 완성하여 `Check.check`가 승인한 모든 닫힌 프로그램의 실행 안전성(`check_safe`)과 고정 머리 `.mismatch`의 실제 비동치 `¬ Conv A B` 보장으로 이어지는가?

# 장별 의존 관계와 최종 보증
%%%
tag := "part-4-map"
number := false
%%%

:::table +header
*
  * 장
  * 구문, 관계 및 알고리즘
  * 최종 기계화 정리
  * 선수 장
*
  * [10장](chapter-10/index.html)
  * `Nat`, `zero`, `succ`, `natrec`, `Unit`, `Empty` (타입 규칙 + 양방향 검사 절)
  * `Tuple`, `add`, `zeroPlus_typed`, `Nat`/`Unit`/`Empty`로 확장된 검사기 건전성
  * ● 5–9장
*
  * [11장](chapter-11/index.html)
  * 병렬 환원 `Par` ($`\Rightarrow`), `ParStar` ($`\Rightarrow^*`), 완전 전개 `cd`
  * `triangle`, `confluent`, `conv_iff_join`, `pi_inj`, `progress`, `preservation`, `check_safe`, `compare_mismatch_correct`
  * ● 3장, ● 8–10장
:::

# 단순 타입 안전성(1부) 대 의존 타입 안전성(4부)
%%%
tag := "part-4-techniques"
number := false
%%%

:::table +header
*
  * 안전성 사슬의 증명 단계
  * 1부 (단순 언어, 3장)
  * 4부 (의존 언어, 11장)
  * 왜 4부에는 합류성(`Par` 및 `cd`)이 필요한가?
*
  * 서로 다른 타입의 분리
  * `Simple.Ty` 생성자 충돌로 즉시 성립 (`bool ≠ arr A B`)
  * `conv_iff_join` 위의 머리 생성자 분리로 증명 (`bool ≢ pi A B`)
  * 합류성이 없으면 `Has.conv`가 지그재그 `Conv` 사슬로 `Bool`과 `Πx:A. B`를 이어 버릴 가능성을 배제할 수 없음
*
  * $`\beta` 단계의 정의역·공역 역전
  * 구문적 단사성 `arr A₁ B₁ = arr A₂ B₂`
  * 변환에 대한 단사성 `pi_inj` (`A₁ ≡ A₂` 및 `B₁ ≡ B₂`)
  * `Has.conv`를 거친 `λ`의 곱 타입은 적용의 `Π`와 `Conv` 범위 안에서만 맞물림
*
  * 의존 분기 대상의 한 걸음 진행
  * `if`의 조건이 한 걸음 가도 결과 타입 `A`는 구문적으로 불변
  * `natrec` / `ite`에서 `t →ᵥ u`일 때 `Step.conv` + `Conv.inst_arg`로 `P[u]`를 다시 `P[t]`로 되돌림
  * 결과 타입 자체가 실행 중인 분기 대상 항을 직접 포함함!
*
  * 검사기와의 종단 연결
  * 선언적 타이핑 `HasType [] t A`에서 직접 출발
  * `check fuel [] t A = .ok ()` $`\Longrightarrow` `Has [] t A` $`\Longrightarrow` `¬ Stuck u` (`check_safe`)
  * 3부의 실행 가능한 양방향 타입 검사기를 실제 런타임 실행 안전성과 직결함
:::
