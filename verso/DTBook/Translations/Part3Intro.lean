-- English SHA-256: b27e2611bbed7d27a27a967b4664c18f64f74ef101eeee6a1119973495d14a69
-- Terminology SHA-256: 2457ca78ca3c7f008584e6641a30d1385fb6507dec9d2279c679bc130a7662ce

import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "3부 · 검증된 양방향 타입 검사기" =>
%%%
tag := "part-3"
file := "part-3"
number := false
%%%

:::chapterGuide
*이 부에서.* 2부의 선언적 규칙들을 실행 가능하고 연료로 제한된 양방향 타입 검사기(`Check.infer`, `Check.check`, `whnf`, 변환 인증서를 만드는 `compare`)로 구현하고, 세 가지 응답의 보증 지도와 함께 건전성 정리(`infer_ok`, `check_ok`)를 기계적으로 증명한다.

*2부의 한계.* 선언적 판단 `Has`는 아무 자리에서나 임의의 중간 식을 거치는 `Has.conv`를 허용하고 `λ`에 정의역 타입을 적지 않으므로, 구문을 따라 재귀하는 프로그램이 유도를 그냥 탐색할 수 없다.

*이어지는 내용.* 3부는 모든 `.ok` 응답이 적격한 `Has` 유도를 복원함을 증명하되, 승인된 프로그램이 실행 중에 막히지 않는지와 `.mismatch`가 실제 `Conv` 부재를 뜻하는지 두 질문을 남기며 [4부](part-4/index.html)가 합류성으로 이 둘을 모두 해결한다.
:::

3부는 종이 위의 추론 규칙과 실제 동작하는 구현 사이에 다리를 놓는다. 어디서 `Has.conv`를 쓸지, 주석 없는 $`\lambda`가 어떤 정의역을 의도했는지 추측하는 대신, [8장](chapter-08/index.html)은 타이핑을 두 상호 재귀 모드인 합성($`\Gamma \vdash t \Rightarrow A`)과 검사($`\Gamma \vdash t \Leftarrow B`)로 나누고 머리 축약 `whnf`와 검증 가능한 변환 인증서 `Certificate`를 방출하는 `compare`로 두 모드를 잇는다. 이어서 [9장](chapter-09/index.html)은 연료 계산을 맹신하지 않고 모든 `.ok` 응답으로부터 `WF Γ`와 `Has Γ t A`를 Lean 4 안에서 완전히 복원한다.

# 3부의 중심 질문
%%%
tag := "part-3-questions"
number := false
%%%

1. *규칙 추측 없애기 ([8장](chapter-08/index.html)).* 어떤 항 형태가 타입을 위로 합성($`\Rightarrow`)하고 어떤 형태가 기대 타입을 받아 아래로 검사($`\Leftarrow`)하며, 타입 주석 $`(t : A)`은 어디에 필요하고, 왜 연료 제한 계산은 `Bool`이 아니라 세 갈래 결과(`ok` / `mismatch` / `exhausted`)를 돌려주어야 하는가?
2. *인증서가 안내하는 건전성 ([9장](chapter-09/index.html)).* `compare`가 변환 인증서 `Certificate`를 돌려주면 왜 종료 예산과 증명 복원(`compare_sound`)을 깔끔히 분리할 수 있으며, 왜 `check`는 하위 검사를 위임하기 전에 기대 목표 $`B`가 실제로 우주에 속하는 타입($`\Gamma \vdash B : \mathsf{U}_i`)인지 먼저 확인해야 하는가?
3. *정직한 보증 경계 ([9장](chapter-09/index.html)).* 검사기의 세 응답은 각각 정확히 무엇을 보장하며, 왜 `(λx. x) true`는 타입 주석 없이 거부되고, 왜 `.exhausted`를 절대 “타입 오류”로 읽으면 안 되는가?

# 장별 의존 관계와 알고리즘적 판단
%%%
tag := "part-3-map"
number := false
%%%

:::table +header
*
  * 장
  * 알고리즘적 함수와 판단
  * 핵심 기계화 정리
  * 선수 장
*
  * [8장](chapter-08/index.html)
  * `Result α`, `whnf`, `Certificate`, `compare`, `infer` ($`\Rightarrow`), `check` ($`\Leftarrow`)
  * `(read : Πb:Bool. T(b)) false true` 및 `consume` 실행 검사
  * ● 4–7장
*
  * [9장](chapter-09/index.html)
  * `checkUniverse`, `checkCtx`, `ok` / `mismatch` / `exhausted` 보증 지도
  * `whnf_conv`, `compare_sound`, `infer_ok`, `check_ok`, `infer_wellTyped`, `checkCtx_ok`
  * ● 5–8장
:::

# 선언적 규칙 체계 대 양방향 검사 알고리즘
%%%
tag := "part-3-techniques"
number := false
%%%

:::table +header
*
  * 비교 축
  * 선언적 체계 (`Has`, `Conv`, `WF`)
  * 양방향 타입 검사기 (`infer`, `check`, `compare`)
  * 둘을 잇는 정리
*
  * 타입 정보의 흐름
  * 방향 없는 관계 $`\Gamma \vdash t : A`
  * 합성 $`\Gamma \vdash t \Rightarrow A`(출력) 대 검사 $`\Gamma \vdash t \Leftarrow B`(입력)
  * `infer_ok` 및 `check_ok` (9장)
*
  * 변환 적용 위치
  * 유도 트리 어느 노드에나 `Has.conv` 등장 가능
  * 제거자/도입자의 머리 축약 `whnf`와 모드 전환점 `Check-Synth`의 `compare`로 국소화
  * `whnf_conv` 및 `compare_sound` (9장)
*
  * 문맥과 목표 적격성
  * 변수·변환 잎 노드마다 반복 요구
  * `checkCtx` / `checkUniverse`로 한 번 확인한 뒤 불변량으로 전달
  * `checkCtx_ok` 및 `infer_wellTyped` (9장)
*
  * 비종료 가능성 처리
  * 수학적으로 임의 길이의 변환 사슬 허용
  * 명시적 `fuel : Nat` 예산과 `.exhausted` 대 `.mismatch` 분리
  * *모든* 연료에서 건전성 성립, `.mismatch` 정당성은 11장에서 증명
:::
