-- English SHA-256: 94368c983cb961630d4dfd2d2384decb0d7f37f5dd2c75d2b7956680086c9fbb
-- Terminology SHA-256: 71c58111f122c317a7a5e998813f99249f0e0c1b001d62f05ff4d93e794d06f5

import VersoManual

open Verso.Genre Manual

#doc (Manual) "영한 용어집" =>
%%%
tag := "glossary"
file := "glossary"
number := false
%%%

용어를 처음 만난 부에서 찾아보자. 각 행에는 영어 표제어, 한국어 대응어, 이 책에서의 뜻, 처음 사용하는 장으로 가는 링크를 실었다. 한국어판은 한국어 열의 표기를 따르며 용어 근거 파일에 적힌 금지 이형 표기를 쓰지 않는다.

* [1부 · 실행과 타입](glossary/index.html#glossary-part-1)은 실행 걸음, 규칙과 유도, 치환, 단순 언어의 타입 안전성을 다룬다.
* [2부 · 값에 의존하는 타입](glossary/index.html#glossary-part-2)은 타입 속 계산, 의존 함수와 의존 쌍, 동일성 타입을 다룬다.
* [3부 · 타입 검사기](glossary/index.html#glossary-part-3)는 양방향 검사기, 머리 축약, 변환 인증서, 검사 응답의 의미를 다룬다.
* [4부 · 귀납과 안전성](glossary/index.html#glossary-part-4)은 자연수 귀납, 병렬 환원, 합류성, 의존 언어의 실행 안전성을 다룬다.

*표기 참고.* `constructor`는 Lean 전술 이름이기도 하므로 명령으로 입력하는 자리에서는 영어 철자를 유지한다. 신호 판독기는 응답을 돌려주며, 질의 모드에서 그 응답은 함수다. 판단은 명제이고 유도는 그 증거다. 건전성이나 완전성을 말할 때는 어떤 계산과 어떤 판단을 잇는지 함께 밝힌다.

# 1부 · 실행과 타입
%%%
tag := "glossary-part-1"
number := false
%%%

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * constructor
  * 생성자
  * 인자들로부터 데이터나 증거를 만드는 연산이다. 귀납적 판단의 각 규칙은 하나의 생성자이며, 1장에서 조건문의 세 걸음 규칙은 한 걸음 관계의 생성자다.
  * 1장 · [§1.5](chapter-01/index.html#ch01-v2-s4)
*
  * inference rule
  * 추론 규칙
  * 가로줄 위에 전제들을 두고 아래에 결론을 두는 규칙이다. 1장은 세 개의 추론 규칙으로 조건문의 한 걸음 실행을 정의한다.
  * 1장 · [§1.2](chapter-01/index.html#ch01-v2-s2)
*
  * judgment
  * 판단
  * 규칙 체계가 유도할 수 있는 진술로, $`t\to_v u`나 $`\Gamma\vdash t:A` 같은 형태를 갖는다.
  * 1장 · [§1.2](chapter-01/index.html#ch01-v2-s2)
*
  * derivation
  * 유도
  * 뿌리에 증명하려는 판단을 놓은 규칙 적용 트리다. 1장에서는 중첩 회로의 한 걸음 유도를 직접 그린다.
  * 1장 · [§1.3](chapter-01/index.html#ch01-v2-s3)
*
  * inversion
  * 역전
  * 유도를 결론에서 거꾸로 읽는 추론으로, 결론 모양이 맞는 규칙만 마지막에 쓰였을 수 있음을 이용한다. 1장은 역전으로 리터럴에서 나가는 걸음이 없음을 보인다.
  * 1장 · [§1.6](chapter-01/index.html#ch01-v2-s5)
*
  * structural induction
  * 구조적 귀납법
  * 생성자별 경우 나누기를 하면서 직접적인 부분 요소에 대해 주장을 가정하는 증명법이다. 1장은 구문이나 한 걸음 유도에 대한 구조적 귀납법으로 조건문의 성질을 증명한다.
  * 1장 · [§1.7](chapter-01/index.html#ch01-v2-s6)
*
  * induction hypothesis
  * 귀납가정
  * 귀납 증명에서 직접적인 부분 요소에 대해 성립한다고 가정하는 주장이다. 1장의 결정성 증명에서는 첫 유도의 전제가 만든 작은 걸음에 대한 귀납가정을 쓴다.
  * 1장 · [§1.7](chapter-01/index.html#ch01-v2-s6)
*
  * de Bruijn index
  * de Bruijn 인덱스
  * 가장 안쪽 바인더를 0으로 두고 바깥으로 세어 $`i`번째 둘러싼 바인더를 가리키는 자연수 $`\#i`로, 묶인 변수 이름과 α-동치 부대조건을 없애 준다.
  * 2장 · [§2.2](chapter-02/index.html#ch02-v2-s2)
*
  * simultaneous substitution
  * 동시 치환
  * 모든 자유 인덱스 $`\#i`를 한 번에 $`\sigma(i)`로 바꾸되 바인더 아래에서는 $`\operatorname{lift}(\sigma)`로 인덱스를 밀어 올려 변수 포획을 피하는 연산 $`t[\sigma]`이다.
  * 2장 · [§2.3](chapter-02/index.html#ch02-v2-s3)
*
  * structural recursion
  * 구조적 재귀
  * 입력이 어떤 생성자로 만들어졌는지에 따라 경우를 나누고 직접적인 부분 요소에만 자기 자신을 호출해 함수를 정의하는 방식이다. 2장에서 이름 바꾸기와 치환은 항의 자식들에 대해 구조적 재귀를 수행한다.
  * 2장 · [§2.6](chapter-02/index.html#ch02-v2-s6)
*
  * call by value
  * 값 호출
  * β 걸음을 밟기 전에 함수와 인자를 모두 값으로 먼저 계산하는 평가 순서다. 람다 추상화는 몸 안에 계산이 남아 있어도 그 자체로 값이다.
  * 2장 · [§2.4](chapter-02/index.html#ch02-v2-s4)
*
  * weakening
  * 약화
  * 쓰이지 않는 가정을 타이핑 문맥에 추가하면서 자유 인덱스를 함께 이동해 기존 타이핑 유도를 보존하는 성질이다.
  * 2장 · [§2.8](chapter-02/index.html#ch02-v2-s7)
*
  * stuck term
  * 막힌 항
  * 값도 아니고 한 걸음 더 진행할 수도 없는 $`\mathsf{true}\ \mathsf{false}` 같은 막힌 항이다. 타입 안전성은 닫힌 정타입 프로그램이 막힌 항에 절대 도달하지 않는다고 말한다.
  * 3장 · [§3.1](chapter-03/index.html#ch03-v2-s1)
*
  * canonical form
  * 정준형
  * 주어진 타입의 닫힌 값이 반드시 가져야 하는 정준형이다. $`\mathsf{Bool}` 타입의 닫힌 값은 리터럴이고 화살표 타입의 닫힌 값은 람다 추상화다.
  * 3장 · [§3.3](chapter-03/index.html#ch03-v2-s3)
*
  * progress
  * 진행
  * 닫힌 정타입 항은 이미 값이거나 한 걸음 실행할 수 있다는 성질이다.
  * 3장 · [§3.4](chapter-03/index.html#ch03-v2-s4)
*
  * preservation
  * 보존
  * 실행 한 걸음이 정타입 항의 타입을 그대로 유지한다는 성질이며, β 경우에서 치환 정리를 사용한다.
  * 3장 · [§3.6](chapter-03/index.html#ch03-v2-s6)
*
  * type safety
  * 타입 안전성
  * 진행과 보존을 합친 타입 안전성으로, 닫힌 정타입 항에서 도달한 어떤 항도 막힌 항이 아님을 뜻한다. 값에 도달해 멈추는지 여부는 따로 말하지 않는다.
  * 3장 · [§3.6](chapter-03/index.html#ch03-v2-s6)
*
  * logical relation
  * 논리 관계
  * 항 구문이 아니라 타입을 따르는 재귀로 정의한 술어 가족 $`\mathrm{Good}_A`로, 화살표 타입에서 귀납가정을 강화해 종료를 증명한다.
  * 3장 · [§3.8](chapter-03/index.html#ch03-v2-s8)
*
  * weak normalization
  * 약한 정규화
  * 닫힌 정타입 항이 유한 걸음 안에 값에 도달해 멈춘다는 보장($`\mathrm{Halts}\ t`)이다.
  * 3장 · [§3.8](chapter-03/index.html#ch03-v2-s8)
:::

# 2부 · 값에 의존하는 타입
%%%
tag := "glossary-part-2"
number := false
%%%

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * universe
  * 우주
  * 원소가 타입인 타입이다. $`\mathsf{Bool}:\mathsf{U}_0`이고 $`\mathsf{U}_i:\mathsf{U}_{i+1}`이며, 어떤 우주도 자기 자신의 원소가 아니다.
  * 4장 · [§4.3](chapter-04/index.html#ch04-v2-s3)
*
  * well-formed context
  * 적형 문맥
  * 모든 가정이 그보다 앞선 가정들의 문맥에서 타입이 되는 적형 문맥이다. 판단 `WF`가 이를 나타내며 정리들은 적형 문맥에 대해 진술된다.
  * 4장 · [§4.6](chapter-04/index.html#ch04-v2-s6)
*
  * conversion
  * 변환
  * 계산 규칙들을 포함하는 식 위의 최소 합동 동치 관계다. 변환 규칙은 타입 $`A`인 항에 변환 가능하면서 그 자체로 타입인 $`B`를 부여한다.
  * 4장 · [§4.4](chapter-04/index.html#ch04-v2-s4)
*
  * embedding
  * 매장
  * 1부 언어를 2–3부 언어로 옮기는 매장 번역 $`\ulcorner\cdot\urcorner`으로, 항과 인덱스는 유지하고 각 단순 타입을 새 문법의 닫힌 타입으로 보낸다. 정리 4.4는 1부의 모든 유도가 2부 유도로 옮겨짐을 보인다.
  * 4장 · [§4.7](chapter-04/index.html#ch04-v2-s7)
*
  * dependent product
  * 의존 곱
  * 결과 타입 $`B`가 인자 $`x`를 언급할 수 있는 함수들의 타입 $`\Pi x{:}A.\,B`이며, 적용 $`f\,a`의 타입은 $`B[a/x]`다. $`x`가 $`B`에 나타나지 않으면 화살표 타입 $`A\to B`가 된다. 의존 함수 타입이라고도 부른다.
  * 5장 · [§5.2](chapter-05/index.html#ch05-v2-s2)
*
  * eliminator
  * 제거자
  * 어떤 타입의 값이 어떻게 만들어졌는지 경우를 나누어 사용하는 제거자다. $`\mathsf{Bool}`의 의존 제거자는 $`\mathsf{true}`와 $`\mathsf{false}` 가지를 고르고 전체 식에 분기 대상에서의 타입 가족 값을 부여한다.
  * 5장 · [§5.3](chapter-05/index.html#ch05-v2-s3)
*
  * motive
  * 모티브
  * 제거자의 타입 가족 $`z\mapsto P(z)`를 가리키는 Lean의 이름인 모티브다. 이 가족이 각 가지와 전체 결과의 타입을 정하며 Lean의 `Bool.rec`는 이를 `motive` 인자로 받는다.
  * 5장 · [§5.3](chapter-05/index.html#ch05-v2-s3)
*
  * dependent pair
  * 의존 쌍
  * 첫째 성분 $`a`가 둘째 성분의 타입 $`B[a/x]`를 결정하는 $`\Sigma x{:}A.\,B`의 원소 $`\langle a,v\rangle`인 의존 쌍이다.
  * 6장 · [§6.2](chapter-06/index.html#ch06-v2-s2)
*
  * projection
  * 사영
  * 쌍의 두 제거자 중 하나로, $`\mathsf{fst}\ p:A`와 $`\mathsf{snd}\ p:B[\mathsf{fst}\ p/x]`를 가리킨다.
  * 6장 · [§6.3](chapter-06/index.html#ch06-v2-s3)
*
  * identity type
  * 동일성 타입
  * $`a`와 $`b`가 같다는 증거의 타입 $`\mathrm{Id}_A(a,b)`이며, 양 끝이 같을 때 $`\mathsf{refl}\ a`가 그 원소가 된다.
  * 7장 · [§7.2](chapter-07/index.html#ch07-v2-s2)
*
  * transport
  * 수송
  * 증거 $`h:\mathrm{Id}_A(a,b)`를 따라 $`P(a)`의 값을 $`P(b)`로 옮기는 연산이며, $`\mathsf{refl}` 위에서는 원래 값 자체로 계산된다.
  * 7장 · [§7.3](chapter-07/index.html#ch07-v2-s3)
:::

# 3부 · 타입 검사기
%%%
tag := "glossary-part-3"
number := false
%%%

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * bidirectional type checking
  * 양방향 타입 검사
  * 타이핑을 타입을 계산해 돌려주는 합성과 기대 타입과 대조하는 검사로 나누어 유도를 추측하지 않게 만드는 검사 알고리즘이다.
  * 8장 · [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * synthesis
  * 합성
  * 항으로부터 타입을 계산해 내는 양방향 검사의 한 방향으로, $`\Gamma\vdash t\Rightarrow A`라 적는다.
  * 8장 · [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * checking
  * 검사
  * 이미 알려진 목표 타입과 항을 대조해 확인하는 양방향 검사의 한 방향으로, $`\Gamma\vdash t\Leftarrow B`라 적는다.
  * 8장 · [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * type annotation
  * 타입 주석
  * 검사기가 타입을 합성할 수 있도록 항에 적어 넣는 타입 표기 $`(t:A)`이며, 계산 단계에서는 지워진다.
  * 8장 · [§8.3](chapter-08/index.html#ch08-v2-s3)
*
  * head reduction
  * 머리 축약
  * 바깥 타입 생성자나 막힌 중립 머리가 드러날 때까지만 연료 한도 안에서 계산하는 축약(`whnf`)이다.
  * 8장 · [§8.4](chapter-08/index.html#ch08-v2-s4)
*
  * conversion certificate
  * 변환 인증서
  * `compare`가 반환하는 명시적 증거 트리(`Certificate`)로, $`A\equiv B`를 입증하는 머리 걸음과 구조적 합동을 기록한다.
  * 8장 · [§8.5](chapter-08/index.html#ch08-v2-s5)
*
  * soundness
  * 건전성
  * 규칙 체계에 대해 알고리즘의 모든 성공이 유도로 정당화된다는 성질이며, 실패에 대해서는 아무것도 주장하지 않는다. 9장에서는 어떤 예산에서든 검사기의 성공 응답이 적형 문맥과 유도를 돌려준다.
  * 9장 · [§9.2](chapter-09/index.html#ch09-v2-s2)
*
  * completeness (type inference)
  * 완전성
  * 검사 알고리즘이 유도 가능한 모든 판단을 승인한다는 성질이다. 이 책의 검사기는 완전하지 않아서, $`(\lambda x.\,x)\ \mathsf{true}`는 유도가 존재하지만 주석 없는 람다에서 거부된다. 주석을 더 붙인 항에 대한 완전성인 주석 가능성은 다른 체계들에 대해 문헌에서 증명되어 있으며, 변환과 예산을 가진 이 책의 검사기에 대한 완전성은 범위 밖에 둔다.
  * 9장 · [§9.8](chapter-09/index.html#ch09-v2-s8)
:::

# 4부 · 귀납과 안전성
%%%
tag := "glossary-part-4"
number := false
%%%

:::table +header
*
  * 영어
  * 한국어
  * 뜻
  * 첫 사용
*
  * natural number eliminator
  * 자연수 제거자
  * 결과 타입 가족, 0에서의 기저 경우, 앞수와 재귀 결과를 받는 단계 경우로 이루어진 제거자 연산이다.
  * 10장 · [§10.3](chapter-10/index.html#ch10-v2-s3)
*
  * large elimination
  * 큰 제거
  * 우주 안의 값을 계산함으로써 타입 자체를 계산하는 제거자 사용법이다. 튜플 예제는 응답 개수로부터 결과 타입을 계산한다.
  * 10장 · [§10.4](chapter-10/index.html#ch10-v2-s4)
*
  * unit type
  * 단위 타입
  * 유일한 단위 값에 대한 도입 규칙 하나만 갖는 타입으로, 응답 튜플의 끝을 나타낸다.
  * 10장 · [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * empty type
  * 빈 타입
  * 도입 규칙이 없는 타입이다. 빈 타입의 제거자는 모순 증거로부터 임의의 적형 타입의 식을 만들어 낸다.
  * 10장 · [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * propositions as types
  * 명제로서의 타입
  * 타입을 명제로, 그 원소를 증거로 읽는 관점이다. 10장에서는 동일성 타입이 등식을 표현하고 자연수 제거자가 귀납으로 그 증거를 구성한다.
  * 1장 · [§1.4](chapter-01/index.html#ch01-v2-s10)
*
  * parallel reduction
  * 병렬 환원
  * 눈에 보이는 환원 자리들의 임의 부분집합을 동시에 줄이는 관계 $`t\Rightarrow u`로, 병렬 치환(`Par.sub`)에 대해 닫혀 있다.
  * 11장 · [§11.2](chapter-11/index.html#ch11-v2-s2)
*
  * complete development
  * 완전 전개
  * $`t`의 보이는 모든 환원 자리를 한꺼번에 줄여 $`t\Rightarrow u`이면 언제나 $`u\Rightarrow\operatorname{cd}(t)`가 성립하게 만드는 재귀 함수 $`\operatorname{cd}(t)`다.
  * 11장 · [§11.4](chapter-11/index.html#ch11-v2-s4)
*
  * confluence
  * 합류성
  * 변환 가능한 두 식 $`A\equiv B`가 다단계 병렬 환원 $`\Rightarrow^*`을 따라 항상 공통 도착항 $`D`에서 만난다는 Church–Rosser 성질이다.
  * 11장 · [§11.5](chapter-11/index.html#ch11-v2-s5)
*
  * injectivity
  * 단사성
  * 합류성의 귀결로서 $`\Pi x{:}A_1.\,B_1\equiv\Pi x{:}A_2.\,B_2`이면 반드시 $`A_1\equiv A_2`와 $`B_1\equiv B_2`가 성립한다는 성질이다($`\Sigma`와 $`\mathrm{Id}`도 마찬가지다).
  * 11장 · [§11.5](chapter-11/index.html#ch11-v2-s5)
:::
