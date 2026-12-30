-- English SHA-256: c4837087ae8ea246bc797ebdf08fac09f4ba02bbd7913a15c356773d6c97e9e0
-- Terminology SHA-256: 71eab7302bf95f4cee07b676bcf0a3ff8f5ed4abdd10f84eb956ca33990efa43
import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch10
import DTBook.Demo.Ch11Safety
import DTBook.Demo.Ch11Comparison

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "의존 언어의 합류성과 안전성" =>

%%%
tag := "ch11"
file := "chapter-11"
number := false
%%%

:::chapterGuide
*이 장에서.* Takahashi의 병렬 환원과 완전 전개로 변환의 합류성을 증명하고, 머리 생성자 분리와 단사성을 유도하며, 전체 의존 언어의 진행과 보존을 확립해 타입 검사 성공을 실행 안전성 및 보증된 변환 불가능성과 연결한다.

*선수 지식.* [변환](chapter-04/index.html), [검사기의 건전성](chapter-09/index.html), [자연수 제거](chapter-10/index.html).

*이어지는 내용.* [영한 용어집](glossary/index.html), [원서와 라이선스](sources/index.html), [전체 Lean 4 증명 모듈](lean/index.html)에서 모든 정의와 정리를 찾아볼 수 있다.
:::

*Lean 4* · [DTBook.Demo.Ch11](lean/Ch11.html) · [DTBook.Demo.Ch11Safety](lean/Ch11Safety.html) · [DTBook.Demo.Ch11Comparison](lean/Ch11Comparison.html) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [병렬 환원](glossary/index.html#term-parallel-reduction)
  * `Par t u` ($`t \Rightarrow u`)
  * 부분항과 바인더 전반에서 드러난 축약 가능식의 임의 부분집합을 한 걸음에 줄이는 관계
  * [§11.3](chapter-11/index.html#ch11-v2-s3)
*
  * [완전 전개](glossary/index.html#term-complete-development)
  * `cd t`
  * 다이아몬드를 한 걸음에 닫기 위해 $`t`의 드러난 모든 축약 가능식을 한꺼번에 줄이는 전역 함수
  * [§11.4](chapter-11/index.html#ch11-v2-s4)
*
  * [합류성](glossary/index.html#term-confluence)
  * `conv_iff_join`
  * 대칭 변환 $`a \equiv b`를 공통 합류 가능성 $`a \Rightarrow^* w \Leftarrow^* b`와 동치로 묶는 Church–Rosser 정리
  * [§11.5](chapter-11/index.html#ch11-v2-s5)
*
  * [단사성](glossary/index.html#term-injectivity)
  * `Conv.pi_inj`
  * $`\Pi x{:}A.\,B \equiv \Pi x{:}C.\,D`에서 성분 변환($`A \equiv C \land B \equiv D`)을 복원하는 합류성의 귀결
  * [§11.5](chapter-11/index.html#ch11-v2-s5)
*
  * [진행](glossary/index.html#term-progress)
  * `Dep.progress`
  * 닫힌 잘 타입된 모든 의존 식은 이미 값이거나 값 호출 실행 걸음을 밟음
  * [§11.6](chapter-11/index.html#ch11-v2-s6)
*
  * [보존](glossary/index.html#term-preservation)
  * `Dep.preservation`
  * 적형 문맥에서의 모든 값 호출 실행 걸음이 원래의 의존 타입을 그대로 유지함
  * [§11.7](chapter-11/index.html#ch11-v2-s7)
:::

타입이 계산을 거친 뒤에도 불 응답이 함수처럼 잘못 적용되지 않는다고 어떻게 보장할까? $`T(b)` 같은 조건식 타입은 $`b`가 줄어들면서 바깥 생성자가 바뀌므로 축약 전에 최외곽 생성자만 비교하는 방식은 건전하지 않고, 반대로 대칭 변환 $`A \equiv B`는 등식을 *거꾸로* 읽고 임의의 우회 경로로 이어 붙이는 일을 허용한다. 4–10장에서 미루어 둔 모든 부정 명제—$`\mathsf{Bool} \not\equiv \mathsf{Bool} \to \mathsf{Bool}`, $`\mathsf{Bool} \not\equiv \mathsf{U}_0`, 변환 가능한 두 곱은 정의역과 공역도 각각 변환 가능하다는 성질—는 모두 빠진 쐐기돌 하나를 가리키고 있었다. 이 장에서 그 쐐기돌을 놓는다. 임의의 병렬 환원을 공통 환원 결과에서 합류시키고, 생성자 분리와 단사성을 끌어내며, 의존 진행과 보존을 증명하여 `check fuel [] t A = .ok ()`에서 실행 안전성에 이르는 이 책의 보증 사슬을 완성한다.

# 11.1 머리 생성자를 구별하려면
%%%
tag := "ch11-v2-s1"
number := false
%%%

5장에서 즉시 모드 응답 $`T(\mathsf{true})`는 변환으로 $`\mathsf{Bool}` 타입을 얻는 반면, 질의 모드 응답 $`T(\mathsf{false})`는 $`\mathsf{Bool} \to \mathsf{Bool}` 타입을 얻는다. 만약 $`\mathsf{Bool}`과 $`\mathsf{Bool} \to \mathsf{Bool}`이 변환 가능하다면 `Has.conv`가 리터럴 $`\mathsf{true}`를 함수 자리에 놓아 실행 중에 $`\mathsf{true}\ \mathsf{true}`가 막히게 된다. 왜 $`\mathsf{Bool} \not\equiv \mathsf{Bool} \to \mathsf{Bool}`을 증명하는 일이 자명하지 않을까? `Conv`에 `Conv.symm`과 `Conv.trans`가 들어 있기 때문이다. 가상의 유도는 $`\mathsf{Bool}`을 거꾸로 부풀려 거대한 β 축약 가능식, 조건식, 사영, `natrec` 호출의 덩어리로 만든 뒤 다시 앞으로 줄여 나갈 수도 있다.

이런 모든 지그재그 사슬을 한꺼번에 배제하기 위해 양방향 등식을 공통 식 $`w`에서 만나는 *순방향* 다단계 경로 $`a \Rightarrow^* w`와 $`b \Rightarrow^* w`로 바꾼다. $`a \equiv b`가 어떤 $`w`에서 $`a`와 $`b`가 합류한다는 조건과 필요충분임을 증명하고 나면, 이미 드러난 두 타입 생성자(`Bool`, `Π`, `Σ`, `Id`, `Nat`, `Unit`, `Empty`, `Uᵢ`)는 같은 머리 생성자가 아닌 한 결코 변환 가능할 수 없다. 순방향 환원은 드러난 타입 머리를 절대 바꾸지 않기 때문이다!

이 장 주소에서 단순 언어의 진행과 보존을 찾던 독자는 [3.4절](chapter-03/index.html#ch03-v2-s4)과 [3.5절](chapter-03/index.html#ch03-v2-s5)에서 그 내용을 읽을 수 있다.

# 11.2 순방향 환원과 실행
%%%
tag := "ch11-v2-s2"
number := false
%%%

왜 값 호출 실행 `Step`($`\to_v`)에 대해 직접 합류성을 증명하지 않을까? `Conv`는 `Step`이 움직이지 않는 자리—`λ`와 `Π` 바인더 아래, 열린 조건식의 가지 안쪽, 값이 아닌 인자 자리—에서도 계산하기 때문이다. 바인더가 없는 닫힌 항에서조차 변환 등식은 값 호출 실행 걸음보다 먼저 작동할 수 있다.

주석 붙은 영의 후속자에 앞수 제거자를 적용한 `delayedPred = natrec[z. Nat] 0 (k r. k) (S (0 : Nat))`을 보자. `Conv`에서는 주석이 지워지기를 기다리지 않고 `Conv.natrecSucc`가 곧바로 주석 붙은 앞수 `(0 : Nat)`을 꺼낸다. 그러나 값 호출 `Step`에서는 `Step.natrecSucc`가 `S` 안쪽의 앞수가 `Value`이기를 요구하는데 `(0 : Nat)`은 값이 *아니다*! 실행은 먼저 `Step.natrecArg (Step.succArg Step.annErase)`로 안쪽 주석부터 지워야 한다.

```lean
namespace Dep.Ch11Text
open Check NatExamples

def delayedPred : E :=
  .natrec .nat .zero (.var 1) (.succ (.ann .zero .nat))

example : Conv delayedPred (.ann .zero .nat) := .natrecSucc

example : Step delayedPred
    (.natrec .nat .zero (.var 1) (.succ .zero)) :=
  .natrecArg (.succArg .annErase)

example : ¬ Step delayedPred (.ann .zero .nat) := by
  intro h
  cases h with
  | natrecSucc v => cases v
```

첫 선언에는 타이핑이나 값 전제가 필요 없다. 셋째 증명은 `Step`을 역전한다. 가능한 뿌리 규칙은 `natrecSucc v`뿐인데 `Value`에는 `E.ann` 생성자가 없으므로 `cases v`가 목표를 닫는다. 역으로 모든 실행 걸음 `Step t u`는 적법한 순방향 변환 걸음(`Step.conv`)이므로, 제약 없는 순방향 환원에 대해 합류성을 증명하면 타입 수준 계산과 실행 걸음을 모두 포괄한다.

# 11.3 병렬 환원과 치환
%%%
tag := "ch11-v2-s3"
number := false
%%%

제약 없는 *한 걸음* 환원조차 β 걸음이 인자를 복제할 때는 한 걸음 다이아몬드 성질을 잃는다. $`a \to a'`일 때 $`(\lambda x.\,\langle x, x\rangle)\,a`의 뿌리를 줄이면 $`\langle a, a\rangle`가 되는데, 여기서 $`\langle a', a'\rangle`에 이르려면 한 걸음이 아니라 *두 걸음*이 필요하기 때문이다. Tait와 Martin-Löf는 겹치지 않는 임의 개수의 축약 가능식을 한 걸음에 동시에 줄이는 *병렬 환원* $`t \Rightarrow u`(`Par t u`)를 도입해 이 문제를 해결했다.

`Par`에서는 모든 생성자가 바인더 아래를 포함해 모든 자식을 병렬로 줄이는 합동 규칙을 가지며, 모든 계산 등식은 살아남는 부분항을 병렬로 줄이면서 뿌리 축약 가능식을 수축하는 뿌리 규칙을 가진다. 모든 합동 규칙이 0개의 축약도 허용하므로 반사성 `Par.rfl`($`t \Rightarrow t`)이 모든 식에서 성립하고, `Par.conv`가 모든 병렬 걸음을 `Conv` 유도로 바꾼다.

*증명 전략 (`Par.sub`).* $`b \Rightarrow b'`이고 $`a \Rightarrow a'`인 β 겹침에서, 안쪽 환원과 함께 바깥 적용을 줄이면 $`b'[a'/x]`가 나오는 반면 바깥 β만 줄이면 $`b[a/x]`가 나온다. 둘을 잇는 핵심이 병렬 치환 보조정리다. $`b \Rightarrow b'`이고 모든 인덱스 $`i`에서 $`\sigma(i) \Rightarrow \sigma'(i)`이면 $`b[\sigma] \Rightarrow b'[\sigma']`이다. $`\sigma`와 $`\sigma'`에 대해 일반화한 채 $`b \Rightarrow b'`에 대한 구조적 귀납법으로 증명한다. 바인더를 건널 때 `lift`는 `#0`을 고정하고(`#0 ⇒ #0`) 각 `σ(i) ⇒ σ'(i)`를 `ren Nat.succ`로 밀어 올린다. 2-바인더 `natrec` 단계를 건널 때는 `lift`를 두 번 적용해 `#0`(재귀 결과)과 `#1`(앞수)을 모두 보호한다.

```lean
example (b : Par t u) (a : Par x y) :
    Par (inst t x) (inst u y) := b.inst a

example : lift (single .zero) 1 = .zero := rfl

example : lift (lift (single .zero)) 1 = .var 1 := rfl
```

2-바인더 단계에서 인덱스 `1`은 묶인 앞수 `k`를 가리킨다. 한 번만 들어 올리면 `k`가 잘못 `.zero`로 치환되며, 두 번 들어 올려야 `.var 1`이 보존된다.

*표 11.1 (4부의 네 가지 환원 및 변환 관계).*

:::table +header
*
  * 관계
  * 표기 및 Lean 이름
  * 방향과 범위
  * 핵심 구조 정리
*
  * 값 호출 실행 걸음
  * $`t \to_v u` (`Step t u`)
  * 순방향, 최외곽 평가 위치, 값 전제 요구
  * `progress` 및 `preservation`
*
  * 병렬 환원
  * $`t \Rightarrow u` (`Par t u`)
  * 순방향, 어디서나 동시 적용(바인더 아래, 열린 항 포함)
  * `Par.triangle` ($`u \Rightarrow \mathrm{cd}(t)`)
*
  * 다단계 병렬 경로
  * $`t \Rightarrow^* u` (`ParStar t u`)
  * `Par`의 반사 추이 폐포
  * `ParStar.confluent`
*
  * 정의적 변환
  * $`a \equiv b` (`Conv a b`)
  * 등식과 합동의 대칭 동치 폐포
  * `conv_iff_join` ($`a \equiv b \iff \mathrm{Join}\ a\ b`)
:::

# 11.4 완전 전개와 다이아몬드
%%%
tag := "ch11-v2-s4"
number := false
%%%

`call = (λx. x) (0 : Nat)` 위의 구체적인 겹침을 추적해 보자. `call`에서 병렬 환원은 두 가지 서로 다른 부분 선택을 할 수 있다.
1. `callRoot`는 바깥 β 축약 가능식만 줄이고 인자는 그대로 두어 `call ⇒ (0 : Nat)`으로 간다.
2. `callInside`는 바깥 적용을 유지한 채 안쪽 주석을 지워 `call ⇒ (λx. x) 0`으로 간다.

병렬 걸음 한 번을 더 밟으면 두 갈래가 모두 `0`에서 다시 만난다. 남은 주석을 지우면 `(0 : Nat) ⇒ 0`이 되고, β를 작동시키면 `(λx. x) 0 ⇒ 0`이 된다.

```lean
def call : E := .app (.lam (.var 0)) (.ann .zero .nat)
def onlyArg : E := .app (.lam (.var 0)) .zero

theorem callRoot : Par call (.ann .zero .nat) :=
  .beta .var (Par.rfl _)

theorem callInside : Par call onlyArg :=
  .app (.lam .var) (.annErase .zero)

example : Par (.ann .zero .nat) .zero ∧ Par onlyArg .zero :=
  ⟨.annErase .zero, .beta .var .zero⟩

example : cd call = .zero := rfl
```

*단계별 추적: 복제하는 β 겹침이 왜 한 걸음 다이아몬드를 깨뜨리며 `Par` + `cd`가 이를 한 걸음에 닫는가.* 위 `call`에서는 본체 `#0`이 매개변수를 한 번만 썼다. 이제 바깥 λ가 인자를 쌍의 두 성분으로 복제하는 `dupCall = (λx. ⟨x, x⟩) ((λy. y) true)`를 보자. 바깥 β 축약 가능식만 줄이면 `dupCall ⇒ ⟨(λy. y) true, (λy. y) true⟩`가 되어 줄어들지 않은 안쪽 축약 가능식이 두 벌로 복제되므로, 한 걸음 환원에서는 `⟨true, true⟩`에 도달하는 데 순차적인 걸음 *두 번*이 필요해지는 반면, 안쪽 β 축약 가능식만 줄이면 `dupCall ⇒ (λx. ⟨x, x⟩) true`가 된다. 완전 전개 `cd dupCall`은 드러난 *두* β 축약 가능식을 동시에 수축해 `⟨true, true⟩`를 계산하고, `Par.pair`는 두 성분에서 `.beta`를 한꺼번에 작동시켜 복제된 갈래를 병렬 걸음 *한 번*에 합류시킨다.

```lean -keep
def idTrue : E := .app (.lam (.var 0)) (.lit true)
def dupCall : E :=
  .app (.lam (.pair (.var 0) (.var 0))) idTrue

example : cd dupCall = .pair (.lit true) (.lit true) := rfl

example :
    Par dupCall (.pair idTrue idTrue) ∧
    Par (.pair idTrue idTrue) (cd dupCall) ∧
    Par dupCall
      (.app (.lam (.pair (.var 0) (.var 0))) (.lit true)) ∧
    Par (.app (.lam (.pair (.var 0) (.var 0))) (.lit true))
      (cd dupCall) :=
  ⟨.beta (.pair .var .var) (Par.rfl _),
   .pair (.beta .var .lit) (.beta .var .lit),
   .app (.lam (.pair .var .var)) (.beta .var .lit),
   .beta (.pair .var .var) .lit⟩
```

Masako Takahashi는 공통 도착점이 단순히 *존재*할 뿐 아니라 출발 식 $`t` 하나만으로 결정론적으로 계산된다는 사실을 관찰했다! $`t`에 대한 구조적 재귀로 *완전 전개* `cd t`를 정의하자. $`t`의 뿌리에 드러난 축약 가능식(`(λx. b) a`, `if true then t else e`, `fst ⟨a, b⟩`, `transport[P] (refl a) r`, `(t : A)`, 또는 `0`이나 `S k` 위의 `natrec`)이 있으면 `cd`는 부분항들의 재귀적 `cd`를 써서 그 뿌리 축약 가능식을 수축하고, 그렇지 않으면 $`t`의 자식들에 `cd`를 적용한다.

*증명 전략 (`Par.triangle`과 `Par.diamond`).* 두 환원의 쌍에 대해 이차 경우 분석으로 $`\forall u\ v,\ t \Rightarrow u \to t \Rightarrow v \to \exists w,\ u \Rightarrow w \land v \Rightarrow w`를 증명하는 대신, 인자가 하나뿐인 Takahashi의 *삼각형 정리*—모든 $`t \Rightarrow u`에 대해 $`u \Rightarrow \mathrm{cd}(t)`—를 증명한다. $`t`에 대해 귀납하면서(`.app (.lam b) a` 같은 뿌리 축약 가능식은 두 층까지 살핌) `cd t`가 뿌리를 줄이고 `t ⇒ u`가 합동을 썼을 때 `Par.inst` / `Par.inst2`를 적용한다. `triangle`을 $`t \Rightarrow u`와 $`t \Rightarrow v`에 각각 한 번씩 두 번 적용하면 단일 결정론적 목표 $`w = \mathrm{cd}(t)`에서 한 걸음 다이아몬드가 닫힌다! 참고로 `cd`는 *현재 드러난* 축약 가능식만 줄이며 새로 생겨난 축약 가능식까지 미리 줄이지는 않는다.

```lean
example : cd (.natrec .nat .zero (.var 0) (.succ .zero)) =
    .natrec .nat .zero (.var 0) .zero := rfl

example (p : Par t u) : Par u (cd t) := p.triangle
```

:::figureDiagram "ch11-confluence-diamond"
`call = (λx. x) (0 : Nat)` 위의 대화형 Takahashi 다이아몬드: `callRoot`, `callInside`, 그리고 `Conv ↔ Join`과 `Π` 단사성을 닫는 `cd(t)` 삼각형을 단계별로 확인하라.
:::

# 11.5 합류성, 분리, 단사성
%%%
tag := "ch11-v2-s5"
number := false
%%%

*정리 11.1 (합류성).* 유한 번의 병렬 환원 경로를 $`t \Rightarrow^* u`(`ParStar t u`)로 쓴다.
1. 같은 출발점에서 나온 임의의 두 병렬 경로 $`t \Rightarrow^* u`와 $`t \Rightarrow^* v`는 $`u \Rightarrow^* w`와 $`v \Rightarrow^* w`를 만족하는 어떤 $`w`에서 만난다(`ParStar.confluent`).
2. 두 식이 정의적으로 변환 가능하다($`a \equiv b`)는 것은 공통 병렬 환원 결과를 가진다($`\exists w,\ a \Rightarrow^* w \land b \Rightarrow^* w`, `conv_iff_join`)는 것과 필요충분이다.

*증명 전략.* 한 걸음 다이아몬드를 타일처럼 이어 붙여 띠 보조정리(`Par.strip`: 한 걸음 $`t \Rightarrow u`와 경로 $`t \Rightarrow^* v`가 어떤 $`w`에서 $`u \Rightarrow^* w` 및 한 걸음 $`v \Rightarrow w`로 만남)를 얻은 뒤 첫 경로에 대해 귀납해 `ParStar.confluent`를 얻는다. 합류성 덕분에 `Join a b`($`\exists w,\ a \Rightarrow^* w \land b \Rightarrow^* w`)가 추이적(`Join.trans`)이 되므로, `Conv a b`에 대한 구조적 귀납법이 모든 계산 등식, 합동, 대칭, 추이 단계를 `Join`으로 보내고(`Conv.join`), 역방향 `Join.conv`는 두 순방향 경로를 `Conv.trans ha.conv (.symm hb.conv)`로 읽어 낸다.

```lean
example (p : ParStar t u) (q : ParStar t v) :
    ∃ w, ParStar u w ∧ ParStar v w := p.confluent q

example : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w :=
  conv_iff_join
```

:::disclosure
Lean 4 형식화 · `Dep.conv_iff_join`

동반 모듈 `DTBook.Demo.Ch11`이 `Par.strip`, `ParStar.confluent`, `conv_iff_join`, 머리 생성자 분리 `Conv.separation`, 그리고 생성자 단사성(`Conv.pi_inj`, `Conv.sigma_inj`, `Conv.id_inj`)을 증명한다. [전체 증명 보기](lean/Ch11.html#conv_iff_join).
:::

*따름정리 11.2 (분리와 단사성).*
1. 서로 다른 드러난 타입 머리(`Uᵢ`, `Bool`, `Π`, `Σ`, `Id`, `Nat`, `Unit`, `Empty`)는 결코 변환 가능하지 않으며(`Conv.separation`), $`\mathsf{U}_i \equiv \mathsf{U}_j \implies i = j`이다(`Conv.univ_inj`).
2. 성분을 지닌 타입 생성자는 변환 아래에서 단사다. $`\Pi x{:}A.\,B \equiv \Pi x{:}C.\,D \implies A \equiv C \land B \equiv D`이며(`Conv.pi_inj`), `Σ`, `Id`, `S`에 대해서도 마찬가지다.

*증명 전략.* `Par`의 어느 규칙도 드러난 타입 생성자를 뿌리에서 수축하지 않으므로 `ParStar.form_eq`가 모든 순방향 경로를 따라 `Form` 태그를 보존한다. 드러난 두 타입 머리 사이에 `Conv a b`가 성립하면 `conv_iff_join`이 *두* 태그를 동시에 지닌 공통 환원 결과 `w`를 주어 태그(와 우주 층)가 일치해야 한다. 두 곱 `.pi A B`와 `.pi C D`에 대해서는 경로 역전 `ParStar.pi_inv`가 `w = .pi W₁ W₂`와 함께 `A`와 `C`를 `W₁`에서, `B`와 `D`를 `W₂`에서 합류시키는 성분 경로를 준다.

```lean
example (h : Conv .bool (.univ i)) : False := by
  cases h.separation (k := .bool) (l := .univ i) rfl rfl

example (h : Conv (.pi A B) (.pi C D)) : Conv A C ∧ Conv B D :=
  h.pi_inj
```

# 11.6 정준형과 진행
%%%
tag := "ch11-v2-s6"
number := false
%%%

머리 분리를 손에 넣었으므로, 유도가 임의 개수의 `Has.conv` 규칙으로 끝날 수 있는 의존 타입에서도 마침내 1부의 정준형을 확장할 수 있다!

*정리 11.3 (진행).* 닫힌 잘 타입된 모든 식(`Has [] t A`)에 대해 `Value t`가 성립하거나 `Step t u`인 `u`가 존재한다.

*증명 전략.* 먼저 `Has Γ t A`에 대한 귀납으로 `Has.value_form`을 증명한다. 임의의 값 `Value t`는 `A`와 변환 가능하고 드러난 `Form`이 `Canonical k t`(`Uᵢ`는 타입 값, `Bool`은 리터럴, `Π`는 `λ`, `Σ`는 값 쌍, `Id`는 `refl v`, `Nat`은 `0` 또는 `S v`, `Unit`은 `tt`, `Empty`는 값 *없음*)와 일치하는 자연스러운 타입 `X`를 가진다. `value_form`과 `Conv.separation`을 결합하면 `Has.canonical`이 나온다. 이어서 `Γ = []`와 함께 `Has Γ t A`에 대해 귀납해 `progress`를 증명한다. `[]`에서 변수는 불가능하고, 형성과 도입(부분항이 값으로 나아간 뒤)은 값이며, 정준 값 위의 모든 제거 구문은 계산 규칙(`Step.beta`, `Step.iteTrue`/`False`, `Step.elimTrue`/`False`, `Step.fstPair`/`sndPair`, `Step.transportRefl`, `Step.natrecZero`/`Succ`)을 작동시킨다(`Empty`에는 정준 값이 없으므로 값 위의 `absurd`는 공허하게 닫힌다!).

```lean
example (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    Canonical .pi t := h.canonical v c rfl

example (h : Has [] t A) : Value t ∨ ∃ u, Step t u :=
  progress h
```

# 11.7 의존 타입에서의 보존
%%%
tag := "ch11-v2-s7"
number := false
%%%

*정리 11.4 (보존).* `WF Γ`, `Has Γ t A`, `Step t u`이면 `Has Γ u A`이다.

*증명 전략.* `Step t u`를 분석하면서 타입 유도 `Has Γ t A`에 대해 귀납하되, 1부에는 없던 세 가지 메타이론 기둥을 사용한다.
1. *타입 적법성(`Has.valid`):* 임의의 `WF Γ`에서 `Has Γ t A`는 $`\exists i,\ \Gamma \vdash A : \mathsf{U}_i`를 함의하여, 줄어든 항의 자연스러운 타입을 원래 타입 `A`로 되돌릴 때마다(`Has.castTo`) `Has.conv`가 요구하는 우주 검증 전제를 공급한다.
2. *β 걸음에서의 생성자 단사성:* `Step.beta`에서 `Has.lam_inv_typed`는 $`\Gamma, x{:}A' \vdash b : B'`와 함께 어떤 $`\Pi x{:}A'.\,B' \equiv \Pi x{:}A.\,B`를 준다. `Conv.pi_inj`가 이를 $`A' \equiv A`(`Has.inst` 전에 인자 $`a : A`를 $`A'`로 변환)와 $`B' \equiv B`($`B'[a/x]`를 다시 $`B[a/x]`로 변환)로 쪼갠다. 마찬가지로 `Step.fstPair`/`sndPair`는 `Conv.sigma_inj`를 쓰고, `Step.transportRefl`은 `Conv.id_inj`로 두 끝점 $`a \equiv b`를 묶어 $`P[a/x] \equiv P[b/x]`를 얻는다.
3. *의존 인자 걸음:* 인자나 분기 대상이 한 걸음 갈 때(`appArg`, `elimCond`, `pairL`, `sndArg`, `reflArg`, `natrecArg`에서의 $`t \to_v u`), 결과 타입 자체가 $`P[t/z]`에서 $`P[u/z]`로 바뀌며 `Step.conv` + `Conv.inst_arg`가 두 타입을 이어 준다!

:::annotatedFormula
분기 대상 걸음(`natrecArg`)에 걸친 의존 타입 보존의 구조 해부

$$`\dfrac{\overbrace{\Gamma \vdash \mathsf{natrec}[z.P]\ z_0\ s\ u : P[u/z]}^{\text{1. IH re-types at new scrutinee } u} \qquad \overbrace{P[u/z] \equiv P[t/z]}^{\text{2. } u \equiv t \text{ via \texttt{d.conv.symm.inst\_arg}}} \qquad \overbrace{\Gamma \vdash P[t/z] : \mathsf{U}_i}^{\text{3. validity at old } t}}{\Gamma \vdash \mathsf{natrec}[z.P]\ z_0\ s\ u : P[t/z]}\;\textsf{Conv}`

* *1. 새 지표에서의 타입 부여:* 귀납가정 `preservation wf tT d`로 한 걸음 간 분기 대상이 `Has Γ u .nat`을 유지하므로, `Has.natrec`이 제거자에 타입 `inst P u`($`P[u/z]`)를 준다.
* *2. 실행 걸음을 타입 변환으로 들어 올리기:* 모든 실행 걸음 `d : Step t u`는 `d.conv : Conv t u`를 함의하며, 이를 뒤집어 `P`에 인스턴스화하면(`d.conv.symm.inst_arg P`) `Conv (inst P u) (inst P t)`를 얻는다.
* *3. 원래 지표에서의 우주 검증:* `tT.inst_type p`가 *원래* 타입 `inst P t`($`P[t/z]`)가 여전히 `Uᵢ`에 속함을 보증해 `Has.conv`를 완성한다.
:::

`natrecArg`에 대해 아래 Lean 유도는 그 `Has.conv` 다리의 세 전제를 명시적으로 보여 준다. `natrecSucc`에서는 `Has.succ_inv`로 앞수를 역전한 뒤 계산하지 않은 재귀 호출과 함께 `Has.instantiateStep`으로 대입한다.

```lean
theorem recArgTyped (wf : WF Γ) (d : Step t u)
    (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero))
    (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (tT : Has Γ t .nat) :
    Has Γ (.natrec P z s u) (inst P t) :=
  .conv (.natrec p zT sT (preservation wf tT d))
    (d.conv.symm.inst_arg _) (tT.inst_type p)
```

*단계별 유도와 흔한 함정: `Step.beta`에서 한 단계 역전이 실패하는 이유와 `Conv.pi_inj` + `Has.valid`가 틈을 메우는 법.* `WF Γ`, `Has Γ (.app (.lam b) v) T`, `Value v`가 성립해 `Step.beta`가 `(.app (.lam b) v) →ᵥ inst b v`로 한 걸음 나아간다고 하자. 3장의 단순 타입 계산에서는 적용 유도에 `cases`를 쓰면 정확히 같은 정의역 `A`와 공역 `B`를 가진 `HasType.lam`이 즉시 드러났다. 그러나 `Dep.Has`에서는 바깥 적용뿐 아니라 안쪽 함수 유도 `Has Γ (.lam b) (.pi A B)` *자체*도 임의 길이의 `Has.conv` 사슬로 끝날 수 있어(`T(false)`에서 타입을 받아 `Bool → Bool`로 변환된 `flip`을 떠올려 보라!) 순진한 `cases`가 통하지 않는다. `Has Γ (inst b v) (inst B v)`를 다시 조립하려면 다섯 단계가 맞물려야 한다.

1. *변환을 거슬러 올라가는 λ 역전(`lam_inv_typed`):* `Has Γ (.lam b) (.pi A B)` 끝에 이어진 `Has.conv` 단계들에 대해 귀납하여 $`\Gamma \vdash \Pi x{:}A'.\,B' : \mathsf{U}_k`, $`\Gamma, x{:}A' \vdash b : B'`, 그리고 $`\Pi x{:}A'.\,B' \equiv \Pi x{:}A.\,B`를 만족하는 원래 도입 곱 $`\Pi x{:}A'.\,B'`를 복원한다.
2. *곱 단사성(`Conv.pi_inj`):* 합류성이 안겨 준 따름정리 11.2를 적용해 $`\Pi x{:}A'.\,B' \equiv \Pi x{:}A.\,B`를 정의역 변환 $`A' \equiv A`와 공역 변환 $`B' \equiv B`로 쪼갠다.
3. *인자 정의역 강제 변환(`Has.conv`):* $`\Gamma \vdash \Pi x{:}A'.\,B' : \mathsf{U}_k`를 역전해 우주 검증 전제 $`\Gamma \vdash A' : \mathsf{U}_i`를 얻은 뒤, 호출 인자 $`\Gamma \vdash v : A`를 $`A \equiv A'`를 따라 $`\Gamma \vdash v : A'`로 옮긴다.
4. *의존 치환(`Has.inst`):* $`\Gamma, x{:}A' \vdash b : B'`에 $`v : A'`를 대입해(보조정리 5.4) $`\Gamma \vdash b[v/x] : B'[v/x]`를 얻는다.
5. *대입된 공역의 역변환(`Conv.inst_fn` + `Has.valid`):* $`B' \equiv B`를 대입 너머로 들어 올려 $`B'[v/x] \equiv B[v/x]`를 만들고, `WF Γ`에서 `Has.valid`로 도착 우주 검증 전제 $`\Gamma \vdash B[v/x] : \mathsf{U}_j`를 뽑아내어 `Has.conv`로 $`\Gamma \vdash b[v/x] : B[v/x]`를 결론짓는다.

*표 11.2 (3장의 단순 타입 안전성 vs 11장의 의존 타입 안전성).*

:::table +header
*
  * 증명 의무
  * 단순 타입 언어(3장)
  * 의존 타입 언어(11장)
*
  * `λ` 및 값에 대한 역전
  * `HasType`에 대한 직접 한 단계 `cases`
  * 뒤따르는 `Has.conv`에 걸친 귀납(`lam_inv_typed`, `value_form`)
*
  * `Bool`과 `→`/`Π`의 분리
  * 구문 부등식 `Ty.bool ≠ Ty.arr A B`
  * 합류성 + 머리 불변성(`conv_iff_join`, `Conv.separation`)
*
  * `λ`와 `app` 정의역 대조
  * `HasType.app`에서의 구문 일치
  * 곱 단사성 `Conv.pi_inj` + 인자 `Has.conv`
*
  * 인자 걸음 `a →ᵥ a'`
  * 바깥 적용 타입 `B`가 `a`를 언급하지 않음
  * `Step.conv` + `Conv.inst_arg` + `Has.valid`로 `B[a'/x] ≡ B[a/x]` 연결
:::

# 11.8 검사 성공에서 실행 안전성으로
%%%
tag := "ch11-v2-s8"
number := false
%%%

이제 2부, 3부, 4부를 하나의 종단간 정리로 묶을 수 있다. 실행 가능한 양방향 검사기가 닫힌 프로그램을 받아들이기만 하면, 그 프로그램은 임의의 유한 번 값 호출 실행 걸음 뒤에도 결코 막히지 않는다!

*따름정리 11.5 (검사 성공 뒤의 안전성).* `infer fuel [] t = .ok A` 또는 `check fuel [] t A = .ok ()`이고 `Steps t u`가 `t`에서 출발하는 임의의 유한 실행 경로이면 `Value u ∨ ∃ w, Step u w`이다.

*증명 전략.* 9장의 건전성(`infer_sound` 또는 `check_sound`)을 적용해 선언적 유도 `Has [] t A`를 복원한다. 적형 빈 문맥 `WF.nil`에서 유한 경로 `Steps t u`를 따라 정리 11.4(`Steps.preservation`)를 접어 올려 `Has [] u A`를 얻은 뒤 `u`에서 정리 11.3(`progress`)을 적용한다. `fuel`은 정적 타입 검사만 제한할 뿐, 실행 안전성은 걸음 수 상한이 없는 임의 길이의 유한 실행 `Steps t u` 전체에서 성립한다!

```lean
theorem annotatedDoublePath :
    Steps (.app (.ann double (arr .nat .nat)) (num 2)) (num 4) :=
  .head (.appFun .annErase) double_two_runs

example : Value (num 4) ∨ ∃ w, Step (num 4) w :=
  infer_safe double_two_inferred annotatedDoublePath

example (h : check fuel [] t A = .ok ()) (run : Steps t u) :
    Value u ∨ ∃ w, Step u w := check_safe h run
```

:::disclosure
Lean 4 형식화 · `Dep.Check.check_safe`

동반 모듈 `DTBook.Demo.Ch11Safety`가 `Has.valid`, `progress`, `preservation`, `safety`, 그리고 종단간 검사기 따름정리 `infer_safe`와 `check_safe`를 증명한다. [전체 증명 보기](lean/Ch11Safety.html#Check.check_safe).
:::

비어 있지 않은 적형 문맥의 열린 변수는 타입 합성에 성공하더라도 다음 실행 걸음이 없을 수 있다. 그래서 `infer_safe`와 `check_safe`는 빈 문맥 `[]`을 지정하는 반면, `preservation` 자체는 모든 적형 문맥 `WF Γ`에서 성립한다.

# 11.9 비교와 실행이 멈췄을 때 알 수 있는 것
%%%
tag := "ch11-v2-s9"
number := false
%%%

합류성은 마지막 수확 하나를 더 안겨 준다. 9장에서 건전성은 검사기가 `.mismatch`를 돌려줄 때 아무 말도 하지 않았다. 이제 `compare fuel A B`가 깊은 축약을 마치고 `.mismatch`를 보고할 때마다 두 식이 *증명 가능하게 변환 불가능*(`¬ Conv A B`)함을 보일 수 있다!

머리 탐색 `whnf`는 `λ`에서 멈추는 반면, 깊은 탐색(`reduce true`)은 바인더 아래로 계속 들어가 안쪽 주석까지 지운다. `next true r = none`이면 식 `r`은 구문 술어 `Normal r`(트리 어디에도 축약 가능식이 없음)을 만족한다. `Normal.par_eq`에 의해 정규형 식은 `Par`에서 자기 자신으로만 줄어들므로, `conv_iff_join`에 의해 변환 가능한 두 정규형은 *구문적으로 완전히 같은 트리*여야 한다(`Normal.unique`)!

*정리 11.6 (비교 불일치).* `compare fuel A B = .mismatch`이면 `¬ Conv A B`이다. 역으로 `compare fuel A B`가 `.exhausted`를 돌려주지 않을 때는 `¬ Conv A B`가 `compare fuel A B = .mismatch`를 함의한다.

*증명 전략.* `compare`를 펼치면 `.mismatch`는 `reduce true fuel A`와 `reduce true fuel B`가 모두 `.ok ⟨a, ha⟩`와 `.ok ⟨b, hb⟩`로 성공하고 `a ≠ b`일 때만 반환된다. `reduce_outcome`에 의해 `a`와 `b`는 모두 `Normal`이다. 만약 `Conv A B`가 성립한다면 `ha.symm` 및 `hb`와의 추이성으로 `Conv a b`가 되어 `Normal.unique`가 `a = b`를 강제하므로 모순이다!

예산 `0`에서는 `T true`와 `T false`를 비교할 때 어느 조건식도 줄이기 전에 소진되지만, 예산 `1`에서는 둘 다 정규형 `Bool`과 `Bool → Bool`로 줄어들어 `compare 1`이 `¬ Conv (T (.lit true)) (T (.lit false))`를 보증한다.

```lean
example : compare 0 (T (.lit true)) (T (.lit false)) =
    .exhausted := rfl

example : compare 1 (T (.lit true)) (T (.lit false)) =
    .mismatch := rfl

example : ¬ Conv (T (.lit true)) (T (.lit false)) :=
  compare_mismatch_correct (fuel := 1) rfl

example : compare 0 (.lam (.ann .zero .nat)) (.lam .zero) =
    .exhausted := rfl

def bareCall : E := .app (.lam (.var 0)) (.lit true)

example : Has [] bareCall .bool :=
  .app (.lam (.pi .bool .bool) (.var .here)) .lit

example (n : Nat) : infer (n + 2) [] bareCall = .mismatch := rfl
```

:::disclosure
Lean 4 형식화 · `Dep.Check.compare_mismatch_correct`

동반 모듈 `DTBook.Demo.Ch11Comparison`이 깊은 정규형의 유일성(`Normal.unique`)을 특징짓고 `compare_mismatch_correct : compare fuel A B = .mismatch → ¬ Conv A B`를 증명한다. [전체 증명 보기](lean/Ch11Comparison.html#compare_mismatch_correct).
:::

`.mismatch`의 두 출처를 분명히 구별하자. `compare`가 돌려주는 `.mismatch`는 `Conv A B`를 반증하는 반면, `bareCall = (λx. x) true`에서 `infer`가 돌려주는 `.mismatch`는 `Has [] bareCall .bool`이 유도 가능한데도 맨 람다에 합성 규칙이 없기 때문에 발생한다. 어느 절차에서든 소진(`.exhausted`)은 변환도 타이핑도 판가름하지 못한다. 선택 과제 11.7은 `reduce`가 한 번 성공한 뒤에는 연료를 늘려도 결과가 보존된다는 단조성(`reduce deep n t = .ok r → reduce deep (n + 1) t = .ok r`)을 증명하며, 임의 항에서의 종료를 주장하지는 않는다.

마찬가지로 진행과 보존은 실행이 결코 막히지 않는다는 *부분* 안전성을 보장할 뿐, 정규화나 논리적 무모순성(`Empty`에 닫힌 항이 존재하지 않음)까지 증명하지는 않는다. `empty_never_value`를 보면 닫힌 항 `Has [] t .empty`가 존재할 경우 값에 절대 도달할 수 없어 영원히 걸음을 밟아야 함을 알 수 있다. 우주 전반의 의존 논리 관계(가약 후보) 등으로 의존 언어의 정규화를 증명하면 `Empty`의 닫힌 원소를 배제하고 연료 없이 `Conv`를 결정할 수 있다.

아울러 우리의 구문 깊은 축약기 `compare`(8–11장)와 평가에 의한 정규화([8.8절](chapter-08/index.html#ch08-v2-s8))가 어떻게 대비되는지도 눈여겨보자. `compare`는 de Bruijn 트리를 직접 줄이며 걸음마다 자족적인 `Conv` 증거를 방출하는 반면(정리 11.6에 의해 연료가 충분할 때마다 η 규칙 없는 β/ι 변환 가능성을 판정함), NbE는 의미론적 클로저로 평가한 뒤 새 de Bruijn 레벨 아래에서 되읽는다(반복적인 인덱스 이동을 피하고 `Π`와 `Σ`에 대한 타입 지향 η 확장을 자연스럽게 포함함, 6.6절 참고). *어느* 변환 검사기 설계에서든 연료 한도를 완전히 걷어 내는 일은 똑같이 잘 타입된 의존 식의 정규화 메타정리에 달려 있다.

```lean
end Dep.Ch11Text
```

::::proofExercise
*칠판 연습 11.1 (`conv_iff_join`으로부터 `Bool ≢ Πx:A. B` 증명하기).* `conv_iff_join : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w`와 한 걸음 머리 보존(`Par .bool u → u = .bool` 및 `Par (.pi A B) u → ∃ A' B', u = .pi A' B'`)만을 사용하여 $`\mathsf{Bool} \not\equiv \Pi x{:}A.\,B`의 완결된 칠판 증명을 작성하라.

:::disclosure
증명 개요

1. 유한 경로 `ParStar t w`에 대한 귀납으로 두 불변식을 보인다. `.bool`에서 출발하는 유일한 `Par` 생성자는 `Par.bool`이므로 `ParStar .bool w`이면 `w = .bool`이고, `.pi _ _`에서 출발하는 유일한 `Par` 생성자는 `Par.pi`이므로 `ParStar (.pi A B) w`이면 `∃ C D, w = .pi C D`이다.
2. 귀류법으로 `Conv .bool (.pi A B)`가 성립한다고 가정하자. `conv_iff_join`에 의해 `ParStar .bool w`와 `ParStar (.pi A B) w`를 동시에 만족하는 공통 식 `w`가 존재한다.
3. 1단계에 의해 `w = .bool`이면서 동시에 `w = .pi C D`여야 하므로 `Dep.E`에서 `.bool = .pi C D`가 되는데, `E.bool`과 `E.pi`는 서로 다른 생성자이므로 모순이다!
:::
::::

이 책은 결과 타입이 실행 시점의 값에 의존하는 프로그램을 실행 전에 검사할 수 있는지 묻는 질문에서 출발했다. 두 줄짜리 불 회로에서 시작해 우주를 가로질러 계산하는 타입, 의존 함수(`Π`), 의존 패킷(`Σ`), 동일성 수송(`Id`), 길이 색인 튜플과 귀납(`natrec`), 연료 기반 양방향 검사기(`infer`/`check`), 그 건전성 증명, 그리고 마침내 합류성과 의존 실행 안전성까지 쌓아 올렸다. 이 사슬의 모든 정리는 외부 공리나 `sorry` 없이 Lean 4로 기계화되어 있다.

# 11.10 정의와 정리, Lean에서 찾을 곳
%%%
tag := "ch11-v2-s10"
number := false
%%%

4부의 증명 모듈에서 `Par`와 `ParStar`는 타입 수준 변환을 위한 병렬 환원을, `Step`과 `Steps`는 값 호출 프로그램 실행을 형식화한다.

:::table +header
*
  * 모듈
  * 핵심 정의 및 정리
  * 절
*
  * [`DTBook.Demo.Ch11Parallel`](lean/Ch11Parallel.html)
  * `Par`, `Par.sub`, `Par.inst`, 완전 전개 `cd`, Takahashi의 `Par.triangle`, `Par.diamond`.
  * 11.3–11.4
*
  * [`DTBook.Demo.Ch11`](lean/Ch11.html)
  * `ParStar`, `Par.strip`, `ParStar.confluent`, `conv_iff_join`, `Conv.separation`, `Conv.univ_inj`, `Conv.pi_inj`, `Conv.sigma_inj`, `Conv.id_inj`.
  * 11.5
*
  * [`DTBook.Demo.Ch11Safety`](lean/Ch11Safety.html)
  * 역전 보조정리들, `Has.valid`, `Canonical`, `progress`, `preservation`, `safety`, `Check.infer_safe`, `Check.check_safe`.
  * 11.6–11.8
*
  * [`DTBook.Demo.Ch11Comparison`](lean/Ch11Comparison.html)
  * 구문 정규형 `Normal`, `Normal.unique`, `reduce_normal`, `compare_mismatch_correct`.
  * 11.9
:::

아래 연습 시트와 과제 시트는 이 생성자들과 보조정리들을 사용해 더 작은 유도를 직접 구성한다. Takahashi의 완전 전개 기법은 Masako Takahashi의 “Parallel Reductions in λ-Calculus”(_Information and Computation_ 118(1):120–127, 1995)를 의존 제거자와 타입 주석으로 확장한 것이며, Samuel Mimram의 _Program = Proof_ [§4.2.3](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=174) 및 [§8.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375)도 함께 참고할 수 있다.
