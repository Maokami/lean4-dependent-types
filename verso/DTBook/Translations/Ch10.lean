-- English SHA-256: 2aafa73ca470a6fdd2790c5b06752ffc1e3dfe6a76e96a301551c49ecfb9b723
-- Terminology SHA-256: fb3b2153e717bd71e95d961a3a4f3152faf10946ee9eec2084fe9d7dd269dd07
import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch10
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "자연수와 귀납" =>
%%%
tag := "ch10"
file := "chapter-10"
number := false
%%%

:::chapterGuide
*이 장에서.* 자연수와 의존 제거자 `natrec`, `Unit`, `Empty`를 추가하고, 큰 제거로 길이 색인 응답 튜플을 계산하며, 대상 언어의 항으로 귀납 증명을 구성하고 검사기 건전성을 확장한다.

*선수 지식.* 의존 쌍, 수송, 검사기의 건전성([6장](chapter-06/index.html), [7장](chapter-07/index.html), [9장](chapter-09/index.html)).

*이어지는 내용.* [11장](chapter-11/index.html)에서는 병렬 환원으로 변환의 합류성을 증명하고 검사를 통과한 닫힌 프로그램의 종단간 실행 안전성을 확립한다.
:::

*Lean 4* · [DTBook.Demo.Ch10](lean/Ch10.html) · [공유 언어](lean/Dep.html) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [자연수 제거자](glossary/index.html#term-natural-number-eliminator)
  * `E.natrec`
  * 자연수를 모티브 $`z.P`로 제거하는 의존 재귀 및 수학적 귀납 원리
  * [§10.3](chapter-10/index.html#ch10-v2-s3)
*
  * [큰 제거](glossary/index.html#term-large-elimination)
  * $`P = \mathsf{U}_0`
  * `Tuple n`처럼 값에 대한 재귀로 타입을 계산하기 위해 데이터를 우주로 제거하는 기법
  * [§10.4](chapter-10/index.html#ch10-v2-s4)
*
  * [단위 타입](glossary/index.html#term-unit-type)
  * `E.unit`, `E.tt`
  * 길이 0인 응답 튜플을 끝맺거나 참인 경우를 표시하는 단일 원소 타입
  * [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * [빈 타입](glossary/index.html#term-empty-type)
  * `E.empty`, `E.absurd`
  * 거짓을 나타내며 제거자로 불가능한 가지를 논박하는 원소 없는 타입
  * [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * [명제로서의 타입](glossary/index.html#term-propositions-as-types)
  * $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(\dots)`
  * 타입을 논리 명제로, 잘 타입된 항을 구성적 증명으로 읽는 대응 원리
  * [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * [모티브](glossary/index.html#term-motive)
  * `stepTy P`
  * 값 재귀, 타입 계산, 수학적 귀납을 하나로 통합하는 색인 타입 가족 $`z.P`
  * [§10.3](chapter-10/index.html#ch10-v2-s3)
:::

신호 판독기가 연속 호출에서 응답을 두 개 돌려줘야 하는데 호출자가 실수로 응답이 하나뿐인 열을 건넸다고 하자. 프로그램을 실행하기 전에 타입 검사기가 빠진 응답을 잡아낼 수 있을까? 먼저 불 응답 두 개를 담는 타입을 만든 뒤 개수를 자연수 매개변수로 일반화한다. 이 길이 색인 타입을 계산하는 바로 그 제거 규칙이 수의 계산과 언어 내부의 수학적 귀납 증명까지 똑같이 만들어 낸다.

# 10.1 길이를 아는 응답열
%%%
tag := "ch10-v2-s1"
number := false
%%%

6장에서는 모드 태그 하나와 그 응답을 `Packet`에 함께 저장했다. 이번에는 연속 폴링이 모드를 즉시 불 응답으로 고정한 채 개수 $`n`개의 *연속 응답 묶음*을 요청한다고 하자. 남은 응답이 0개이면 끝 표시 $`\mathsf{tt} : \mathsf{Unit}`만 남는다. 응답이 1개이면 불 값과 끝 표시의 쌍을 저장하며 그 타입은 $`\mathsf{Bool} \times \mathsf{Unit}`이다. 불 응답이 2개이면 쌍을 한 겹 더 중첩한다.

$$`\begin{aligned}\mathsf{Tuple}\ 0 &\;\equiv\; \mathsf{Unit},\\\mathsf{Tuple}\ 1 &\;\equiv\; \mathsf{Bool} \times \mathsf{Unit},\\\mathsf{Tuple}\ 2 &\;\equiv\; \mathsf{Bool} \times (\mathsf{Bool} \times \mathsf{Unit}).\end{aligned}`

개수가 하나 늘어날 때마다 이전 타입 바깥에 새 `Bool × …` 층이 한 겹씩 감싸진다. 호출자가 `Tuple 2`가 기대되는 자리에 응답 한 개짜리 값 $`\langle\mathsf{true},\mathsf{tt}\rangle`를 넘기면, 둘째 성분 $`\mathsf{tt} : \mathsf{Unit}`이 기대되는 안쪽 쌍 타입 $`\mathsf{Bool} \times \mathsf{Unit}`과 맞지 않아 실행 걸음을 단 한 번도 밟기 전에 타입 검사 단계에서 거부된다. 개수마다 별도 정의를 손으로 적는 대신 임의의 개수 $`n : \mathsf{Nat}`에 대해 `Tuple n`을 표현하려면, 자연수와 함께 값뿐 아니라 타입도 계산할 수 있는 제거자가 필요하다.

이 장 주소에서 약화와 치환을 찾던 독자는 [2.7절](chapter-02/index.html#ch02-v2-s7)에서 그 내용을 읽을 수 있다.

# 10.2 형성과 도입
%%%
tag := "ch10-v2-s2"
number := false
%%%

*정의 10.1 (자연수).* 형성 규칙은 `Nat`을 가장 낮은 우주 $`\mathsf{U}_0`에 둔다. 두 도입 규칙은 개수를 영(`E.zero`)에서 시작하고 후속자(`E.succ`)로 임의의 자연수를 하나씩 늘린다.

$$`\dfrac{}{\Gamma\vdash\mathsf{Nat}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash 0:\mathsf{Nat}}\quad\dfrac{\Gamma\vdash k:\mathsf{Nat}}{\Gamma\vdash S k:\mathsf{Nat}}`

$`2`는 $`S(S0)`이고 $`4`는 영에 후속자를 네 번 붙인 항이다. 공유 구문에서 이 식들은 `.zero`와 `.succ`로 조립한 단항 트리다. 값 호출 실행에서 `0`은 값이고, `v`가 값일 때 `S v`도 값이며(`Value.succ`), `Step.succArg`는 인자가 값이 될 때까지 `S` 아래를 계산한다. 보조 함수 `num`은 Lean의 `Nat`을 받아 대응하는 대상 언어 트리를 만든다.

```lean
open Dep Dep.NatExamples

example : Has [] (num 2) .nat := Has.succ (Has.succ Has.zero)
```

# 10.3 의존 제거와 손 계산
%%%
tag := "ch10-v2-s3"
number := false
%%%

5장에서 불 값을 제거할 때는 `lit true`와 `lit false`에 부분항이 없으므로 서로 독립된 두 가지만 있으면 충분했다. 반면 자연수의 제거는 재귀적이다. $`S k`를 다루는 후속자 가지는 앞수 $`k : \mathsf{Nat}`와 함께 타입 $`P[k/z]`에서 이미 계산된 재귀 결과를 둘 다 건네받는다.

*정의 10.2 (자연수 제거).* 자연수 $`z : \mathsf{Nat}`로 색인된 모티브 가족 $`z.P`를 고른다. 영의 경우 $`b`는 타입 $`P[0/z]`인 $`0`에서의 결과를 공급한다. 단계 $`s`는 앞수 $`k : \mathsf{Nat}`와 귀납가정 $`r : P[k/z]`라는 두 변수를 묶어 후속자 타입 $`P[S k/z]`의 결과를 만든다.

$$`\dfrac{\Gamma,z:\mathsf{Nat}\vdash P:\mathsf U_i\quad\Gamma\vdash b:P[0/z]\quad\Gamma,k:\mathsf{Nat},r:P[k/z]\vdash s:P[S k/z]\quad\Gamma\vdash t:\mathsf{Nat}}{\Gamma\vdash\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ t:P[t/z]}`

$$`\begin{aligned}\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ 0&\equiv b\\\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ (S k)&\equiv s[k,\,\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ k]\end{aligned}`

:::annotatedFormula
자연수 제거자와 2-바인더 단계의 구조 해부

$$`\dfrac{\overbrace{\Gamma, z{:}\mathsf{Nat} \vdash P : \mathsf{U}_i}^{\text{1. 1-binder motive}} \quad \overbrace{\Gamma \vdash b : P[0/z]}^{\text{2. base case}} \quad \overbrace{\Gamma, k{:}\mathsf{Nat}, r{:}P[k/z] \vdash s : P[S k/z]}^{\text{3. 2-binder step (\texttt{stepTy P})}} \quad \Gamma \vdash t : \mathsf{Nat}}{\Gamma \vdash \mathsf{natrec}[z.P]\ b\ (k\ r.\,s)\ t : \underbrace{P[t/z]}_{\text{4. target instance}}}`

* *1. 모티브 가족:* `P`는 바인더 *하나*(`#0`이 `z : Nat`) 아래에 놓이며, 타입을 계산할 때의 $`\mathsf{U}_1`을 포함해 임의의 우주 $`\mathsf{U}_i`에 속할 수 있다.
* *2. 영 기저:* `inst P .zero`($`P[0/z]`)에 맞춰 검사한다.
* *3. 2-바인더 단계:* `s` 안에서 가장 가까운 변수 `#0`은 재귀 결과 `r : P[k/z]`이고 `#1`은 앞수 `k : Nat`이다. `stepTy P`는 `P`의 바깥 변수를 두 바인더 너머로 밀어 올리고 `z`를 `S(#1)`에 인스턴스화한다.
* *4. 동시 해소:* `S k`에서 `inst2`는 단일 동시 패스로 `#1`에 `k`를, `#0`에 `natrec[z.P] b s k`를 한꺼번에 대입한다.
:::

두 번째 계산 등식에서 두 대입은 동시에 일어난다. 단계 안에서 `#1`은 앞수, `#0`은 재귀 결과를 가리키는 반면 모티브 가족 안에는 바인더가 하나뿐이다. Lean에서 `stepTy P`는 확장된 문맥 `P :: .nat :: Γ` 안에서의 $`P[S k/z]`를 계산하고, `Conv.natrecSucc`나 `Step.natrecSucc`가 작동할 때 `inst2`가 단계의 두 바인더를 해소한다.

*흔한 함정: `natrecSucc`에서 순차적인 `inst` 두 번이 열린 항을 오염시키는 이유.* 자유 변수 $`n`이 `.var 0`인 열린 문맥 $`\Gamma = (n{:}\mathsf{Nat})`에서 앞수 `#1`과 재귀 결과 `#0`을 모두 언급하는 단계 본체 `s = .pair (.var 1) (.var 0)`을 생각하자. 분기 대상이 $`S(S n)`(`k = .succ (.var 0)`)일 때 재귀 호출 `r = .natrec P b s (.succ (.var 0))` *역시* 바깥 변수 $`n`을 가리키는 `.var 0`을 품고 있다. 만약 단계의 두 바인더를 `inst (inst s r) k`처럼 순차적으로 해소하면, 첫 패스 `inst s r`가 `#0` 자리에 `r`을 대입하고 `#1`을 `#0`으로 낮추어 `.pair (.var 0) r`을 만든다. 이 순간 단계에 묶여 있던 앞수 슬롯 `#0`과 `r` 안의 바깥 자유 변수 `.var 0`이 구별되지 않고 뒤섞인다! 이어지는 둘째 패스 `inst … k`는 `r` 안의 자유 변수 `.var 0`까지 `k = .succ (.var 0)`으로 덮어써 $`S n`을 $`S(S n)`으로 변질시킨다. 동시 치환 `inst2 s k r`은 단일 패스로 `0 ↦ r`, `1 ↦ k`, `j + 2 ↦ .var j`를 한꺼번에 적용하므로 `k`가 `r` 내부로 다시 치환되는 일이 절대 없다.

```lean -keep
namespace NatrecInstPitfall
open Dep

def sDemo : E := .pair (.var 1) (.var 0)
def kDemo : E := .succ (.var 0)
def rDemo : E := .var 0

example : inst2 sDemo kDemo rDemo =
    .pair (.succ (.var 0)) (.var 0) := rfl

example : inst (inst sDemo rDemo) kDemo =
    .pair (.succ (.var 0)) (.succ (.var 0)) := rfl

example : inst2 sDemo kDemo rDemo ≠
    inst (inst sDemo rDemo) kDemo := by decide

end NatrecInstPitfall
```

보통의 값 재귀가 어떻게 작동하는지 보려고 상수 모티브 $`P = \mathsf{Nat}`, 기저 $`0`, 단계 $`S(S r)`(앞수 `#1`을 쓰지 않는 `dstep = .succ (.succ (.var 0))`)로 `double`을 정의하자. 이 제거자를 $`t`에 적용한 식을 $`D(t)`라 쓴다. 먼저 β로 $`D(2)`를 얻은 뒤, 후속자 등식을 뿌리에 한 번, 바깥 후속자 두 개 안쪽에 한 번 적용하면 마지막에 영 등식이 $`D(0)`을 $`0`으로 바꾼다.

$$`\mathsf{double}\ 2\equiv D(2)\equiv S(S(D(1)))\equiv S(S(S(S(D(0)))))\equiv 4`

아래 첫 증명은 `Conv` 유도를 구성한다. 둘째 증명은 값 호출 실행 `Steps`에서 같은 네 걸음을 따른다. 각 `Step.natrecSucc` 시점에 앞수는 이미 수사 값이고, `Step.succArg`가 바깥 `S` 생성자 아래를 계산한다.

```lean
example : Conv (.app double (num 2)) (num 4) := double_two

example : Steps (.app double (num 2)) (num 4) := double_two_runs
```

# 10.4 길이 색인 타입의 계산
%%%
tag := "ch10-v2-s4"
number := false
%%%

이제 모티브만 바꾸어 상수 우주 $`P = \mathsf{U}_0`, 기저 $`\mathsf{Unit}`, 단계 $`\mathsf{Bool} \times r`(`.sigma .bool (.var 1)`)을 고르자. `Has.univ`로 $`\mathsf{U}_0 : \mathsf{U}_1`이므로 `Has.natrec`은 우주 층 $`i = 1`에서 모티브를 형성하고, 각 결과 `Tuple n`은 타입 $`\mathsf{U}_0`를 가진다. 즉 `Tuple n` 자체가 작은 타입이다! 값으로부터 타입을 계산하기 위해 모티브가 우주인 제거자를 쓰는 기법을 *큰 제거*라 부른다.

*정리 10.1 (응답 두 개).* `Tuple (num 2)`는 $`\mathsf{Bool}\times(\mathsf{Bool}\times\mathsf{Unit})`로 변환되며, 중첩 쌍 $`\langle\mathsf{true},\langle\mathsf{false},\mathsf{tt}\rangle\rangle`는 `Tuple (num 2)`에 속한다.

*증명 전략.* `Conv.natrecSucc` 두 번(둘째는 `Conv.sigma .refl` 아래로 들어 올림)과 `Conv.natrecZero` 한 번으로 `Tuple (num 2)`를 펼친다. `Has.pair` 두 번으로 펼쳐진 Σ 타입 `tuple2`에서 중첩 쌍에 타입을 준 뒤 `Has.conv`와 `Conv.symm Tuple_two`로 `Tuple (num 2)`로 되돌린다.

단계 `tstep = .sigma .bool (.var 1)`에서는 de Bruijn 인덱스에 특히 주의해야 한다. `Σ` 생성자 바깥에서는 `#0`이 재귀 타입 $`r : \mathsf{U}_0`이고 `#1`이 앞수 $`k : \mathsf{Nat}`이다. 그런데 `E.sigma A B`가 둘째 성분 `B` 안에서 새 변수 `#0 : Bool`을 묶으므로, 비의존 곱 $`\mathsf{Bool} \times r`은 재귀 타입을 `.var 1`로 가리켜야 한다. 공역에 `.var 0`을 쓰면 둘째 성분의 타입이 $`\mathsf{U}_0`의 타입이 아니라 불 값 `#0 : Bool` 자체가 되어 버린다!

```lean
example : Conv (Tuple (num 2)) tuple2 := Tuple_two

example :
    Has [] (.pair (.lit true) (.pair (.lit false) .tt))
      (Tuple (num 2)) := tuple_value
```

# 10.5 단위 타입, 빈 타입, 명제로서의 타입
%%%
tag := "ch10-v2-s5"
number := false
%%%

*정의 10.3 (단위 타입과 빈 타입).* `Unit`과 `Empty`는 모두 $`\mathsf{U}_0`에 속한다. `Unit`은 `Tuple 0`을 끝맺었던 정준 도입 `tt : Unit` 하나를 가진다. `Empty`는 도입 규칙이 *전혀 없으며*, 제거자 `absurd A e`는 가정된 증거 `e : Empty`를 임의의 적형 목표 타입 `A`의 원소로 바꾼다.

$$`\dfrac{}{\Gamma\vdash\mathsf{Unit}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash\mathsf{tt}:\mathsf{Unit}}\quad\dfrac{}{\Gamma\vdash\mathsf{Empty}:\mathsf U_0}\quad\dfrac{\Gamma\vdash A:\mathsf U_i\quad\Gamma\vdash e:\mathsf{Empty}}{\Gamma\vdash\mathsf{absurd}\ A\ e:A}`

*명제로서의 타입* 대응(Curry–Howard) 아래에서는 명제가 곧 타입이고 증명이 곧 잘 타입된 항이다.
- 논리적 참($`\top`)은 `Unit`이며 `tt`가 자명한 증인이다.
- 논리적 거짓($`\bot`)은 `Empty`이며 폭발 원리(*ex falso quodlibet*)가 `absurd A e`이다.
- 보편 양화($`\forall x : A,\,P(x)`)는 의존 곱 $`\Pi x{:}A.\,P`이고, 부정($`\neg A`)은 함수 타입 $`A \to \mathsf{Empty}`이다.

큰 제거를 쓰면 불가능한 등식을 대상 언어 내부에서 논박할 수 있다! 7.7절에서 `Id_Bool(true, false)`는 적형 타입이지만 `refl`로 도입할 수 없음을 보았다. 이제 내부 논박 항 `noConfusion : Id_Bool(true, false) → Empty`를 직접 구성할 수 있다.

*정리 10.2 (불가능한 불 동일성에서 빈 타입으로).* 빈 문맥에서 `noConfusion`의 타입은 $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false}) \to \mathsf{Empty}`이다.

*증명 전략.* $`\mathsf{U}_0`에서 큰 제거 판별기 `IsTrue b = if b then Unit else Empty`를 정의한다. 가정 $`h : \mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})` 아래에서 `Conv.symm .iteTrue`로 `tt : Unit`에 `IsTrue true` 타입을 주고, `h`를 따라 `Has.transport`를 적용해 `IsTrue false`의 항을 얻은 뒤, `Conv.iteFalse`로 `IsTrue false`를 `Empty`로 바꾸고 `Has.lam`으로 `h`를 추상화한다.

```lean
example : Has [] noConfusion
    (arr (.id .bool (.lit true) (.lit false)) .empty) :=
  noConfusion_typed
```

# 10.6 대상 언어 안의 귀납 증명
%%%
tag := "ch10-v2-s6"
number := false
%%%

*둘째* 인자 `n`에 대한 재귀로 `plus m n = natrec[z. Nat] m (k r. S r) n`을 정의하자. 둘째 인자가 `0`이면 `n`이 열린 자유 변수일 때조차 `Conv.natrecZero`가 즉시 `plus n 0 ≡ n`으로 줄인다! 반대로 `plus 0 n`에서는 분기 대상인 둘째 인자가 열린 변수 `n`이므로 머리에서 `natrecZero`도 `natrecSucc`도 적용되지 않아 열린 식으로서 $`0 + n \not\equiv n`이다. 임의의 `n`에 대해 `0 + n`과 `n`이 같음을 보이려면 정의적 변환만으로는 부족하며, *똑같은* `natrec` 구문을 써서 $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(0 + n, n)`의 명제적 증명을 귀납으로 구성해야 한다!

*정리 10.3 (왼쪽의 영).* 닫힌 항 `zeroPlus`는 $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(0 + n, n)`에 속한다.

*증명 전략.* `λ n` 바인더 안에서 명제 모티브 $`P(z) = \mathrm{Id}_{\mathsf{Nat}}(0 + z, z) : \mathsf{U}_0`로 `Has.natrec`을 적용한다.
1. *기저 경우($`z = 0`):* `Conv.natrecZero`로 `0 + 0 ≡ 0`이 성립하므로, `Has.conv`가 `refl 0 : Id_Nat(0, 0)`을 `P(0) = Id_Nat(0 + 0, 0)`으로 바꾼다.
2. *단계 경우($`k : \mathsf{Nat},\ ih : \mathrm{Id}_{\mathsf{Nat}}(0 + k, k)`):* 모티브 $`w.\,\mathrm{Id}_{\mathsf{Nat}}(S(0 + k), S w)`로 `refl (S(0 + k))`를 `ih`를 따라 수송해 후속자 합동 `apSucc (0 + k) ih : Id_Nat(S(0 + k), S k)`를 만든다. `Conv.natrecSucc`로 `0 + S k ≡ S(0 + k)`이므로 `Has.conv`가 `Id_Nat(S(0 + k), S k)`를 요구되는 단계 목표 $`P(S k) = \mathrm{Id}_{\mathsf{Nat}}(0 + S k, S k)`로 바꾼다.

`zstep` 안에서 de Bruijn 인덱스가 어떻게 이동하는지 눈여겨보자. 2-바인더 단계 문맥에서 `#1`은 앞수 `k`이고 `#0`은 귀납가정 `ih`이다. `apSucc`가 수송 모티브 $`w.\,\mathrm{Id}_{\mathsf{Nat}}(S(0 + k), S w)`를 위해 바인더를 하나 더 열면, `ren Nat.succ`가 `0 + k`를 밀어 올려 `w`가 `#0`을 차지하는 동안 `k`는 `#2`가 된다.

```lean
example : zstep = apSucc (plus .zero (.var 1)) (.var 0) :=
  rfl

example : Has [] zeroPlus (.pi .nat motive) :=
  zeroPlus_typed
```

:::disclosure
Lean 4 형식화 · `Dep.NatExamples.zeroPlus_typed`

동반 모듈 `DTBook.Demo.Ch10`이 `double`, `Tuple`, `noConfusion`, 그리고 내부 귀납 증명 `zeroPlus_typed : Has [] zeroPlus (.pi .nat motive)`을 형식화한다. [전체 증명 보기](lean/Ch10.html#zeroPlus_typed).
:::

:::figureDiagram "ch10-natrec-motive"
하나의 제거자 `natrec[z. P]`, 세 가지 역할: 값 재귀(`P = Nat`), 큰 제거(`Tuple n`을 계산하는 `P = U₀`), 수학적 귀납(`P(z) = Id_Nat(0 + z, z)`).
:::

*표 10.1 (모티브가 결정하는 `natrec[z. P]`의 세 가지 쓰임).*

:::table +header
*
  * 역할
  * 모티브 $`z.P` 및 우주
  * 기저 `b : P[0/z]`
  * 단계 `s : P[S k/z]`
  * `Ch10`의 예
*
  * 값 재귀
  * 상수 데이터 타입 $`\mathsf{Nat} : \mathsf{U}_0`
  * 데이터 값(`0` 또는 `m`)
  * `r`에서 다음 데이터 값 계산(`S(S r)` 또는 `S r`)
  * `double`, `plus m n`
*
  * 큰 제거
  * 우주 $`\mathsf{U}_0 : \mathsf{U}_1`
  * 기저 타입(`Unit`)
  * 이전 타입 `r = #1`을 감쌈(`Bool × r`)
  * `Tuple n`
*
  * 귀납 증명
  * 색인된 동일성 $`\mathrm{Id}_{\mathsf{Nat}}(0+z, z) : \mathsf{U}_0`
  * 기저 증명(`refl 0` + `Conv`)
  * `ih = #0`을 `S` 너머로 수송(`apSucc`)
  * `zeroPlus`
:::

# 10.7 검사기에 추가된 경우
%%%
tag := "ch10-v2-s7"
number := false
%%%

8장의 양방향 검사기를 자연수, `Unit`, `Empty`로 확장해도 전체 구조는 전혀 바뀌지 않는다.
- 형성 `.nat`, `.unit`, `.empty`는 `.univ 0`을 합성하고, `.zero`와 `.tt`는 각각 `.nat`과 `.unit`을 합성하며, `.succ k`는 `k`를 `.nat`에서 검사한 뒤 `.nat`을 합성한다.
- `.natrec P b s n`에 대한 `inferCore`는 `n`을 `.nat`에서 검사하고, `.nat :: Γ`에서 모티브 `P`를 분류하며, `b`를 `inst P .zero`에서 검사하고, 2-바인더 문맥 `P :: .nat :: Γ`에서 `s`를 `stepTy P`로 검사한 뒤 `inst P n`을 돌려준다.
- `.absurd A e`에 대한 `inferCore`는 목표 타입 `A`를 분류하고 `e`를 `.empty`에서 검사한 뒤 `A`를 돌려준다.
- 축약 `next`는 `.natrec P b s .zero`를 `b`로(`Conv.natrecZero`), `.natrec P b s (.succ k)`를 `inst2 s k (.natrec P b s k)`로(`Conv.natrecSucc`) 줄여 `whnf`와 `compare`가 타입 안에서도 `Tuple (num 2)`와 `plus`를 자동으로 펼치게 한다!

*정리 10.4 (확장한 검사기의 건전성).* 정리 9.1과 9.2([9장](chapter-09/index.html#ch09-v2-s2))는 확장된 언어와 검사기에서도 그대로 성립한다.

*증명 전략.* 연료 귀납 `core_sound`에 새 생성자마다 가지를 하나씩 추가한다. 각 재귀 하위 검사는 앞수 예산 `n`에서 실행되므로 귀납가정이 `Has.nat`, `Has.zero`, `Has.succ`, `Has.natrec`(`s`를 검사할 때 `Has.stepTy_typed`로 `stepTy P` 분류), `Has.unit`, `Has.tt`, `Has.empty`, `Has.absurd`의 전제를 정확히 공급한다.

`Π n:Nat. Id_Nat(0 + n, n)`에 대해 `zeroPlus`에 `Dep.Check.check`를 실행하면 성공하며 `check_sound`를 통해 전체 선언적 `Has` 증명을 자동으로 복원한다.

```lean
example :
    WF [] ∧ (∃ i, Has [] (.pi .nat motive) (.univ i)) ∧
      Has [] zeroPlus (.pi .nat motive) :=
  Dep.Check.check_sound zeroPlus_checked
```

# 10.8 Lean의 재귀와 귀납
%%%
tag := "ch10-v2-s8"
number := false
%%%

Lean 자신의 기초도 똑같은 원리를 쓴다. `Nat.rec`은 모티브 `Nat → Sort u`(정리를 위한 `Prop`과 큰 제거를 위한 `Type`을 모두 허용), 영의 경우, 그리고 앞수 `k`를 먼저 받고 재귀 결과 `ih`를 둘째로 받는 단계 함수 `fun k ih => …`를 인자로 받는다. 이름 붙인 매개변수와 de Bruijn 인덱스를 비교할 때의 시각적 순서 역전에 주목하자. `fun k ih => …`에서는 `ih`가 *가장 안쪽에서* 묶이므로, 대상 언어 트리에서는 `ih`가 `#0`이고 `k`가 `#1`이 된다! Lean의 `induction n with` 전술은 `Nat.rec`으로 컴파일되며, Lean의 `Nat.add` 역시 둘째 인자에 대해 재귀하므로 `n + 0 = n`은 `rfl`로 성립하는 반면 `0 + n = n`은 귀납과 `congrArg Nat.succ`를 쓴다.

```lean
example :
    @Nat.rec (fun _ => Nat) 0 (fun _ ih => ih + 2) 2 = 4 :=
  rfl

example (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
```

*흔한 함정: 색인 귀납 가족에서 색인이 구체적인 생성자일 때 순진한 귀납이 막히는 이유.* Lean 4에서 `Even : Nat → Prop`(생성자 `zero : Even 0`과 `addTwo : Even n → Even (n + 2)`) 같은 *색인 귀납 가족(indexed inductive family)* 의 커널 제거자 `Even.rec`은 `.zero` 가지가 `m := 0`을, `.addTwo` 가지가 `m := k + 2`를 대입할 수 있도록 모티브 `(m : Nat) → Even m → Prop`가 *모든* 색인 `m`을 받아들이기를 요구한다. 색인 `1`(`Nat.succ 0`)이 자유 변수가 아니라 구체적인 생성자 적용인 가정 `h : Even 1`로부터 `False`를 증명하려 한다고 하자. `Even.rec`에 순진한 상수 모티브 `fun _ _ => False`를 넘기면 *변하는 색인 `m`과 `1` 사이의 연결이 끊어진다*. `.zero` 가지가 곧바로 `motive 0 .zero = False`, 즉 `0`이 짝수가 아니라는 증명을 요구하는데 `Even.zero : Even 0`이 존재하므로 이는 거짓이며 증명할 수 없다! 바로 이 이유 때문에 Lean의 `induction h` 전술은 색인이 변수가 아닌 `h : Even 1`을 직접 제거하는 일을 거부한다.

커널 수준 해법은 *색인 일반화*와 *등식을 품은 모티브 설계*를 결합하는 것이다. 명제적 등식 `m = 1`로 연결된 새 변수 `m : Nat`을 도입하고(`generalize hm : (1 : Nat) = m at h`), 모티브를 `fun m _ => m = 1 → False`로 잡는다! 그러면 `.zero` 가지는 `0 = 1 → False`를, `.addTwo` 가지는 `k + 2 = 1 → False`를 요구하며, 두 가지 모두 생성자 판별(정리 10.2의 큰 제거 `noConfusion`과 같은 원리로 작동하는 Lean의 `nomatch`)로 즉시 논박되고, 그렇게 얻은 `1 = 1 → False`에 `rfl`을 적용하면 `False`가 나온다.

```lean -keep
namespace LeanIndexedMotiveDemo

inductive Even : Nat → Prop where
  | zero : Even 0
  | addTwo : Even n → Even (n + 2)

theorem even_one_false_kernel (h : Even 1) : False :=
  let motive : (m : Nat) → Even m → Prop :=
    fun m _ => m = 1 → False
  let onZero : motive 0 .zero := fun h0 => nomatch h0
  let onStep : {k : Nat} → (hk : Even k) →
      motive k hk → motive (k + 2) (.addTwo hk) :=
    fun _ _ hk2 => nomatch hk2
  Even.rec (motive := motive) onZero onStep h rfl

theorem even_one_false_tactic (h : Even 1) : False := by
  generalize hm : (1 : Nat) = m at h
  induction h with
  | zero => nomatch hm
  | addTwo _ _ => nomatch hm

end LeanIndexedMotiveDemo
```

# 10.9 지표와 한도를 확인하기
%%%
tag := "ch10-v2-s9"
number := false
%%%

두 가지 경계 실험은 열린 항과 빠듯한 연료 예산에서 검사기가 무엇을 잡아내는지 선명히 보여 준다. 첫째, 자연수와 함께 동일성 가족 `P`의 끝점을 고르는 바깥 불 변수가 들어 있는 열린 문맥을 보자. `stepTy P`가 두 단계 바인더(`k`와 `ih`) 아래로 `P`를 밀어 올릴 때, `P`에서 `#2`이던 바깥 불 변수는 단계에서 `#3`으로 이동하고 가족 지표는 `.succ (.var 1)`(`S k`)이 된다. 실수로 `.var 1`(`k`) 자리에 `.var 0`(`Nat`이 아니라 동일성 증명인 `ih`)을 적으면 즉시 `.mismatch`로 걸러진다.

```lean
open Dep.OpenNatExample in
example : stepTy P = I (.var 3) (.succ (.var 1)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 1) =
    .ok (I (.var 1) (.var 0)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 0) = .mismatch := rfl
```

둘째, `zeroPlus`에서 연료 소진과 진짜 타입 오류를 비교해 보자. `Π n:Nat. Id_Nat(0 + n, n)`에 대해 `zeroPlus`를 검사하려면 곱을 분류하고 `natrec`으로 들어가 `0 + S k`와 `S(0 + k)` 동일성 끝점을 비교하는 데 연료 17단위가 필요하다. 예산 `16`은 `.exhausted`를 돌려주어 적법성을 미결로 남기고, 예산 `17`은 `.ok ()`를 돌려주며, 단계에서 `#1`과 `#0`을 뒤바꾼 항은 예산 `17`에서 `.mismatch`를 돌려준다.

```lean
example : Dep.Check.check 16 [] zeroPlus (.pi .nat motive) =
    .exhausted := zeroPlus_exhausted

example : Dep.Check.check 17 [] zeroPlus (.pi .nat motive) =
    .ok () := zeroPlus_checked

#check swappedStep_rejected
```

[11장](chapter-11/index.html#ch11-v2-s5)은 합류성을 증명해 `Nat`, `Unit`, `Empty`를 포함한 의존 언어 전체의 진행과 보존을 확립한다.

::::proofExercise
*칠판 연습 10.1 (큰 제거로 Peano 넷째 공리 `S n ≠ 0` 증명하기).* 정리 10.2의 패턴을 따라 우주 `U₀`에서의 `natrec`(큰 제거)과 `transport`를 조합하여 타입이 $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(S n, 0) \to \mathsf{Empty}`인 대상 언어 항을 구성하라.

:::disclosure
증명 개요

1. 큰 제거로 판별 가족 `IsZero : Nat → U₀`를 `IsZero z = natrec[w. U₀] Unit (k r. Empty) z`로 정의할 수 있다(`Conv.natrecZero`로 `IsZero 0 ≡ Unit`, `Conv.natrecSucc`로 `IsZero (S n) ≡ Empty`).
2. 문맥 $`n{:}\mathsf{Nat},\ h{:}\mathrm{Id}_{\mathsf{Nat}}(S n, 0)`에서는 `Id-Symm`(칠판 연습 7.1)이나 수송 모티브 $`z.\,\mathsf{IsZero}\ z \to \mathsf{Empty}`를 쓸 수도 있고, 더 간단하게는 `IsSucc z = natrec[w. U₀] Empty (k r. Unit) z`로 정의해 `IsSucc (S n) ≡ Unit`과 `IsSucc 0 ≡ Empty`를 바로 얻는다!
3. `Conv.symm .natrecSucc`로 `tt : Unit`을 `IsSucc (S n)`으로 강제 변환하고, 모티브 `z. IsSucc z`와 `h : Id_Nat(S n, 0)`로 수송해 `IsSucc 0`의 항을 얻은 뒤, `Conv.natrecZero`로 `IsSucc 0`을 `Empty`로 바꾸고 `Π-Intro` 두 번으로 `h`와 `n`을 추상화한다.
:::
::::

# 10.10 정의와 정리, 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch10-v2-s10"
number := false
%%%

정의 10.1–10.3은 `Nat`, `natrec`, `Unit`, `Empty`의 타이핑 규칙과 계산 규칙을 제시한다. 정리 10.1–10.3은 길이 색인 2-응답 튜플, `true = false`의 논박, `0 + n = n`의 내부 귀납 증명을 구성하며, 정리 10.4는 검사기 건전성을 확장한다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `E.natrec P b s n`
  * 1-바인더 모티브 `P`와 2-바인더 단계 `s`(`#1` 앞수, `#0` 재귀 결과)를 지닌 대상 언어 자연수 제거자다.
  * 10.3
*
  * `stepTy P`와 `inst2 s k r`
  * 두 바인더 아래에서 단계의 목표 타입 $`P[S(\#1)/z]`를 계산하고 단계의 두 바인더를 동시에 해소한다.
  * 10.3, 10.9
*
  * `E.unit`, `E.tt`, `E.empty`, `E.absurd A e`
  * 대상 언어의 단일 원소 타입과 빈 타입으로, 튜플을 끝맺고 불가능한 가지를 `A`로 제거한다.
  * 10.5
*
  * `@Nat.rec motive base step n`
  * `Nat` 위의 Lean 원시 재귀자·귀납자로, `step : (k : Nat) → motive k → motive (k + 1)`을 받는다.
  * 10.8
*
  * `congrArg f h`
  * 등식 `h : a = b`의 양변에 Lean 함수 `f`를 적용해 `f a = f b`를 만든다.
  * 10.8
:::

아래 연습·과제·해답 시트는 이 장과 동일한 대상 언어 구문과 확장된 검사기를 쓴다. 자연수, 큰 제거, 명제로서의 타입 규칙은 Samuel Mimram의 _Program = Proof_ [§§8.3.1–8.3.3 및 §8.3.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=392)을 참고했다.
