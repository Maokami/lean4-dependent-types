-- English SHA-256: e86afc1b190cede91093d672e3defe0ad3cf4e2062c6bfad3d5659c61e752818
-- Terminology SHA-256: dd9ed0a82f7576286b891b2fe3a4ba2e2310f71f3c04a690a914b65b7f0df576
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "불 조건식의 한 걸음 축약" =>
%%%
tag := "ch07"
file := "chapter-07"
%%%

6장에서 외부에서 받은 위치를 검사하는 검사기는 `Nat → Option (Fin n)` 타입의 Lean 함수였다. 우리는 Lean에게 계산을 맡겨 그 함수를 실행했고, 돌려받은 값에 대한 사실을 증명했다. 연구 대상인 언어와 그 대상을 연구하는 언어가 모두 Lean이었다. 지금까지의 프로그램은 모두 Lean 함수였고, 호출을 어떻게 계산할지도 Lean이 정했다.

이 장부터는 Lean이 아닌 프로그래밍 언어를 연구한다. 그 언어의 프로그램은 트리이고, Lean은 그 트리를 저장하고 들여다볼 뿐이다. 이런 언어 가운데 의미 있는 가장 작은 언어에는 두 불 리터럴 $`\mathsf{true}`, $`\mathsf{false}`와 조건식 $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`만 있다. 이 언어의 프로그램이 어떻게 실행되는지 말하려면 그 프로그램을 그대로 호출할 수는 없다. 한 걸음 계산한 뒤 어떤 항이 어떤 항이 되는지를 규칙으로 정해야 한다. 규칙은 귀납적 관계로 주어지므로, "이 항은 저 항으로 한 걸음 간다" 같은 사실에는 규칙을 쌓아 만든 증명이 있다. 이 증명을 유도라고 부른다.

Lean 함수는 입력마다 결과를 정확히 하나 돌려주며, 이 사실은 따로 증명할 필요가 없다. 규칙으로 정한 관계는 그런 약속을 하지 않는다. 조건 자리에 다시 조건식이 있는 조건식은 정의만 보면 다음 항을 둘 가질 수도 있다. 하나는 조건을 계산해서 얻고, 다른 하나는 가지를 골라서 얻는 식이다. 실제로 그런 일이 일어나는지는 규칙에 달려 있고, 모든 유도에 대한 증명만이 답을 줄 수 있다. 이런 증명은 4장처럼 목록이나 수가 아니라 유도에 대한 귀납법으로 진행한다.

이 장을 마치면 불 조건식의 항과 한 걸음 축약 관계를 Lean으로 정의하고, 한 항을 두 걸음 따라가며, 모든 유도에 대한 두 사실을 증명하게 된다. 리터럴은 한 걸음도 가지 않고, 같은 항에서 출발한 두 걸음은 같은 항에 도착한다. 둘째 사실인 한 걸음 축약의 결정성은 두 걸음 가운데 하나의 유도에 대한 귀납법으로 증명한다.

# 항과 한 걸음 축약
%%%
tag := "ch07-s1"
%%%

두 언어를 구별해 두자. *대상 언어*(object language)는 우리가 연구하는 언어로, 여기서는 불 조건식이다. *메타언어*(metalanguage)는 대상 언어를 정의하고 그에 대해 추론하는 언어로, 종이 위의 수학과 코드 블록의 Lean이 여기에 해당한다. 대상 언어의 항은 Lean 귀납 타입의 값이고, 항에 대한 진술은 Lean 명제다.

*정의 7.1 (항).* 대상 언어의 항은 다음 문법으로 주어진다.

$$`t ::= \mathsf{true} \mid \mathsf{false} \mid \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3.`

항 $`t_1`을 *조건*, $`t_2`를 *then 가지*, $`t_3`를 *else 가지*라고 한다. Lean에서는 두 리터럴이 Lean 불 값을 저장하는 생성자 `Term.lit` 하나를 함께 쓰고, 조건식은 부분 항 셋을 저장하는 `Term.ite`이다.

Lean의 불 값 `false : Bool`은 메타언어에 속한다. 트리 `Term.lit false`는 그 불 값을 자료로 담은 대상 언어의 항이다. `Term.ite c t e`를 만들면 자식이 셋인 트리가 생길 뿐이다. 아무것도 계산되지 않으며, 어느 가지를 택할지는 Lean이 아니라 아래 규칙이 정한다.

```lean
namespace Booleans

inductive Term where
  | lit (b : Bool)
  | ite (c t e : Term)
  deriving DecidableEq, Repr
```

*정의 7.2 (한 걸음 축약).* 관계 $`t\longrightarrow t'`는 "$`t`가 한 걸음에 $`t'`로 축약된다"고 읽으며, 다음 세 규칙에 대해 닫힌 가장 작은 관계다.

$$`\frac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\longrightarrow t_2}\ \textsf{E-IfTrue}\qquad\frac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\longrightarrow t_3}\ \textsf{E-IfFalse}`

$$`\frac{t_1\longrightarrow t_1'}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\longrightarrow\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3}\ \textsf{E-If}`

앞의 두 규칙에는 전제가 없다. 이들은 조건이 리터럴이 되면 가지를 고르는 *계산 규칙*이다. 셋째 규칙에는 조건의 한 걸음이라는 전제가 하나 있다. 이 규칙은 조건 자리 안에서 한 걸음을 허용하고 두 가지는 그대로 두는 *합동 규칙*이다. 가지 안에서 축약하는 규칙은 없고, 리터럴에 적용되는 규칙도 없다.

Lean에서 이 관계는 규칙마다 생성자 하나를 둔 귀납족 `Step : Term → Term → Prop`이다. `Step t u`의 증명은 *유도*, 즉 판단 $`t\longrightarrow u`를 뿌리로 하는 규칙 적용의 유한 트리다. 생성자 이름은 규칙 이름을 따라 `ifTrue`, `ifFalse`, `ifCond`로 정했다.

```lean
inductive Step : Term → Term → Prop where
  | ifTrue : Step (.ite (.lit true) t e) t
  | ifFalse : Step (.ite (.lit false) t e) e
  | ifCond : Step c c' → Step (.ite c t e) (.ite c' t e)
```

`Step`은 규칙에 대해 닫힌 가장 작은 관계이므로, 모든 유도는 세 생성자 가운데 하나로 끝나고, 유도에서 그 마지막 규칙으로 거슬러 올라가며 추론할 수 있다. 이것이 *역전*(inversion)이다. Lean에서 `h : Step t u`에 `cases h`를 쓰면 결론이 $`t`와 $`u`에 맞을 수 있는 규칙마다 목표가 하나씩 생기고, 결론의 모양이 맞지 않는 규칙은 사라진다.

# 두 걸음 경로
%%%
tag := "ch07-s2"
%%%

$`\mathsf{true}`를 $`\mathsf{T}`로, $`\mathsf{false}`를 $`\mathsf{F}`로 줄여 쓰자. 조건 자리에 다시 조건식이 있는 중첩 조건식을 보자.

$$`t_0=\mathsf{if}\ (\mathsf{if}\ \mathsf{F}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T})\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T},\qquad t_1=\mathsf{if}\ \mathsf{T}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T}.`

Lean에서는 이 두 항을 `nestedIf`와 `reducedIf`라고 부른다.

```lean
def nestedIf :=
  Term.ite (.ite (.lit false) (.lit false) (.lit true))
    (.lit false) (.lit true)

def reducedIf :=
  Term.ite (.lit true) (.lit false) (.lit true)
```

*예 7.1.* 항 $`t_0`는 $`t_1`로, $`t_1`은 $`\mathsf{F}`로 축약된다. 첫 걸음에서는 안쪽 조건식이 E-IfFalse에 의해 else 가지 $`\mathsf{T}`로 축약된다. 규칙 E-If는 이 걸음을 전제로 받아 그 결과를 바깥 조건식의 조건 자리에 되돌려 놓는다.

$$`\frac{\dfrac{}{\mathsf{if}\ \mathsf{F}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T}\longrightarrow\mathsf{T}}\ \textsf{E-IfFalse}}{t_0\longrightarrow t_1}\ \textsf{E-If}`

둘째 걸음에서는 $`t_1`의 조건이 리터럴 $`\mathsf{T}`이므로 E-IfTrue가 then 가지 $`\mathsf{F}`를 고른다. $`\mathsf{F}`에서는 적용할 규칙이 없으므로 경로는 거기서 끝난다. 이런 $`t_0\longrightarrow t_1\longrightarrow\mathsf{F}`를 길이 2인 *축약 경로*라고 한다.

두 항 각각에서 유도를 끝낼 수 있는 규칙은 하나뿐이다. $`t_0`에서는 조건이 리터럴이 아니라 조건식이므로 E-IfTrue와 E-IfFalse의 모양이 맞지 않고 E-If만 남는다. $`t_1`에서는 조건이 리터럴인데, E-If를 쓰려면 그 리터럴에서 출발하는 한 걸음이 필요하다. 다음 두 진술이 이 관찰을 정확히 표현한다.

*보조정리 7.1 (리터럴은 축약되지 않는다).* 모든 불 값 $`b`와 모든 항 $`u`에 대해 $`b\longrightarrow u`의 유도는 없다.

*증명.* 모든 규칙의 결론은 조건식이다. 리터럴은 조건식이 아니므로 $`b\longrightarrow u`의 유도를 끝낼 수 있는 규칙이 없다. $`\square`

적용할 규칙이 하나도 없는 항을 *정규형*이라고 한다. 보조정리 7.1은 리터럴이 정규형이라는 뜻이다.

*보조정리 7.2 (지름길 없음).* $`t_0\longrightarrow\mathsf{F}`의 유도는 없다.

*증명.* 그런 유도가 있다고 하고 마지막 규칙을 역전하자. E-IfTrue와 E-IfFalse는 조건 자리에 리터럴이 있어야 하는데 $`t_0`의 조건은 조건식이다. E-If의 결론은 $`\mathsf{if}\ t_1'\ \mathsf{then}\ \dots` 꼴이므로 조건식이고, 따라서 $`\mathsf{F}`가 아니다. 남는 경우가 없다. $`\square`

따라서 예 7.1의 두 걸음은 한 걸음으로 합칠 수 없다. $`t_0`에서 $`\mathsf{F}`에 이르려면 두 걸음 경로가 필요하다.

# 결정성
%%%
tag := "ch07-s3"
%%%

보조정리 7.2는 특정한 둘째 결과 하나를 배제한다. 일반적인 진술은 한 항의 다음 항이 많아야 하나라는 것이다.

*정리 7.3 (한 걸음 축약의 결정성).* 모든 항 $`t,u,v`에 대해 $`t\longrightarrow u`이고 $`t\longrightarrow v`이면 $`u=v`이다.

이 정리의 가정은 두 유도이고, 한 걸음이 존재한다는 가정은 없다. 정리는 다음 항이 있다면 하나뿐이라고 말할 뿐, 리터럴이 아닌 모든 항이 한 걸음 갈 수 있다고 말하지 않는다. 이 언어에서는 그것도 성립하지만 다른 진술이다.

*증명.* $`t\longrightarrow u`의 유도 $`\mathcal D`에 대한 귀납법으로 "모든 $`v`에 대해 $`t\longrightarrow v`이면 $`u=v`"를 증명한다. $`v`에 대한 한정사는 귀납 성질 안에 있다. E-If의 전제에 대한 귀납가정은 원래 진술의 $`v`가 아닌 도착점을 가진 둘째 걸음에 적용되어야 하므로, 귀납 전에 $`v`를 고정하면 안 된다. 각 경우에서 $`t\longrightarrow v`의 둘째 유도 $`\mathcal E`를 역전한다.

*E-IfTrue 경우.* 이때 $`t=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`이고 $`u=t_2`이다. $`\mathcal E`의 마지막 규칙은 조건이 $`\mathsf{false}`인 E-IfFalse일 수 없다. E-IfTrue이면 $`v=t_2=u`이다. E-If이면 그 전제는 $`\mathsf{true}\longrightarrow t_1'`라는 걸음인데, 보조정리 7.1이 이를 배제한다.

*E-IfFalse 경우.* $`\mathsf{false}`와 $`t_3`로 바꾸면 앞 경우와 같다.

*E-If 경우.* 이때 $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, $`u=\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`이고, $`\mathcal D`에는 $`t_1\longrightarrow t_1'`의 부분 유도가 있다. 이 부분 유도에 대한 귀납가정은 $`t_1`에서 출발한 모든 걸음이 $`t_1'`에 도착한다는 것이다. $`\mathcal E`가 E-IfTrue나 E-IfFalse로 끝나면 $`t_1`은 리터럴이고, $`\mathcal D`의 부분 유도는 리터럴에서 출발한 걸음이 되어 보조정리 7.1에 모순이다. $`\mathcal E`가 E-If로 끝나면 $`t_1\longrightarrow t_1''`의 부분 유도가 있고 $`v=\mathsf{if}\ t_1''\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`이다. 귀납가정에서 $`t_1''=t_1'`를 얻는다. 두 규칙 모두 같은 가지 $`t_2`와 $`t_3`를 유지하므로 $`v=u`이다. $`\square`

§7.2의 두 보조정리와 이 정리는 아래 연습문제이며, Lean 증명은 종이 증명을 경우별로 그대로 따른다. 정리 7.3의 증명에서 두 유도가 서로 다른 규칙으로 끝나는 경우는 계산 규칙과 합동 규칙이 겹치는 경우이고, 모두 보조정리 7.1 때문에 불가능하다. 그러므로 결정성은 규칙의 설계에 달려 있다. 합동 규칙 E-If는 조건 자리 하나만 열어 두고, 리터럴이 아닌 조건만 한 걸음 갈 수 있다. Mimram §3.2.4의 순수 람다 계산에서는 한 항에 레덱스가 여럿 있을 수 있어 β 축약이 결정적이지 않다.

# 연습문제
%%%
tag := "ch07-s4"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 증명으로 바꾸고 선언 머리는 그대로 둔다.

*7.1.* 예 7.1의 첫 걸음 $`t_0\longrightarrow t_1`의 유도를 제시하라.

```lean -keep
theorem stepNested : Step nestedIf reducedIf := by
  sorry
```

:::disclosure
힌트

`nestedIf`의 바깥 조건은 조건식이다. `apply Step.ifCond`로 시작해 남는 목표를 읽어 보자.
:::

*7.2.* 예 7.1의 둘째 걸음 $`t_1\longrightarrow\mathsf{F}`의 유도를 제시하라.

```lean -keep
theorem stepReduced : Step reducedIf (.lit false) := by
  sorry
```

:::disclosure
힌트

`stepReduced`에서는 조건이 이미 리터럴이므로 계산 규칙 `Step.ifTrue`와 `Step.ifFalse` 가운데 하나를 바로 적용할 수 있다.
:::

*7.3.* 보조정리 7.1을 Lean으로 증명하라.

```lean -keep
theorem lit_no_step {b u} : ¬ Step (.lit b) u := by
  sorry
```

:::disclosure
힌트

부정을 증명하려면 `intro h`로 유도 하나를 가정한다. 그다음 `cases h`가 출발·도착 인덱스가 목표와 맞지 않는 규칙을 모두 지운다.
:::

*7.4.* 보조정리 7.2를 Lean으로 증명하라. 출발점뿐 아니라 도착점의 모양도 대조하자.

```lean -keep
theorem noDirectStep : ¬ Step nestedIf (.lit false) := by
  sorry
```

*7.5.* 정리 7.3을 Lean으로 증명하라. 두 유도가 모두 E-If로 끝날 때 필요한 등식은 무엇인가? 둘째 도착점을 귀납 전에 고정하면 안쪽 유도에 귀납가정을 적용할 수 있는가?

```lean -keep
theorem deterministic {t u v}
    (left : Step t u) (right : Step t v) : u = v := by
  sorry
```

:::disclosure
힌트

`induction left generalizing v`로 시작하고 각 경우에서 `cases`로 `right`를 분해한다. 리터럴에서 출발한 걸음이 가정으로 남으면 `lit_no_step`을 쓴다.
:::

*7.6.* $`t_0\longrightarrow u`인 임의의 항 $`u`를 생각하자. $`u`는 $`t_1`과 어떤 관계인가? 답을 증명하라.

```lean -keep
theorem onlyStep (h : Step nestedIf u) : u = reducedIf := by
  sorry
```

*7.7.* $`t_1`의 두 가지를 맞바꾸어 $`\mathsf{if}\ \mathsf{T}\ \mathsf{then}\ \mathsf{T}\ \mathsf{else}\ \mathsf{F}`를 만들자. 이 항의 다음 항은 무엇이고, 유도는 어느 규칙으로 끝나는가?

# 해답과 더 읽을거리
%%%
tag := "ch07-s5"
number := false
%%%

*7.1.* 유도는 E-IfFalse에 E-If를 적용한 것이다. 생성자 `Step.ifCond`가 바깥 조건식을 유지하고, `Step.ifFalse`가 안쪽 조건식을 else 가지로 축약한다.

```lean
theorem stepNested : Step nestedIf reducedIf := by
  exact .ifCond .ifFalse
```

*7.2.* 조건이 리터럴 $`\mathsf{T}`이므로 E-IfTrue가 then 가지 $`\mathsf{F}`를 고른다.

```lean
theorem stepReduced : Step reducedIf (.lit false) := by
  exact .ifTrue
```

*7.3.* 역전해 보면 결론이 리터럴로 시작하는 규칙이 없으므로 `cases`가 목표를 닫는다.

```lean
theorem lit_no_step {b u} : ¬ Step (.lit b) u := by
  intro h
  cases h
```

*7.4.* $`t_0`에서 $`\mathsf{F}`로 곧장 가려면 E-IfTrue나 E-IfFalse가 필요한데 $`t_0`의 조건은 조건식이다. E-If는 바깥 조건식을 보존하므로 그 도착점은 리터럴 $`\mathsf{F}`가 아니다. 역전하면 남는 경우가 없다.

```lean
theorem noDirectStep : ¬ Step nestedIf (.lit false) := by
  intro h
  cases h
```

*7.5.* 증명은 두 유도의 마지막 규칙을 맞대 본다. E-IfTrue와 E-If가 겹치려면 조건 $`\mathsf{true}`가 한 걸음 가야 하므로 `lit_no_step`에 모순이다. E-IfFalse와 $`\mathsf{false}`에도 같은 논리를 쓴다. 두 유도가 모두 E-If로 끝나면 귀납가정에 따라 조건의 두 도착점이 같다. 두 유도는 같은 then 가지와 같은 else 가지를 유지하므로 조건식 전체의 도착점도 같다.

```lean
theorem deterministic {t u v}
    (left : Step t u) (right : Step t v) : u = v := by
  induction left generalizing v with
  | ifTrue =>
    cases right with
    | ifTrue => rfl
    | ifCond h => exact (lit_no_step h).elim
  | ifFalse =>
    cases right with
    | ifFalse => rfl
    | ifCond h => exact (lit_no_step h).elim
  | ifCond h ih =>
    cases right with
    | ifTrue => exact (lit_no_step h).elim
    | ifFalse => exact (lit_no_step h).elim
    | ifCond k => rw [ih k]
```

*7.6.* 그런 $`u`는 모두 $`t_1`과 같다. 두 유도가 같은 항 $`t_0`에서 출발하므로 `h`와 연습문제 7.1의 유도에 결정성을 적용할 수 있다. 연습문제 7.2의 유도는 $`t_1`에서 출발하므로 이 자리에 쓸 수 없다.

```lean
theorem onlyStep (h : Step nestedIf u) : u = reducedIf :=
  deterministic h stepNested
```

목표에 `deterministic h`를 적용하고 남은 목표를 연습문제 7.1로 닫아도 같은 진술을 얻는다.

```lean
example (h : Step nestedIf u) : u = reducedIf := by
  apply deterministic h; exact stepNested
```

*7.7.* 다음 항은 $`\mathsf{T}`이고 유도는 E-IfTrue 하나로 이루어진다. 조건이 여전히 리터럴 $`\mathsf{T}`이므로 규칙은 then 가지를 고르는데, 그 가지가 이제 $`\mathsf{T}`이다.

```lean
example :
    Step (.ite (.lit true) (.lit true) (.lit false))
      (.lit true) :=
  .ifTrue

end Booleans
```

*더 읽을거리 · 축약 전략.* Mimram §1.4.3의 작은 언어에는 조건식 말고도 정수, 덧셈, 비교가 있다. 그 합동 규칙은 덧셈의 어느 피연산자에서도 한 걸음을 허용하므로 그 관계는 결정적이지 않다. $`(3+2)+(5+4)`는 $`5+(5+4)`로도, $`(3+2)+9`로도 축약된다. 이를 구현한 OCaml 함수는 가능한 걸음 가운데 하나를 고르며, Mimram은 이런 선택을 축약 전략이라고 부른다. 이 장의 규칙은 선택의 여지를 남기지 않으므로 관계 자체가 이미 하나의 전략이다. 11장은 함수와 적용을 더하면서 값 우선 순서로 이 성질을 유지한다. 함수 자리가 먼저 한 걸음 가고, 그다음 인자가 가며, β 축약은 인자가 값일 때만 적용된다.

*더 읽을거리 · 경로.* Mimram §3.2.5는 축약 경로를 각 항이 다음 항으로 한 걸음 축약되는 항의 유한열로, 그 길이를 걸음 수로 정의한다. 예 7.1은 길이 2인 경로이고, 보조정리 7.2는 $`t_0`에서 $`\mathsf{F}`로 가는 길이 1인 경로가 없음을 보인다. 11장에서는 경로를 한 걸음 축약의 반사적·추이적 닫힘으로 Lean에서 정의한다.

# 출처와 형식화
%%%
tag := "ch07-s6"
number := false
%%%

항과 규칙은 Mimram, *Program = Proof*(2026-12-03 편집본) §1.4.3 그림 1.1과 Pierce, *Types and Programming Languages*(TAPL) §3.5에서 불 값 부분을 가져온 것이다. TAPL은 규칙을 E-IfTrue, E-IfFalse, E-If라고 부른다. [Mimram, 그림 1.1, 35쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=35) · [Mimram, §3.2.5, 123쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=123) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 7.1과 7.2.* Mimram §1.4.3을 불 값과 조건식으로 제한한 것, TAPL §3.5. Lean으로 검사됨.
* *예 7.1.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 7.1과 7.2).
* *보조정리 7.1.* TAPL §3.5는 값이 정규형임을 언급한다. Lean으로 검사됨(연습문제 7.3).
* *보조정리 7.2.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 7.4).
* *정리 7.3.* TAPL §3.5, 한 걸음 평가의 결정성. Lean으로 검사됨(연습문제 7.5와 7.6).
* *더 읽을거리.* 비결정성과 축약 전략은 Mimram §1.4.3, 36쪽, 결정적이지 않은 β 축약은 Mimram §3.2.4, 122쪽. [Mimram, §3.2.4, 122쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=122)
