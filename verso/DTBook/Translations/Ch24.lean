-- English SHA-256: 68c2fbe3e0d6b227c9f9b791336e9d073ea603ccf8103ca2c2b3b3109744f848
-- Terminology SHA-256: 489d24494ff2494de9ea949144db4e1cd148af0cd735f0a6e9ffaef9965dbfc2
import VersoManual
import DTBook.Lang.SimpleMeta
import DTBook.Demo.Ch24
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "타입 안전성" =>
%%%
tag := "ch24"
file := "chapter-24"
number := false
%%%

1장과 2장은 작은 언어의 실행기를 만들었다. 실행기는 항이 한 걸음 가는 방법을 규칙으로 정하고, 2장은 여기에 타입 판단 $`\Gamma\vdash t:A`를 더했다. 두 판단은 지금까지 나란히 놓여 있었을 뿐, 한쪽이 다른 쪽에 대해 무엇을 보장하는지는 아직 말한 적이 없다. 1–2장의 규칙이 이상화된 실행기라면, 이 장의 정리는 그 실행기가 타입 있는 프로그램에서 멈추지 않는다는 보증서다. 타입 검사기가 받아 준 프로그램에서 실행기가 길을 잃지 않는다는 보증이다. 이 보증을 진행과 보존이라는 두 정리로 진술하고, 각각을 유도의 경우별로 증명한 다음 둘을 합쳐 타입 안전성을 얻는다. 증명은 Benjamin Pierce의 _Types and Programming Languages_(TAPL)를 따른다. [§8.3 “Safety = Progress + Preservation”](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)(95쪽)이 이 방법에 이름을 붙였고, §9.3 “Properties of Typing”(104쪽)이 이를 값 호출 아래의 단순 타입 λ 계산으로 옮겼다. 3.8절은 TAPL 12장(149쪽)을 따른다. 3.6절에서는 증명에 필요한 Lean을 가르친다. _The Hitchhiker's Guide to Logical Verification_도 같은 내용을 6.7절(술어에 대한 귀납)과 9.6절(작은걸음 의미론의 성질)에서 다룬다.

# 3.1 막힌 항
%%%
tag := "ch24-s1"
number := false
%%%

1부의 항은 불 리터럴, 조건식, 변수, 추상화, 적용이다. 변수는 de Bruijn 인덱스 $`\#i`이고, 추상화 $`\lambda x.\,b`에는 타입 주석이 없다. 타입은 $`\mathsf{Bool}`과 화살표 $`A\to B`다. 값은 리터럴과 추상화이며, 추상화는 몸에 무엇이 들어 있든 값이다. 실행은 값 호출이다. 1–2장의 규칙은 조건을 먼저 계산한 뒤 가지를 고르고, 함수를 먼저 계산한 뒤 인자를 계산하며, β는 값에만 적용한다.

$$`\dfrac{c\to_v c'}{\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ \mathsf{if}\,c'\,\mathsf{then}\,t\,\mathsf{else}\,e}\;\textsf{If-Cond}`

$$`\dfrac{}{\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ e}\;\textsf{If-False}`

$$`\dfrac{f\to_v f'}{f\,a\to_v f'\,a}\;\textsf{App-Fun}\qquad\dfrac{v\ \text{value}\qquad a\to_v a'}{v\,a\to_v v\,a'}\;\textsf{App-Arg}\qquad\dfrac{v\ \text{value}}{(\lambda x.\,b)\,v\to_v b[v/x]}\;\beta`

정의 2.2의 타입 판단에는 규칙이 다섯 개 있다. Var의 전제 $`(\#i:A)\in\Gamma`는 문맥 $`\Gamma`의 $`i`번째 자리가 $`A`라는 뜻이다.

$$`\dfrac{}{\Gamma\vdash b:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{(\#i:A)\in\Gamma}{\Gamma\vdash\#i:A}\;\textsf{Var}\qquad\dfrac{\Gamma\vdash c:\mathsf{Bool}\quad\Gamma\vdash t:A\quad\Gamma\vdash e:A}{\Gamma\vdash\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e:A}\;\textsf{If}`

$$`\dfrac{\Gamma,x{:}A\vdash b:B}{\Gamma\vdash\lambda x.\,b:A\to B}\;\textsf{Lam}\qquad\dfrac{\Gamma\vdash f:A\to B\quad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B}\;\textsf{App}`

*정의 (막힌 항).* 값이 아니고 걸음도 없는 항을 *막혔다*고 한다. Lean으로는 공유 모듈 `DTBook/Lang/Simple.lean`의 `Value`와 `Step`을 써서 이렇게 쓴다.

```lean
namespace Simple

def Stuck (t : Tm) : Prop :=
  ¬ Value t ∧ ∀ u, ¬ Step t u
```

앞 절반은 막힌 항을 끝난 항과 구별하고, 뒤 절반은 더 갈 수 있는 항과 구별한다.

*예 3.1.* 항 $`\mathsf{true}\,\mathsf{true}`는 막혔다. 이 항은 함수 자리에 리터럴이 있는 적용이다. App-Fun과 App-Arg는 $`\mathsf{true}`의 걸음을 요구하는데 리터럴에는 걸음이 없고, β는 추상화를 요구한다. 규칙 어디에도 실행기가 다음에 무엇을 해야 하는지 적혀 있지 않다. 변수 $`\#0`도 막혔다. 변수를 다루는 규칙이 없기 때문이다.

```lean
theorem true_true_stuck :
    Stuck (.app (.lit true) (.lit true)) := by
  apply And.intro
  · intro h
    cases h
  · intro u h
    cases h with
    | appFun h => cases h
    | appArg _ h => cases h

theorem var_stuck : Stuck (.var 0) := by
  apply And.intro
  · intro h
    cases h
  · intro u h
    cases h
```

`apply And.intro`는 논리곱을 두 목표로 나눈다. 첫째 증명의 둘째 목표에서 걸음 `h`는 `appFun`이거나 `appArg`일 수밖에 없고, 둘 다 `Step (.lit true) _`를 전제로 갖는다. `cases`는 `Step`의 어떤 생성자도 왼쪽에 리터럴을 둘 수 없음을 찾아낸다. β는 왼쪽에 추상화를 요구하므로 경우를 나눌 것도 없이 제외된다.

1장은 규칙이 하나도 적용되지 않는 항에는 더 계산할 것이 없다고 말했다. 그 장의 리터럴과 조건식만 있는 언어에서는 이 말이 맞다. 걸음이 없는 항은 모두 리터럴이기 때문이다. 적용이 생기면 틀린 말이 된다. $`\mathsf{true}\,\mathsf{true}`에는 걸음이 없지만 결과가 아니라 오류다. 값으로 끝난 실행은 끝난 것이고, 막힌 항으로 끝난 실행은 잘못된 것이다. 이 장의 정리는 타입이 있으면 두 번째 끝이 없다고 말한다.

타입 검사기는 프로그램이 실행되기 전에 그것을 본다. 실행은 경로 $`t_0\to_v t_1\to_v\cdots`이고, 검사는 $`t_0`만 살펴보았다. 뒤의 항들은 아무도 검사하지 않았고, $`t_0`의 일부도 아니다. β가 변수 자리에 인자를 넣으므로 $`t_1`에는 $`t_0`에 없던 항이 들어 있을 수 있다. 그래서 질문이 둘 생긴다. 검사를 통과했고 끝나지 않은 항에는 늘 다음 걸음이 있는가? 그 다음 항도 검사를 다시 통과하는가? 앞의 것이 *진행*이고 뒤의 것이 *보존*이다. 진행(정리 3.2)은 이렇게 읽는다. 닫힌 항에 타입이 있으면 그 항은 값이거나 걸음이 있다. 보존(정리 3.3)은 이렇게 읽는다. 타입이 $`A`인 항이 한 걸음 가면 결과의 타입도 $`A`다. 둘을 합친 것이 따름정리 3.4, *타입 안전성*이다. 닫히고 타입이 있는 항에서 유한 걸음으로 도달한 어느 항도 막히지 않는다. 보존에 따라 경로 위의 모든 항은 처음 항과 같은 타입이고, 진행에 따라 타입이 있는 항은 막히지 않는다. 진행은 빈 문맥을 요구하고, 보존은 어떤 문맥에서도 성립한다.

# 3.2 지역 이름
%%%
tag := "ch24-s2"
number := false
%%%

타입이 실행 중에 어떻게 바뀌는지 따라가려면 한 계산이 다른 계산에 재료를 주는 프로그램이 필요하다. 2장은 $`\mathsf{flip}\,m`을 실행했다. 입력선 $`m=\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}`가 적용 안에 들어 있는 식이다. 프로그래머라면 $`m`의 결과에 이름을 붙여 쓰고 싶을 것이다. $`m`을 계산하고, 그 답을 $`s`라고 부르고, $`s`를 뒤집는다. 이런 지역 이름에는 새 구성 요소가 필요하지 않다.

*약기 (let).* $`\mathsf{let}\ x=a\ \mathsf{in}\ t`는 $`(\lambda x.\,t)\,a`를 줄여 쓴 것이다. 항 타입의 생성자가 아니다. Lean에서는 함수 `letIn a t = .app (.lam t) a`이고, 묶인 변수 $`x`는 $`t`의 인덱스 $`\#0`이다.

약기에는 규칙이 따라온다. 우리는 이 규칙을 가정하지 않고 유도한다. 타입 규칙부터 보자. Lam은 $`\Gamma,x{:}A\vdash t:B`의 유도를 $`\Gamma\vdash\lambda x.\,t:A\to B`의 유도로 바꾸고, App은 그것을 $`\Gamma\vdash a:A`의 유도에 적용한다.

$$`\dfrac{\Gamma\vdash a:A\qquad\Gamma,x{:}A\vdash t:B}{\Gamma\vdash\mathsf{let}\ x=a\ \mathsf{in}\ t:B}\;\textsf{Let}`

Let은 이렇게 읽는다. (1) $`a`의 타입이 $`A`이고 (2) 몸 $`t`가 $`x`가 $`A`의 원소라는 가정 아래에서 타입 $`B`이면, 전체의 타입은 $`B`다. 몸은 특정한 $`a`마다가 아니라 임의의 $`x`에 대해 한 번만 검사한다. 그래서 타입이 있는 `let`을 실행해도 된다. $`a`가 무엇으로 계산되든 몸의 유도가 이미 그 경우를 덮고 있다.

실행에서는 $`\lambda x.\,t`가 값이므로 App-Fun은 적용되지 않고 인자가 먼저 계산된다. App-Arg와 β에서 유도 규칙 두 개가 나온다.

$$`\dfrac{a\to_v a'}{\mathsf{let}\ x=a\ \mathsf{in}\ t\ \to_v\ \mathsf{let}\ x=a'\ \mathsf{in}\ t}\;\textsf{Let-Arg}\qquad\dfrac{v\ \text{value}}{\mathsf{let}\ x=v\ \mathsf{in}\ t\ \to_v\ t[v/x]}\;\textsf{Let-}\beta`

`let`은 묶인 식을 먼저 값으로 계산한 뒤 그 값을 몸에 대입한다. 표기가 말하는 그대로다. 유도한 규칙은 Lean에서 각각 한 줄이며, 유도를 생성자로 그대로 적은 것이다.

```lean
def letIn (a t : Tm) : Tm := .app (.lam t) a

theorem letIn_typed (ha : HasType Γ a A)
    (ht : HasType (A :: Γ) t B) :
    HasType Γ (letIn a t) B :=
  .app (.lam ht) ha

theorem Step.letArg (s : Step a a') :
    Step (letIn a t) (letIn a' t) :=
  .appArg .lam s

theorem Step.letVal (hv : Value v) :
    Step (letIn v t) (inst t v) :=
  .beta hv
```

`letIn_typed`에서 `.lam ht`는 Lam이고 바깥의 `.app … ha`는 App이다. `Step.letArg`에서 `.appArg`의 인자 `.lam`은 `Value (.lam t)`, 곧 함수가 값이라는 전제를 증명한다.

*예 3.2.* $`\mathsf{flipLet}=\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s`라 하자. 몸은 $`\mathsf{flip}\,\#0`이다. 이 항을 실행하면서 각 항 옆에 값이 아니라 타입을 적는다.

$$`\begin{aligned}\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s\ &\to_v\ \mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s&&\text{(Let-Arg, If-False inside }m\text{)}\\&\to_v\ \mathsf{flip}\,\mathsf{true}&&(\textsf{Let-}\beta)\\&\to_v\ \mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}&&(\beta)\\&\to_v\ \mathsf{false}&&(\textsf{If-True})\end{aligned}`

다섯 항은 모두 빈 문맥에서 타입이 $`\mathsf{Bool}`이다. 항마다 달라지는 것은 부분의 타입이다.

:::table +header
*
  * 항
  * 타입
  * 부분의 타입
*
  * $`\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s`
  * $`\mathsf{Bool}`
  * $`m:\mathsf{Bool}`. 몸 $`\mathsf{flip}\,s:\mathsf{Bool}`은 $`s{:}\mathsf{Bool}` 아래에서
*
  * $`\mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s`
  * $`\mathsf{Bool}`
  * $`\mathsf{true}:\mathsf{Bool}`. 몸은 위와 같다
*
  * $`\mathsf{flip}\,\mathsf{true}`
  * $`\mathsf{Bool}`
  * $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`; $`\mathsf{true}:\mathsf{Bool}`
*
  * $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}`
  * $`\mathsf{Bool}`
  * $`\mathsf{true}:\mathsf{Bool}`; $`\mathsf{false}:\mathsf{Bool}`; $`\mathsf{true}:\mathsf{Bool}`
*
  * $`\mathsf{false}`
  * $`\mathsf{Bool}`
  * 없음
:::

처음 두 항의 몸은 가정 아래에서 타입이 매겨지므로, 닫힌 항 안에 열린 항이 들어 있는 셈이다. 함수 $`\mathsf{flip}`은 처음 세 항에서 화살표 타입을 갖고, β 뒤에는 조건식 안으로 사라진다. 전체의 타입은 그대로인데 유도의 모양은 걸음마다 바뀐다. 보존은 이것이 우연이 아니라고 말하고, 3.5절의 증명은 새 유도를 옛 유도에서 어떻게 만드는지 보여 준다.

# 3.3 값의 모양
%%%
tag := "ch24-s3"
number := false
%%%

진행의 증명은 값을 만났을 때 무엇을 할지 정해야 한다. 조건식의 조건은 타입이 $`\mathsf{Bool}`인 값이고, 적용의 함수는 화살표 타입의 값이다. 두 경우 모두 그런 타입을 가질 수 있는 값이 어떤 것인지 알아야 한다. 보조정리 1.2는 리터럴에 걸음이 없다고 말했다. 새 보조정리는 값의 모양을 그 타입에서 읽어 낸다.

*보조정리 3.1 (정준형).* $`v`를 닫힌 값이라 하자. (1) $`\vdash v:\mathsf{Bool}`이면 $`v`는 $`\mathsf{true}`이거나 $`\mathsf{false}`다. (2) $`\vdash v:A\to B`이면 어떤 $`b`에 대해 $`v=\lambda x.\,b`다.

*증명.* 값은 리터럴이거나 추상화다. 리터럴에 타입을 매기는 규칙은 Lit뿐이고 그 타입은 $`\mathsf{Bool}`이다. 추상화에 타입을 매기는 규칙은 Lam뿐이고 그 타입은 화살표다. (1)에서는 리터럴이 리터럴이고, 추상화는 타입이 $`\mathsf{Bool}`일 수 없다. (2)에서는 리터럴이 화살표 타입일 수 없고, 추상화가 추상화다. $`\square`

이 증명은 항의 모양마다 타입 규칙이 정확히 하나라는 사실을 쓴다. 이 사실은 잃기 쉽다. 2부에는 어떤 유도의 끝에도 올 수 있는 변환 규칙이 더해지고, 거기서는 정준형 보조정리에 먼저 역전 보조정리가 필요하다(5장 5.8절). 증명은 문맥이 비어 있다는 사실을 쓰지 않으며, 3.6절의 Lean 진술도 모든 문맥에서 성립한다. 닫혀 있다는 조건이 필요한 곳은 진행이다. 변수에는 타입이 있지만 값이 아니기 때문이다.

# 3.4 진행
%%%
tag := "ch24-s4"
number := false
%%%

정리를 증명하기 전에, 이 정리들이 무엇을 지키는지 보자. 조건식 규칙 If를 이렇게 단순화하고 싶어질 수 있다. 가지는 하나만 실행되고 결과의 타입은 참 가지가 이미 알려 주니, 거짓 가지에는 아무 타입이든 있으면 된다는 것이다.

$$`\dfrac{\Gamma\vdash c:\mathsf{Bool}\quad\Gamma\vdash t:A\quad\Gamma\vdash e:B}{\Gamma\vdash\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e:A}\;\textsf{If-Then}`

새 규칙은 두 가지의 타입이 같을 때마다 If와 일치하므로 1부의 유도는 모두 여전히 유도다. 동반 파일 `DTBook/Demo/Ch24.lean`은 이 규칙 하나만 바꾼 `HasType`의 사본 `HasThen`을 정의하고, `HasType`의 각 유도를 `HasThen`의 유도로 보내는 `ofHasType`을 증명한다. 새 규칙은 `HasThen`의 생성자 하나다.

```lean
namespace Mistaken

example (hc : HasThen Γ c .bool) (ht : HasThen Γ t A)
    (he : HasThen Γ e B) :
    HasThen Γ (.ite c t e) A :=
  HasThen.ite hc ht he
```

*예 3.3.* $`g=(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}`라 하자. If-Then에 따라 조건식의 타입은 참 가지 $`\mathsf{flip}`의 타입 $`\mathsf{Bool}\to\mathsf{Bool}`이고, $`\mathsf{true}:\mathsf{Bool}`이므로 App이 $`g:\mathsf{Bool}`을 준다. $`g`를 실행하면 함수 자리에서 거짓 가지가 선택된다.

$$`(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}\ \to_v\ \mathsf{true}\,\mathsf{true}`

결과는 예 3.1에 따라 막혔다. 첫 걸음에서 이미 타입이 바뀌었다. 조건식의 타입은 $`\mathsf{Bool}\to\mathsf{Bool}`였는데 결과 $`\mathsf{true}`의 타입은 $`\mathsf{Bool}`이다. 이 잘못된 규칙은 보존을 먼저 깨뜨리고, 경로 끝의 막힌 항은 그 피해다. 타입 부여, 경로, 잃어버린 타입을 Lean이 확인한다.

```lean
def g : Tm :=
  .app (.ite (.lit false) flipBit (.lit true)) (.lit true)

theorem g_typed : HasThen [] g .bool :=
  .app (.ite .lit (ofHasType flipBit_typed) .lit) .lit

theorem g_runs :
    Steps g (.app (.lit true) (.lit true)) :=
  .head (.appFun .iteFalse) .refl

theorem g_loses_its_type :
    HasThen [] (.ite (.lit false) flipBit (.lit true))
        (.arr .bool .bool) ∧
      Step (.ite (.lit false) flipBit (.lit true))
        (.lit true) ∧
      ¬ HasThen [] (.lit true) (.arr .bool .bool) :=
  ⟨.ite .lit (ofHasType flipBit_typed) .lit, .iteFalse,
    fun h => nomatch h⟩

end Mistaken
```

`Steps g u`는 `g`에서 `u`까지의 유한 실행이며 3.6절에서 정의한다. `g_runs`는 한 걸음짜리 경로다. 잘못된 규칙은 옳은 유도를 모두 유지하면서 새 유도를 더하고, 새 유도가 틀리는 것은 가지의 타입이 다른 프로그램뿐이다. If는 이런 프로그램을 막는다. 어느 가지가 실행되든 결과는 유도가 약속한 타입을 갖는다.

*정리 3.2 (진행).* $`\vdash t:A`이면 $`t`는 값이거나, 어떤 $`u`에 대해 $`t\to_v u`다.

*증명.* $`\vdash t:A`의 유도에 대한 귀납으로 증명한다. Lam을 뺀 모든 규칙은 전제가 결론과 같은 문맥에 있으므로 귀납가정도 다시 빈 문맥에 대한 것이다. Lam에는 귀납가정이 필요 없다. 추상화는 값이기 때문이다.

*경우 Var.* 전제 $`(\#i:A)\in[\,]`은 빈 문맥에 가정이 있다는 주장이므로 거짓이다. 이 경우는 일어나지 않는다.

*경우 Lit과 Lam.* 리터럴과 추상화는 값이다.

*경우 If.* 항은 $`\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e`이고 $`\vdash c:\mathsf{Bool}`이다. $`c`에 대한 귀납가정에 따라 $`c\to_v c'`이면 If-Cond가 조건식을 한 걸음 보내고, 아니면 $`c`가 값이다. 뒤의 경우 $`c`의 타입이 $`\mathsf{Bool}`이므로 보조정리 3.1에 따라 그 값은 $`\mathsf{true}`이거나 $`\mathsf{false}`이고, If-True나 If-False가 조건식을 한 걸음 보낸다. If-False가 없었다면 $`c=\mathsf{false}`인 경우가 무너졌을 것이다. $`\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{false}`는 타입이 있는데 값도 아니고 걸음도 없는 항이 된다.

*경우 App.* 항은 $`f\,a`이고 $`\vdash f:A\to B`, $`\vdash a:A`이다. $`f`에 대한 귀납가정에 따라 $`f\to_v f'`이면 App-Fun이 적용을 한 걸음 보내고, 아니면 $`f`가 값이다. 그 다음 $`a`에 대한 가정을 쓴다. $`a\to_v a'`이면 App-Arg가 적용을 한 걸음 보내고(함수 $`f`가 값이라는 전제는 성립한다), 아니면 $`a`도 값이다. 이제 $`f`는 화살표 타입의 닫힌 값이므로 보조정리 3.1에 따라 추상화 $`\lambda x.\,b`이고, β가 적용을 한 걸음 보낸다. $`\square`

규칙의 순서가 곧 경우 분석의 순서다. 마지막 두 경우에서 귀납가정은 “값이거나 걸음이 있다”는 선택지를 준다. 걸음이 있으면 합동 규칙이 이름 붙고, 값이면 보조정리 3.1이 그 모양을 정한 뒤 계산 규칙이 이름 붙는다.

# 3.5 보존
%%%
tag := "ch24-s5"
number := false
%%%

*정리 3.3 (보존).* $`\Gamma\vdash t:A`이고 $`t\to_v u`이면 $`\Gamma\vdash u:A`다.

*증명.* 모든 $`\Gamma`와 $`A`에 대해 $`t\to_v u`의 유도에 대한 귀납으로 증명한다. 각 경우에서 $`t`의 타입 유도를 역전한다. 항의 모양마다 타입 규칙이 하나이므로, $`t`의 모양이 유도의 마지막 규칙을 정한다.

*경우 If-True와 If-False.* $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,t\,\mathsf{else}\,e:A`의 유도는 If로 끝나므로 $`\Gamma\vdash t:A`를 담고 있고, $`t`가 결과다. If-False에서는 $`e`에 대한 전제를 쓴다.

*경우 If-Cond.* 유도에는 $`\Gamma\vdash c:\mathsf{Bool}`이 있다. $`c\to_v c'`에 대한 귀납가정이 $`\Gamma\vdash c':\mathsf{Bool}`을 주고, 가지는 그대로 둔 채 If가 유도를 다시 만든다.

*경우 App-Fun과 App-Arg.* 같다. 유도는 App으로 끝나고, 귀납가정은 걸음을 간 부분의 타입을 지키며, App이 유도를 다시 만든다.

*경우 β.* 항은 $`(\lambda x.\,b)\,v`이고 결과는 $`b[v/x]`다. 유도는 App으로 끝나며 $`\Gamma\vdash\lambda x.\,b:A'\to A`와 $`\Gamma\vdash v:A'`를 담는다. 앞의 것은 Lam으로 끝나므로 $`\Gamma,x{:}A'\vdash b:A`다. 정리 2.3의 한 변수 형태 `HasType.inst`가 $`\Gamma\vdash b[v/x]:A`를 준다. $`\square`

귀납가정만으로는 모자란 경우는 β뿐이다. 몸의 유도는 타입이 $`A'`인 변수 $`x`에 대한 것인데 결과에서는 그 자리에 인자가 들어간다. 모자란 것은 치환에 관한 정리, 바로 그것이다. 증명은 $`v`가 값이라는 사실을 쓰지 않았다. 그 조건은 타입이 아니라 실행에 속한다. 우리는 걸음에 대해 귀납하고 TAPL은 타입 유도에 대해 귀납한다. 걸음이 어느 역전이 필요한지 정해 준다.

*예 3.4.* 보존은 예 3.2의 각 항에 $`\mathsf{Bool}`의 유도가 있음을 약속하고, 그것을 이전 유도에서 만드는 방법도 알려 준다. $`D_\mathsf{flip}`을 2장의 $`\Gamma\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`의 유도라 하자. 이 유도는 $`\Gamma`의 가정을 쓰지 않으므로 어떤 문맥에서도 유효하다. 첫 항의 유도는 다음과 같다.

$$`\dfrac{\dfrac{\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash m:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

첫 걸음 Let-Arg는 증명의 경우 App-Arg다. 귀납가정이 $`m`의 유도를 $`\mathsf{true}`의 유도, 곧 Lit로 바꾼다.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

둘째 걸음 Let-β는 경우 β이고, 여기서는 새 유도가 옛 유도의 부분 트리가 아니다. 정리 2.3은 $`s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}`의 유도와 $`\vdash\mathsf{true}:\mathsf{Bool}`의 유도를 받아, 앞의 것에서 잎 Var를 뒤의 것으로 바꾼다.

$$`\dfrac{D_\mathsf{flip}\qquad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}}{\vdash\mathsf{flip}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{App}`

셋째 걸음은 다시 β다. 마지막 유도를 역전하면 $`\mathsf{flip}`의 몸이 드러난다. $`x{:}\mathsf{Bool}\vdash\mathsf{if}\,x\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}`의 유도이고, $`x\mapsto\mathsf{true}`에 대한 정리 2.3이 $`x`의 잎을 Lit로 바꾼다. 마지막 걸음 If-True는 참 가지의 전제를 가져온다.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}`

유도는 다섯 개이고 타입은 하나다. 각 유도는 증명의 경우 하나로 앞의 유도에서 나왔다.

# 3.6 Lean: 논리합·존재의 제거와 실행 경로
%%%
tag := "ch24-s6"
number := false
%%%

진행은 $`t`가 값이거나 걸음이 있다고 결론짓는데, 걸음이 있다는 것은 그 걸음으로 도달하는 항이 존재한다는 뜻이다. 이 두 연결사가 `∨`와 `∃`다. 2장은 익명 생성자 `⟨_, _⟩`로 `∧`와 `∃`의 증거를 만들었다. 이 절은 그런 증거를 분해하는 법과 `∨`의 증거를 만드는 법을 가르친다. 그리고 3.3–3.5절의 정리를 증명한다. 증명에는 아직 없는 정의가 하나 필요한데, 유한 실행 $`t\to_v^{*}u`다.

공유 모듈은 유한 실행을 `Step`의 반사 추이 폐포를 직접 써서 귀납 술어로 정의한다. 선언은 다음과 같다.

```
inductive Steps : Tm → Tm → Prop where
  | refl : Steps a a
  | head : Step a b → Steps b c → Steps a c
```

생성자를 다시 진술하는 예 두 개를 보자. 첫째는 걸음이 없는 경로이고, 둘째는 경로 앞에 걸음 하나를 붙인다.

```lean
example : Steps a a := .refl

example (s : Step a b) (rest : Steps b c) :
    Steps a c :=
  .head s rest
```

모든 항은 0걸음에 자기 자신에 도달하고, $`a`가 $`b`로 한 걸음 가고 $`b`가 $`c`에 도달하면 $`a`가 $`c`에 도달한다. 폐포를 직접 정의하는 이유는 두 가지다. 먼저 경로에 대한 증명이 생성자마다 경우 하나씩인 귀납이 된다. `head`에서 걸음이 앞에 오므로 귀납은 첫 걸음을 떼어 내며, 이 순서는 보존이 가정을 쓰는 순서와 같다. 또 Lean 핵심 라이브러리에는 반사 추이 폐포가 없다. Mathlib의 `Relation.ReflTransGen`이 같은 생각이지만 이 책은 Mathlib을 가져오지 않는다. 두 경로를 이어 붙이는 보조정리는 동반 파일의 `Steps.trans`다.

논리합의 증거는 왼쪽을 증명하는 `h`로 만든 `Or.inl h`이거나 오른쪽을 증명하는 `Or.inr h`다. 증거를 *제거*하는 방법은 경우 나누기다. `rcases h with p | q`는 `h : P ∨ Q`를 두 목표로 나누고, 하나에는 `p : P`가, 다른 하나에는 `q : Q`가 있다. 패턴 `⟨u, s⟩`는 `h : ∃ u, Step t u`를 증인 `u`와 증거 `s : Step t u`로 나눈다. 패턴은 중첩할 수 있다. `rcases ih with v | ⟨u, s⟩`는 “값이거나 걸음이 있다”를 값 `v`가 있는 경우와 증인과 걸음이 있는 경우로 나눈다. `obtain pattern := proof`는 증명 항에 대한 `rcases`다. `obtain ⟨b, rfl⟩ := canonical_bool v hc`에서 증명은 `∃ b, v = .lit b`이고, 패턴이 `b`에 이름을 주며, `rfl`은 등식 `v = .lit b`를 모든 곳에 *대입*하여 `v`가 `.lit b`로 바뀌어 사라지게 한다. 패턴 `rfl`은 등식 한쪽에 변수가 있어야 하고, 양쪽 모두 변수가 아니면 `rcases`가 오류를 낸다.

정준형에는 귀납이 필요 없다. 값은 리터럴이거나 추상화이고, 불가능한 조합에서는 맞는 생성자가 타입 유도에 없으며 `cases h`가 그것을 찾아낸다.

```lean
theorem canonical_bool (hv : Value v)
    (h : HasType Γ v .bool) : ∃ b, v = .lit b := by
  cases hv with
  | lit => exact ⟨_, rfl⟩
  | lam => cases h

theorem canonical_arr (hv : Value v)
    (h : HasType Γ v (.arr A B)) : ∃ b, v = .lam b := by
  cases hv with
  | lit => cases h
  | lam => exact ⟨_, rfl⟩
```

진행에는 Hitchhiker's Guide 6.7절의 요령이 필요하다. `h : HasType [] t A`에 `induction h`를 쓰면 실패한다. `[]`는 `HasType`의 인자인데 변수가 아니기 때문이다. 그래서 임의의 문맥 `Γ`와 가정 `hΓ : Γ = []`을 두고 진술을 증명하고, `[]`에 대한 정리는 `rfl`로 얻는다. `hΓ`가 `Γ`를 언급하므로 귀납은 이를 모든 경우로 가져오고, 각 귀납가정은 `Γ = [] → …`로 읽힌다. 패턴 `@ite Γ c t A e hc _ _ ihc _ _`는 `@`가 요구하는 대로 생성자의 인자를 암시적인 것부터 모두 이름 붙인다. 증명은 다음과 같다.

```lean
theorem progress_aux (h : HasType Γ t A) (hΓ : Γ = []) :
    Value t ∨ ∃ u, Step t u := by
  induction h with
  | lit => exact .inl .lit
  | lam _ _ => exact .inl .lam
  | var hl =>
    subst_vars
    cases hl
  | @ite Γ c t A e hc _ _ ihc _ _ =>
    rcases ihc hΓ with v | ⟨c', s⟩
    · obtain ⟨b, rfl⟩ := canonical_bool v hc
      cases b
      · exact .inr ⟨_, .iteFalse⟩
      · exact .inr ⟨_, .iteTrue⟩
    · exact .inr ⟨_, .iteCond s⟩
  | @app Γ f A B a hf ha ihf iha =>
    rcases ihf hΓ with vf | ⟨f', s⟩
    · rcases iha hΓ with va | ⟨a', s⟩
      · obtain ⟨b, rfl⟩ := canonical_arr vf hf
        exact .inr ⟨_, .beta va⟩
      · exact .inr ⟨_, .appArg vf s⟩
    · exact .inr ⟨_, .appFun s⟩

theorem progress (h : HasType [] t A) :
    Value t ∨ ∃ u, Step t u :=
  progress_aux h rfl
```

경우 Var에서 목표와 증거는 다음과 같다.

```
hl : Lookup Γ✝ i✝ A✝
hΓ : Γ✝ = []
⊢ Value (Tm.var i✝) ∨ ∃ u, Step (Tm.var i✝) u
```

여기서 ✝는 Lean이 만든 이름으로, 증명에서 언급할 수 없음을 뜻한다. `subst_vars`는 한쪽이 변수인 가정 `x = e`나 `e = x`를 모두 찾아 그 변수를 모든 곳에서 바꾸고, 여기서는 `Γ✝`를 `[]`로 바꾸며 가정을 지운다. 변수가 아닌 두 식 사이의 등식, 예를 들어 `[] = A :: Γ`는 대입할 수 없다. 그런 등식은 `cases`나 `simp at`이 대신 닫는다. 그 뒤의 상태는 다음과 같다.

```
hl : Lookup [] i✝ A✝
⊢ Value (Tm.var i✝) ∨ ∃ u, Step (Tm.var i✝) u
```

빈 문맥에서의 `Lookup`에는 생성자가 없으므로 `cases hl`이 목표를 닫는다. 이것이 종이 증명의 경우 Var다. 경우 If에서는 `rcases ihc hΓ`의 첫째 갈래가 `v : Value c`를 갖고, `obtain ⟨b, rfl⟩` 뒤에는 조건이 리터럴이 된다.

```
hc : HasType Γ (Tm.lit b) Ty.bool
v : Value (Tm.lit b)
⊢ Value ((Tm.lit b).ite t e) ∨ ∃ u, Step ((Tm.lit b).ite t e) u
```

`cases b`는 이것을 `iteTrue`를 쓰는 리터럴 `true`와 `iteFalse`를 쓰는 `false`로 나눈다. `⟨_, .iteFalse⟩`에서 밑줄은 증인이며, Lean이 걸음에서 읽어 낸다.

보존은 걸음에 대한 귀납이다. 타입 `A`는 일반화해야 한다. 귀납가정을 전체의 타입이 아니라 부분의 타입(조건에서는 `Bool`, 함수에서는 화살표)에서 쓰기 때문이다. 각 경우는 `cases h with | ite hc ht he => …`로 타입 유도를 역전하면서 전제에 이름을 붙인다.

```lean
theorem preservation (s : Step t u)
    (h : HasType Γ t A) : HasType Γ u A := by
  induction s generalizing Γ A with
  | iteCond _ ih =>
    cases h with
    | ite hc ht he => exact .ite (ih hc) ht he
  | iteTrue =>
    cases h with
    | ite _ ht _ => exact ht
  | iteFalse =>
    cases h with
    | ite _ _ he => exact he
  | appFun _ ih =>
    cases h with
    | app hf ha => exact .app (ih hf) ha
  | appArg _ _ ih =>
    cases h with
    | app hf ha => exact .app hf (ih ha)
  | beta _ =>
    rename_i v b hv
    cases h with
    | app hf ha =>
      cases hf with
      | lam hb => exact ha.inst hb
```

`beta` 줄이 종이 증명의 경우 β다. 생성자 `Step.beta : Value v → Step (.app (.lam b) v) (inst b v)`에는 암시적 인자 `b`와 `v`가 있는데, `induction … with`의 갈래는 이들에 이름을 주지 않고 Lean은 `b✝`와 `v✝`로 보여 준다. 목표는 이렇다.

```
a✝ : Value v✝
h : HasType Γ (b✝.lam.app v✝) A
⊢ HasType Γ (inst b✝ v✝) A
```

`rename_i v b hv`는 문맥의 이름 없는 가정 중 마지막 세 개에 나타나는 순서대로 이름을 준다. 곧 `v✝`, `b✝`, `a✝`다.

```
hv : Value v
h : HasType Γ (b.lam.app v) A
⊢ HasType Γ (inst b v) A
```

세는 것이 중요하다. `rename_i b v`라고 쓰면 마지막 둘, 곧 `b✝`와 증거 `a✝`에 이름이 붙고 `v✝`는 이름 없이 남는다. 역전하면 `ha : HasType Γ v A'`를 얻고, 추상화 안쪽을 역전하면 `hb : HasType (A' :: Γ) b A`를 얻는다. `ha.inst hb`가 정리 2.3, 곧 `HasType.inst (ha : HasType Γ a A) (h : HasType (A :: Γ) b B) : HasType Γ (inst b a) B`이며 증명은 공유 모듈 `Lang/SimpleMeta.lean`에 있다.

경로를 따라가는 보존은 `Steps`에 대한 귀납이고, 정의의 두 경우를 각각 다룬다. `head`에서는 걸음 `s`가 먼저 오고 `ih`는 경로의 나머지에 대한 것이다.

```lean
theorem reachableType (hs : Steps t u)
    (h : HasType Γ t A) : HasType Γ u A := by
  induction hs with
  | refl => exact h
  | head s _ ih => exact ih (preservation s h)
```

3.2절의 예 경로와 그 타입은 다음과 같다.

```lean
def flipLet : Tm :=
  letIn m (.app flipBit (.var 0))

theorem flipLet_typed : HasType [] flipLet .bool :=
  letIn_typed m_typed (.app flipBit_typed (.var .here))

theorem flipLet_runs : Steps flipLet (.lit false) :=
  .head (.letArg .iteFalse)
    (.head (.letVal .lit)
      (.head (.beta .lit) (.head .iteTrue .refl)))

example : HasType [] (.lit false) .bool :=
  reachableType flipLet_runs flipLet_typed

example : HasType []
    (letIn (.lit true) (.app flipBit (.var 0))) .bool :=
  preservation (.letArg .iteFalse) flipLet_typed
```

각 `.head`는 손 계산의 한 줄이다. Lean이 `inst (.app flipBit (.var 0)) (.lit true)`를 `.app flipBit (.lit true)`로 스스로 계산하므로 중간 항을 쓸 필요가 없다. 첫째 `example`은 경로 끝의 타입을 시작의 타입에서 얻는다. `false`를 들여다보지 않는다. 둘째는 한 걸음에 대해 같은 일을 한다.

안전성에는 도구가 둘 더 필요하다. `simp [Stuck] at hstuck`는 목표 대신 가정 `hstuck`을 다시 쓰고, 그러면서 `Stuck`을 펼친다. 다시 쓴 가정이 `False`가 되면 `simp at`이 목표를 닫는다. 아무것도 바뀌지 않으면 오류를 보고한다.

```lean
theorem safety (hs : Steps t u)
    (h : HasType [] t A) : ¬ Stuck u := by
  intro hstuck
  simp [Stuck] at hstuck
  obtain ⟨hnv, hns⟩ := hstuck
  rcases progress (reachableType hs h) with hv | ⟨w, st⟩
  · exact hnv hv
  · exact hns w st
```

가정은 `hstuck : ¬Value u ∧ ∀ (u_1 : Tm), ¬Step u u_1`이 되고, `hnv`는 값을 반박하며 `hns`는 걸음을 반박한다. 더 짧은 증명은 `simp_all`에 이 정리를 맡긴다. `simp_all [Stuck]`은 모든 가정과 목표를 서로의 도움을 받아 단순화하고, 받은 정의를 펼친다. 첫째 목표에서는 `hv : Value u`가 `Stuck u`의 `Value u`를 `True`로 바꾸어 가정이 거짓이 된다. 둘째 목표에서는 걸음 `st`가 `hns`와 모순된다.

```lean -keep
example (hs : Steps t u) (h : HasType [] t A) :
    ¬ Stuck u := by
  intro hstuck
  rcases progress (reachableType hs h) with
    hv | ⟨w, st⟩ <;> simp_all [Stuck]
```

Lean은 이 예를 검사한 뒤 버린다. `simp_all`이 실패하면 어느 가정이 문제인지 메시지가 알려 주지 않으므로, 긴 형태를 정리로 둔다.

# 3.7 안전성과 그 한계
%%%
tag := "ch24-s7"
number := false
%%%

*따름정리 3.4 (타입 안전성).* $`\vdash t:A`이고 $`t\to_v^{*}u`이면 $`u`는 막히지 않았다. 그 항은 값이거나 걸음이 있다.

*증명.* 경로에 대한 귀납으로 $`\vdash u:A`를 얻는다. 빈 경로는 유도를 그대로 두고, 걸음으로 시작하는 경로는 먼저 정리 3.3을 적용한다. 그 $`u`에 정리 3.2를 적용한다. $`\square`

Lean 판본은 3.6절의 `safety`이며, “값이거나 걸음이 있다” 대신 `¬ Stuck u`를 쓴다. Hitchhiker's Guide 9.6절은 WHILE에서 어떤 상태가 끝 상태인 것은 문장이 `skip`일 때뿐임을 확인하여 빠진 규칙이 없음을 보인다. 여기서는 진행의 경우 분석이 같은 확신을 준다. 각 경우에서 규칙을 찾았기 때문이다.

이 따름정리는 유한 걸음으로 도달한 항이 막히지 않는다는 것만 말한다. 경로가 끝난다는 말은 하지 않는다. 끝없는 경로는 모든 항에 다음 항이 있고 막힌 항이 없으며, 따름정리는 그 경로의 유한한 앞부분마다 성립한다. 이 장의 조각에서는 경로가 실제로 끝나며 3.8절이 그것을 보이지만, 그것은 별개의 정리다. 일반 재귀가 있는 언어(TAPL §11.11)에서는 타입 안전성이 살아남고 종료는 사라진다. 잘 실행되는 프로그램이 모두 타입을 갖는다는 말도 아니다. $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}`은 문제없이 $`\mathsf{true}`로 실행되지만 타입이 없다. If가 두 가지에 같은 타입을 요구하기 때문이다.

이 요구에는 대가가 있고, 그 대가가 2부를 연다. 이 책의 장치는 요청에 두 모드 중 하나로 응답한다. 즉시 모드에서는 불 값 $`\mathsf{true}`를 돌려주고, 질의 모드에서는 함수 $`\mathsf{flip}`을 돌려주며 호출자는 그 함수에 다음 신호를 넣는다. 모드 $`b`로 응답을 고르는 함수는 $`\lambda b.\,\mathsf{if}\,b\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}`일 것이다. 1부는 이 함수에 어떤 타입도 줄 수 없다.

```lean
theorem reader_untypable : ¬ ∃ A, HasType []
    (.lam (.ite (.var 0) (.lit true) flipBit)) A := by
  intro hex
  obtain ⟨A, h⟩ := hex
  cases h with
  | lam h =>
    cases h with
    | ite _ ht he =>
      cases ht
      cases he
```

Lam과 If에 `cases`를 쓰면 전제는 `ht : HasType _ (.lit true) B`와 `he : HasType _ flipBit B`가 된다. 첫째가 `B`를 `.bool`로 못 박고, 그러면 `he`는 추상화 `flipBit`의 타입이 `.bool`이라는 말이 되어 `cases he`가 맞는 생성자를 찾지 못한다. 3.4절은 이 요구를 그냥 버릴 수 없음을 보였다. 잘못된 규칙은 이 프로그램에 타입을 주고 같은 프로그램이 막히게 한다. 필요한 것은 $`b`에 의존하는 응답의 타입이다. 그러면 참 가지는 $`\mathsf{Bool}`에 대해, 거짓 가지는 $`\mathsf{Bool}\to\mathsf{Bool}`에 대해 검사한다. 2부가 이 타입을 만든다.

경계 사례는 각 가정이 무엇을 위한 것인지 보여 준다.

*변수는 막혔고, 문맥이 그것을 가른다.* 문맥 $`[\mathsf{Bool}]`에서 변수 $`\#0`의 타입은 $`\mathsf{Bool}`이며, 예 3.1의 `var_stuck`에 따라 값도 아니고 걸음도 없다. 정리 3.2가 빈 문맥을 요구하는 이유다. 보존에는 이런 조건이 없다. 모든 문맥에서 증명되었다.

```lean
example : HasType [.bool] (.var 0) .bool := .var .here
```

*추상화는 몸에 걸음이 남아 있어도 값이다.* 추상화 $`\lambda x.\,m`의 몸 $`m`에는 걸음이 있다. 값 호출에서 이 추상화는 값이고 자기 걸음은 없다. 적용되지 않은 몸을 실행하는 규칙이 없기 때문이다.

```lean
example : Value (.lam m) ∧ ∃ u, Step m u :=
  ⟨.lam, _, .iteFalse⟩

example : ¬ Step (.lam m) u := fun h => nomatch h
```

그래서 실행은 아직 계산할 식이 남아 있는 값에서 끝날 수 있다. 몸은 추상화가 적용될 때에야 드러난다.

*막힌 닫힌 항은 타입이 없다.* 막힌 닫힌 항에 타입이 있다면 그 항에서 자기 자신으로 가는 빈 경로가 따름정리 3.4와 모순된다. $`\mathsf{true}\,\mathsf{true}`는 직접 확인할 수 있다. Lit는 $`\mathsf{true}`에 타입 $`\mathsf{Bool}`만 주고, 그것은 화살표가 아니기 때문이다.

```lean
theorem true_true_untyped : ¬ ∃ A,
    HasType [] (.app (.lit true) (.lit true)) A := by
  intro hex
  obtain ⟨A, h⟩ := hex
  cases h with
  | app hf _ => cases hf
```

*이 정리는 이 조각에 대한 것이다.* 안전성은 1부의 타입, 항, 걸음 규칙에 대해서만 증명했다. 항의 타입이 다른 항을 언급할 수 있고 걸음이 타입을 바꿀 수 있는 2부로는 넘어가지 않는다. 거기서 보존을 증명하려면 이 장이 쓰지 않은 변환의 성질이 필요하며, 무엇이 모자란지는 5장 5.10절에 있다.

# 3.8 심화: 값에 도달하는가
%%%
tag := "ch24-s8"
number := false
%%%

안전성은 한 가능성을 열어 둔다. 닫히고 타입이 있는 항이 영원히 걸음을 가면서 막히지도 끝나지도 않을 수 있다. 타입 없는 구문에서는 실제로 그렇다. 항 $`\Omega=(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)`는 β로 자기 자신이 된다. 이 항은 타입이 없다. 유도하려면 $`A=A\to B`인 타입 $`A`가 있어야 한다. 이 절은 닫히고 타입이 있는 항이 모두 값에 도달함을 증명한다. 이것이 *약한 정규화*이며 타입 안전성과 다른 정리다. Mimram의 _Program = Proof_ [§4.2.5 “Weak normalization”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193)(193쪽)은 TAPL 12장을 바탕으로 값 호출에서 이를 증명한다.

*정의 3.5 (멈춤).* 어떤 값 $`v`에 대해 $`t\to_v^{*}v`이면 항 $`t`는 *멈춘다*.

자연스러운 시도는 타입 유도에 대한 귀납에서 성질을 “$`t`는 멈춘다”로 두는 것이다. 리터럴, 추상화(값은 빈 경로로 멈춘다), 조건식(조건이 멈추고, 이어서 가지)에서는 통한다. App에서 실패한다. 귀납가정은 $`f`가 값 $`\lambda x.\,b`에 도달하고 $`a`가 값 $`v`에 도달한다고 말한다. 그러면 $`f\,a\to_v^{*}(\lambda x.\,b)\,v\to_v b[v/x]`인데, $`b[v/x]`에 대해서는 아무것도 알 수 없다. $`f\,a`의 부분 항이 아니고, “멈춘다”는 함수 값이 있다는 말이지 그것을 적용해도 멈춘다는 말이 아니기 때문이다. 처방은 정의에 빠진 정보를 담은 성질이다. 이 성질은 *타입*에 대한 재귀로 정의하며, 화살표 타입에서는 함수를 적용했을 때 무슨 일이 일어나는지를 말한다. 타입으로 색인된 이런 술어의 가족을 *논리 관계*라 한다.

*정의 3.6 (좋은 항).* 항에 대한 술어 $`\mathrm{Good}_A`를 타입 $`A`에 대한 재귀로 정의한다.

$$`\begin{aligned}\mathrm{Good}_{\mathsf{Bool}}(t)&\iff t\to_v^{*}b\ \text{for some literal}\ b\\\mathrm{Good}_{A\to B}(t)&\iff t\ \text{halts, and}\ \mathrm{Good}_B(t\,a)\ \text{for every value}\ a\ \text{with}\ \mathrm{Good}_A(a).\end{aligned}`

재귀는 항이 아니라 타입에 대한 것이다. 둘째 절의 항 $`t\,a`는 $`t`보다 크지만 그 술어는 $`\mathrm{Good}_B`이고 $`B`는 $`A\to B`보다 작다. 화살표 절은 좋은 *값*에 대해서만 양화한다. 값 호출에서 함수는 인자가 값에 도달한 뒤에야 인자를 받기 때문이다. 동반 파일이 `Halts`와 `Good`을 정의하며, 위의 절들이 그 정의와 정의적으로 같음을 Lean이 확인한다.

```lean
example : Halts t ↔ ∃ v, Steps t v ∧ Value v := Iff.rfl

example : Good .bool t ↔ ∃ b, Steps t (.lit b) := Iff.rfl

example : Good (.arr A B) t ↔ Halts t ∧
    ∀ a, Value a → Good A a → Good B (.app t a) :=
  Iff.rfl
```

*보조정리 3.7 (좋은 항은 멈춘다).* $`\mathrm{Good}_A(t)`이면 $`t`는 멈춘다. *증명.* $`A`에 대한 경우 분석이다. $`\mathsf{Bool}`에서는 리터럴이 값이다. 화살표 타입에서는 멈춤이 첫째 성분이다. $`\square`

*보조정리 3.8 (경로를 따른 닫힘).* (1) $`t\to_v^{*}u`이고 $`\mathrm{Good}_A(u)`이면 $`\mathrm{Good}_A(t)`다. (2) $`\mathrm{Good}_A(t)`이고 $`t\to_v^{*}u`이면 $`\mathrm{Good}_A(u)`다.

*증명.* (1) $`A`에 대한 귀납이다. $`\mathsf{Bool}`에서는 $`u`의 경로 앞에 이 경로를 붙인다. 화살표 타입에서는 같은 방법으로 $`t`가 멈춘다는 것을 보이고, 좋은 값 $`a`에 대해서는 App-Fun이 경로를 $`t\,a\to_v^{*}u\,a`로 올려 주며 $`B`에 대한 귀납가정이 $`\mathrm{Good}_B(u\,a)`를 $`t\,a`로 되돌린다. (2) 한 걸음 $`t\to_v u`를 잡고 경로에 대해 귀납한다. 값 $`v`에 대해 $`t\to_v^{*}v`이면 $`t`는 걸음이 있으므로 값이 아니고, 따라서 경로에 첫 걸음이 있으며 정리 2.4(결정성)에 따라 그 걸음은 $`u`로 간다. 그러므로 $`u\to_v^{*}v`다. 나머지는 (1)과 같고, 걸음 $`t\,a\to_v u\,a`는 App-Fun에서 나온다. $`\square`

방향 (2)에서 정리 2.4가 쓰인다. 결정성이 없으면 좋은 $`t`가 $`u`로 가는 걸음이 아닌 다른 걸음으로 값에 도달할 수 있다. 동반 파일은 결정성을 비공개로 다시 증명한다. 1부의 데모 파일은 공유 언어만 가져오기 때문이다.

*정리 3.9 (기본 정리).* $`\Gamma\vdash t:A`이고, 치환 $`\sigma`가 모든 가정 $`(\#i:B)\in\Gamma`에 대해 $`\mathrm{Good}_B(\sigma(i))`를 만족하면 $`\mathrm{Good}_A(t[\sigma])`다.

*증명.* 모든 $`\sigma`에 대해 유도에 대한 귀납으로 증명한다. 경우 Lam이 몸에 대한 가정을 다른 치환으로 쓰기 때문이다.

*경우 Var.* $`t[\sigma]=\sigma(i)`는 $`\sigma`에 대한 가정에 따라 좋다.

*경우 Lit.* 리터럴은 자기 자신에 도달한다.

*경우 If.* 조건 $`c[\sigma]`는 리터럴 $`b`에 도달한다. If-Cond가 이 경로를 조건식으로 올리고, If-True나 If-False가 $`b`가 고르는 가지로 한 걸음 더 간다. 그 가지는 귀납가정에 따라 좋고, 보조정리 3.8 (1)이 좋음을 경로를 따라 되돌린다.

*경우 Lam.* $`(\lambda x.\,b)[\sigma]=\lambda x.\,b[\sigma^{\uparrow}]`는 값이므로 멈춘다. $`a`를 좋은 값이라 하자. β에 따라 $`(\lambda x.\,b[\sigma^{\uparrow}])\,a\to_v b[\sigma^{\uparrow}][a/x]`이고, 치환을 합성하면 $`b[\sigma^{\uparrow}][a/x]=b[a\cdot\sigma]`다. 여기서 $`a\cdot\sigma`는 $`\#0`을 $`a`로, $`\#(i+1)`을 $`\sigma(i)`로 보낸다. 인덱스 $`0`에서는 양변이 $`a`를 주고, 인덱스 $`i+1`에서는 왼쪽이 $`\sigma(i)`를 올리고 한 변수 치환이 다시 내린다. 치환 $`a\cdot\sigma`는 문맥 $`A,\Gamma`에 대한 가정을 만족하므로 몸에 대한 가정이 $`\mathrm{Good}_B(b[a\cdot\sigma])`를 주고, 보조정리 3.8 (1)이 적용에 대해서도 이를 준다.

*경우 App.* 귀납가정에 따라 $`f[\sigma]`는 $`A\to B`에서 좋고 $`a[\sigma]`는 $`A`에서 좋다. 보조정리 3.7에 따라 함수는 값 $`g`에 도달하고 인자는 값 $`v`에 도달하며, 보조정리 3.8 (2)에 따라 둘 다 좋다. 화살표 절을 $`g`와 $`v`에 적용하면 $`\mathrm{Good}_B(g\,v)`이고, 경로 $`f[\sigma]\,a[\sigma]\to_v^{*}g\,a[\sigma]\to_v^{*}g\,v`와 보조정리 3.8 (1)이 $`\mathrm{Good}_B(f[\sigma]\,a[\sigma])`를 준다. $`\square`

더 강한 성질이 값을 하는 곳이 경우 App이다. 함수에 대한 가정은 더 이상 “어떤 값에 도달한다”가 아니라, 그 값을 좋은 인자에 적용하면 무슨 일이 일어나는지까지 담고 있다.

*따름정리 3.10 (약한 정규화).* $`\vdash t:A`이면 $`t`는 멈춘다.

*증명.* 빈 문맥에서는 $`\sigma`에 대한 조건이 공허하다. $`\#i`를 $`\#i`로 보내는 항등 치환을 잡으면 $`t[\sigma]=t`이고, 정리 3.9가 $`\mathrm{Good}_A(t)`를 주며, 보조정리 3.7이 결론을 낸다. $`\square`

Lean 증명은 `DTBook/Demo/Ch24.lean`에 있으며, 경우 Lam이 쓰는 이름 바꾸기와 치환의 합성 법칙도 거기 있다. Lean이 확인하는 진술은 다음과 같다.

```lean
example (h : Good A t) : Halts t := good_halts h

example (h : Steps t u) (g : Good A u) : Good A t :=
  good_backward h g

example (g : Good A t) (s : Steps t u) : Good A u :=
  good_forward g s

example (h : HasType Γ t A) (σ : Nat → Tm)
    (hσ : ∀ {i B}, Lookup Γ i B → Good B (σ i)) :
    Good A (sub σ t) :=
  fundamental h σ hσ

example (h : HasType [] t A) : Halts t := normalize h

example : Halts flipLet := normalize flipLet_typed

end Simple
```

마지막 예는 예 3.2를 다시 한 번 쓴 것이다. $`\mathsf{flipLet}`은 손으로 실행해 보았고, 정리는 실행하지 않고도 그것이 멈춘다고 말한다. 이 정리는 걸음 수의 상한을 주지 않으며, 도달하는 값은 $`\lambda x.\,m`처럼 추상화일 수 있다. $`\mathrm{Good}`의 정의는 타입에 대한 재귀이고, 1부의 타입이 항을 언급하지 않는 $`\mathsf{Bool}`과 화살표의 유한 트리이기 때문에 이 재귀가 통한다. 2부에서는 타입이 항을 담고 있어 이 재귀의 바닥이 없다. 거기서의 정규화는 훨씬 어려운 정리이며 이 책은 증명하지 않는다(5장 5.10절).

# 3.9 이 장에서 새로 나온 Lean 구성 요소
%%%
tag := "ch24-s9"
number := false
%%%

뒤의 장들은 이 구성 요소를 따로 설명하지 않고 쓴다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `rcases h with p | q`
  * 논리합 `h : P ∨ Q`를 두 목표로 나누고, 하나에는 `p : P`가, 다른 하나에는 `q : Q`가 있다. 패턴 `⟨u, s⟩`는 존재나 논리곱을 나누며 패턴은 중첩할 수 있다.
  * 3.6
*
  * `obtain ⟨b, rfl⟩ := e`
  * 증명 항에 대한 `rcases`. 패턴 `rfl`은 증명이 담은 등식을 대입하여 한쪽을 없앤다.
  * 3.6
*
  * `Or.inl h`, `Or.inr h`
  * 논리합의 왼쪽 또는 오른쪽의 증거. `.inl h`, `.inr h`로도 쓴다.
  * 3.6
*
  * `inductive Steps … where | refl | head`
  * 직접 정의한 반사 추이 폐포. 빈 경로의 생성자 하나와 경로 앞에 걸음을 붙이는 생성자 하나로 이루어진다.
  * 3.6
*
  * `rename_i x y z`
  * 문맥의 이름 없는 가정 중 마지막 것들에 나타나는 순서대로 이름을 준다.
  * 3.6
*
  * `subst_vars`
  * 가정 `x = e` 또는 `e = x`가 식과 같다고 하는 변수를 모두 그 식으로 바꾸고 가정을 지운다.
  * 3.6
*
  * `simp [d] at h`
  * 목표 대신 가정 `h`를 다시 쓰고 정의 `d`를 펼친다.
  * 3.6
*
  * `simp_all [d]`
  * 모든 가정과 목표를 서로의 도움을 받아 함께 단순화하고 `d`를 펼친다. 문맥에서 따라 나오는 목표를 닫는다.
  * 3.6
:::

이 장의 연습 시트, 과제 시트와 그 해답은 별도의 Lean 파일이며, 장 아래의 패널에서 볼 수 있다.
