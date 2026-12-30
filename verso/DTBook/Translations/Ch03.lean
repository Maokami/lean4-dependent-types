-- English SHA-256: a4daa355c04b95e45f931734663b10177c831ff51f1716ebbb6a0472463548c2
-- Terminology SHA-256: 6f09c1228f763721720c7762fc153ff73f08e25a68a698cbdc515a3a6552fdff
import VersoManual
import DTBook.Disclosure
import DTBook.Lang.SimpleMeta
import DTBook.Demo.Ch03
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "타입 안전성" =>
%%%
tag := "ch03"
file := "chapter-03"
number := false
%%%

:::chapterGuide
*이 장에서.* 정준형, 진행, 보존을 증명해 닫힌 잘 타입된 항이 막힌 항에 이르지 않음을 보이고, 논리 관계로 정규화를 증명한다.

*선수 지식.* 2장(함수, 동시 치환, 단순 타입 부여).

*이어지는 내용.* 4장은 통합 문법, 우주, 타입 안의 계산으로 2부를 연다.
:::

*Lean 4* · [DTBook.Demo.Ch03](lean/Ch03.html) (정준형·안전성·정규화) · [DTBook.Lang.SimpleMeta](lean/SimpleMeta.html) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [막힌 항](glossary/index.html#term-stuck-term)
  * `Stuck t`
  * 값도 아니고 한 걸음 더 진행할 수도 없는 오류 상태의 항
  * [§3.1](chapter-03/index.html#ch03-v2-s1)
*
  * [정준형](glossary/index.html#term-canonical-form)
  * `canonical_arr`
  * 닫힌 값의 타입이 강제하는 정준형(`Bool`은 리터럴 `lit`, `→`는 람다 `lam`)
  * [§3.3](chapter-03/index.html#ch03-v2-s3)
*
  * [진행](glossary/index.html#term-progress)
  * `Value t ∨ ∃ u, Step t u`
  * 닫힌 정타입 항은 이미 값이거나 다음 걸음이 존재함
  * [§3.4](chapter-03/index.html#ch03-v2-s4)
*
  * [보존](glossary/index.html#term-preservation)
  * `HasType Γ u A`
  * 정타입 항이 한 걸음 진행해도 같은 문맥에서 원래 타입을 유지함
  * [§3.5](chapter-03/index.html#ch03-v2-s5)
*
  * [타입 안전성](glossary/index.html#term-type-safety)
  * `¬ Stuck u`
  * 유한 실행 경로 `Steps t u` 전반에서 진행과 보존을 결합한 타입 안전성
  * [§3.6](chapter-03/index.html#ch03-v2-s6)
*
  * [논리 관계](glossary/index.html#term-logical-relation)
  * $`\mathrm{Good}_A(t)`
  * 약한 정규화를 증명하기 위해 타입에 대한 재귀로 정의한 술어 가족
  * [§3.8](chapter-03/index.html#ch03-v2-s8)
:::

타입이 있는 닫힌 호출도 실행 중에 막힐 수 있을까? 신호 반전기를 한 걸음 실행하면 새 식이 나온다. 진행과 보존으로 타입 안전성을 얻고, 선택 절에서는 타입이 있는 닫힌 항이 값에 도달할 수 있음을 보인다.

# 3.1 막힌 항
%%%
tag := "ch03-v2-s1"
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

*예 3.1.* 항 $`\mathsf{true}\,\mathsf{true}`는 막혔다. App-Fun과 App-Arg는 리터럴 $`\mathsf{true}`의 걸음을 요구하지만 리터럴에는 걸음이 없고, β는 추상화를 요구한다. 변수 $`\#0`도 막혔다. 변수를 다루는 규칙이 없기 때문이다.

코드는 생성자를 앞에 점을 붙여 쓴다. `Tm`이 올 자리에서 `.app f a`와 `.lit true`는 `Tm.app f a`와 `Tm.lit true`이고, `Step`의 증명이 올 자리에서 `.appArg`는 `Step.appArg`다. Lean은 그 자리가 기대하는 타입의 네임스페이스에서 이름을 찾으므로, 그 타입을 알 때만 이 표기를 쓸 수 있다. 모를 때는 1·2장처럼 전체 이름을 써야 한다.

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

`apply And.intro`는 논리곱을 두 목표로 나눈다. 첫째 증명의 둘째 목표에서 걸음 `h`는 `appFun`이거나 `appArg`일 수밖에 없고, 둘 다 리터럴의 걸음을 요구한다. `cases`는 `Step`의 어떤 생성자도 그런 걸음을 주지 않음을 찾아낸다.

1장은 적용되는 규칙이 없는 항에는 더 계산할 것이 없다고 말했다. 그 장의 리터럴과 조건식만 있는 언어에서는 걸음이 없는 항이 모두 리터럴이므로 맞는 말이다. 적용이 생기면 틀린 말이 된다. $`\mathsf{true}\,\mathsf{true}`에는 걸음이 없지만 결과가 아니라 오류다. 값으로 끝난 실행은 끝난 것이고, 막힌 항으로 끝난 실행은 잘못된 것이다. 타입은 두 번째 끝을 없애기 위해 있다.

타입 검사기는 프로그램을 실행하기 전에 한 번 살펴본다. 실행은 경로 $`t_0\to_v t_1\to_v\cdots`이고, 검사가 본 것은 $`t_0`뿐이다. 뒤의 항들은 아무도 검사하지 않았고 $`t_0`의 일부도 아니다. β가 변수 자리에 인자를 넣으므로 $`t_1`에는 $`t_0`에 없던 항이 들어 있을 수 있다. 그래서 질문이 둘이다. 검사를 통과했고 끝나지 않은 항에는 언제나 다음 걸음이 있는가? 그 다음 항도 검사를 다시 통과하는가? 앞의 것이 *진행*이고 뒤의 것이 *보존*이다. 진행(정리 3.2)은 이렇게 읽는다. 닫힌 항에 타입이 있으면 그 항은 값이거나 걸음이 있다. 보존(정리 3.3)은 이렇게 읽는다. 어떤 문맥에서 타입이 $`A`인 항이 한 걸음 가면, 결과도 같은 문맥에서 타입 $`A`를 갖는다. 타입이 유일하다는 말은 아니다. 시작 항에 이미 유도한 타입이 살아남는다는 뜻이다. 둘을 합친 것이 따름정리 3.4, *타입 안전성*이다. 닫히고 타입이 있는 항에서 유한 걸음으로 도달한 어느 항도 막히지 않는다. 보존에 따라 경로 위의 모든 항은 닫혀 있고 처음 항과 같은 타입이며, 진행에 따라 타입이 있는 닫힌 항은 막히지 않는다. 진행은 빈 문맥을 요구하고, 보존은 어떤 문맥에서도 성립한다.

:::figureDiagram "ch03-safety-chain"
유한 실행 경로 `t₀ →ᵥ t₁ →ᵥ … →ᵥ v`를 따라 맞물리는 진행과 보존, 논리 관계 `Good_A`를 통한 종료 보장, 그리고 1부 단순 타입의 표현력 경계.
:::

# 3.2 let으로 지역 정의 쓰기
%%%
tag := "ch03-v2-s2"
number := false
%%%

타입이 실행의 각 단계에서 어떻게 되는지 따라가려면, 한 계산의 결과를 다음 계산에서 쓰는 프로그램이 필요하다. 2장은 입력선 $`m=\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}`가 적용 안에 들어 있는 $`\mathsf{flip}\,m`을 실행했다. 프로그래머라면 $`m`을 계산해 그 답을 $`s`라 부르고 $`s`를 뒤집고 싶을 것이다. 이런 지역 이름에는 새 구성 요소가 필요하지 않다.

*약기 (let).* $`\mathsf{let}\ x=a\ \mathsf{in}\ t`는 $`(\lambda x.\,t)\,a`를 줄여 쓴 것이다. 항 타입의 생성자가 아니다. Lean에서는 함수 `letIn a t = .app (.lam t) a`이고, 묶인 변수 $`x`는 $`t`의 인덱스 $`\#0`이다.

*예 3.2.* $`\mathsf{flipLet}=\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s`라 하자. 몸은 $`\mathsf{flip}\,\#0`이다. 이미 아는 규칙 App-Arg와 β로 이 항을 실행하면서, 각 항 옆에 값이 아니라 타입을 적는다.

$$`\begin{aligned}\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s\ &\to_v\ \mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s&&\text{(App-Arg, If-False inside }m\text{)}\\&\to_v\ \mathsf{flip}\,\mathsf{true}&&(\beta)\\&\to_v\ \mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}&&(\beta)\\&\to_v\ \mathsf{false}&&(\textsf{If-True})\end{aligned}`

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

처음 두 항의 몸은 가정 아래에서 타입이 매겨지므로 닫힌 항 안에 열린 항이 들어 있는 셈이고, $`\mathsf{flip}`은 β 뒤에 사라진다. 전체의 타입은 그대로인데 유도의 모양은 걸음마다 바뀐다. 새 유도를 옛 유도에서 어떻게 만드는지는 3.5절에서 보인다.

약기의 실행 규칙은 App-Arg와 β에서, 타입 규칙은 Lam과 App에서 유도된다. 위의 계산은 앞의 것을 이미 썼다. 타입 규칙부터 보자. Lam은 $`\Gamma,x{:}A\vdash t:B`의 유도를 $`\Gamma\vdash\lambda x.\,t:A\to B`의 유도로 바꾸고, App은 그것을 $`\Gamma\vdash a:A`의 유도에 적용한다.

$$`\dfrac{\Gamma\vdash a:A\qquad\Gamma,x{:}A\vdash t:B}{\Gamma\vdash\mathsf{let}\ x=a\ \mathsf{in}\ t:B}\;\textsf{Let}`

Let은 이렇게 읽는다. (1) $`a`의 타입이 $`A`이고 (2) $`x`가 $`A`의 원소일 때 몸 $`t`의 타입이 $`B`이면, 전체의 타입은 $`B`다. 몸은 임의의 $`x`에 대해 한 번만 검사하므로, $`a`가 무엇으로 계산되든 그 결과를 넣을 수 있다.

실행에서는 $`\lambda x.\,t`가 값이므로 App-Fun은 적용되지 않고 인자가 먼저 계산된다. App-Arg와 β에서 유도 규칙 두 개가 나온다.

$$`\dfrac{a\to_v a'}{\mathsf{let}\ x=a\ \mathsf{in}\ t\ \to_v\ \mathsf{let}\ x=a'\ \mathsf{in}\ t}\;\textsf{Let-Arg}\qquad\dfrac{v\ \text{value}}{\mathsf{let}\ x=v\ \mathsf{in}\ t\ \to_v\ t[v/x]}\;\textsf{Let-}\beta`

유도한 규칙은 Lean에서 각각 한 줄이며, 유도를 생성자로 그대로 적은 것이다.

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

`letIn_typed`에서 `.lam ht`는 Lam이고 바깥의 `.app … ha`는 App이다. `Step.letArg`에서는 인자 `.lam`이 `Value (.lam t)`를 증명한다.

# 3.3 값의 모양
%%%
tag := "ch03-v2-s3"
number := false
%%%

진행의 증명은 값을 만났을 때 무엇을 할지 정해야 한다. 조건식의 조건이 값에 이르렀다면 그 값의 타입은 $`\mathsf{Bool}`이고, 적용의 함수가 값에 이르렀다면 그 값의 타입은 화살표다. 두 경우 모두 그런 타입을 가질 수 있는 값이 어떤 것인지 알아야 한다. 보조정리 1.2는 리터럴에 걸음이 없다고 말했다. 이 보조정리는 값의 모양을 그 타입에서 읽어 낸다.

*보조정리 3.1 (정준형).* $`v`를 닫힌 값이라 하자. (1) $`\vdash v:\mathsf{Bool}`이면 $`v`는 $`\mathsf{true}`이거나 $`\mathsf{false}`다. (2) $`\vdash v:A\to B`이면 어떤 $`b`에 대해 $`v=\lambda x.\,b`다.

*증명.* 값은 리터럴이거나 추상화다. 리터럴에 타입을 매기는 규칙은 Lit뿐이고 그 타입은 $`\mathsf{Bool}`이다. 추상화에 타입을 매기는 규칙은 Lam뿐이고 그 타입은 화살표다. (1)에서는 리터럴이 리터럴이고, 추상화는 타입이 $`\mathsf{Bool}`일 수 없다. (2)에서는 리터럴이 화살표 타입일 수 없고, 추상화가 추상화다. $`\square`

이 증명은 항의 모양마다 타입 규칙이 정확히 하나라는 사실을 쓰는데, 2부에서는 이 사실이 사라진다. 어떤 유도의 끝에도 올 수 있는 변환 규칙이 생기고, 그 언어의 정준형 보조정리에는 먼저 역전 보조정리가 필요하다(5장 5.8절). 증명은 문맥이 비어 있다는 사실을 쓰지 않으며, 3.6절의 Lean 진술도 모든 문맥에서 성립한다. 닫혀 있다는 조건이 필요한 곳은 진행이다. 변수에는 타입이 있지만 값이 아니기 때문이다.

# 3.4 진행
%%%
tag := "ch03-v2-s4"
number := false
%%%

정리를 증명하기 전에 이 정리들이 무엇을 지키는지 보자. 조건식 규칙 If를 이렇게 단순화하고 싶어질 수 있다. 가지는 하나만 실행되고 결과의 타입은 참 가지가 이미 알려 주니, 거짓 가지에는 아무 타입이든 있으면 된다는 것이다.

$$`\dfrac{\Gamma\vdash c:\mathsf{Bool}\quad\Gamma\vdash t:A\quad\Gamma\vdash e:B}{\Gamma\vdash\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e:A}\;\textsf{If-Type-Then}`

새 규칙은 두 가지의 타입이 같을 때마다 If와 일치하므로 1부의 유도는 모두 여전히 유도다. 동반 파일 `DTBook/Demo/Ch03.lean`은 이 규칙 하나만 바꾼 `HasType`의 사본 `HasThen`을 정의하고, `HasType`의 각 유도를 `HasThen`의 유도로 옮기는 `ofHasType`을 증명한다.

```lean
namespace Mistaken

example (hc : HasThen Γ c .bool) (ht : HasThen Γ t A)
    (he : HasThen Γ e B) :
    HasThen Γ (.ite c t e) A :=
  HasThen.ite hc ht he
```

*예 3.3.* $`g=(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}`라 하자. If-Type-Then에 따라 조건식의 타입은 참 가지 $`\mathsf{flip}`의 타입 $`\mathsf{Bool}\to\mathsf{Bool}`이고, $`\mathsf{true}:\mathsf{Bool}`이므로 App이 $`g:\mathsf{Bool}`을 준다. $`g`를 실행하면 함수 자리에서 거짓 가지가 선택된다.

$$`(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}\ \to_v\ \mathsf{true}\,\mathsf{true}`

결과는 예 3.1에 따라 막혔다. 첫 걸음에서 이미 유도가 약속한 타입을 잃었다. 조건식의 타입은 $`\mathsf{Bool}\to\mathsf{Bool}`였는데 결과 $`\mathsf{true}`에는 그런 타입이 없다. $`g` 자신은 걸음이 있으므로 진행의 반례가 아니다. 이 잘못된 규칙은 보존을 먼저 깨뜨리고, 경로 끝의 막힌 항은 그 피해다. 타입 부여, 경로, 잃어버린 타입을 Lean이 확인한다.

```lean
def g : Tm :=
  .app (.ite (.lit false) flipBit (.lit true)) (.lit true)

theorem g_typed : HasThen [] g .bool :=
  .app (.ite .lit (ofHasType flipBit_typed) .lit) .lit

theorem g_runs :
    Steps g (.app (.lit true) (.lit true)) :=
  .head (.appFun .iteFalse) .refl

theorem conditional_loses_its_type :
    HasThen [] (.ite (.lit false) flipBit (.lit true))
        (.arr .bool .bool) ∧
      Step (.ite (.lit false) flipBit (.lit true))
        (.lit true) ∧
      ¬ HasThen [] (.lit true) (.arr .bool .bool) :=
  ⟨.ite .lit (ofHasType flipBit_typed) .lit, .iteFalse,
    fun h => nomatch h⟩

end Mistaken
```

`Steps g u`는 `g`에서 `u`까지의 유한 실행이며 3.6절에서 정의한다. 잘못된 규칙은 옳은 유도를 모두 유지하면서 새 유도를 더하고, 새 유도가 틀리는 것은 가지의 타입이 다른 프로그램뿐이다. If는 이런 프로그램을 막는다. 어느 가지가 실행되든 결과는 유도가 약속한 타입을 갖는다.

*정리 3.2 (진행).* $`\vdash t:A`이면 $`t`는 값이거나, 어떤 $`u`에 대해 $`t\to_v u`다.

*증명 전략.* 닫힌 타이핑 유도 $`\vdash t : A`에 대해 귀납한다(Lean에서는 `induction`이 빈 문맥 인덱스를 잃지 않도록 임의의 $`\Gamma`와 등식 $`h_\Gamma : \Gamma = [\,]`로 일반화한다). 열린 변수는 $`\Gamma = [\,]`에서 모순으로 사라지고 값(`Lit`, `Lam`)은 즉시 끝나며, 제거 형태(`If`, `App`)는 부분 항의 귀납가정을 합동 걸음과 정준형 값(보조정리 3.1) 두 갈래로 나눈다.

*증명.* $`\vdash t:A`의 유도를 따라 귀납한다. Lam을 뺀 모든 규칙은 전제가 결론과 같은 문맥에 있으므로 귀납가정도 다시 빈 문맥의 항을 다룬다. Lam에는 귀납가정이 필요 없다. 추상화는 값이기 때문이다.

*경우 Var.* 전제 $`(\#i:A)\in[\,]`은 빈 문맥에 가정이 있다는 주장이므로 거짓이다. 이 경우는 일어나지 않는다.

*경우 Lit과 Lam.* 리터럴과 추상화는 값이다.

*경우 If.* 항은 $`\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e`이고 $`\vdash c:\mathsf{Bool}`이다. $`c`의 귀납가정에 따라 $`c\to_v c'`이면 If-Cond로 조건식이 한 걸음 가고, 아니면 $`c`가 값이다. 뒤의 경우 $`c`의 타입이 $`\mathsf{Bool}`이므로 보조정리 3.1에 따라 그 값은 $`\mathsf{true}`이거나 $`\mathsf{false}`이고, If-True나 If-False로 조건식이 한 걸음 간다.

*경우 App.* 항은 $`f\,a`이고 $`\vdash f:A\to B`, $`\vdash a:A`이다. $`f`의 귀납가정에 따라 $`f\to_v f'`이면 App-Fun으로 적용이 한 걸음 가고, 아니면 $`f`가 값이다. 그 다음 $`a`의 귀납가정을 쓴다. $`a\to_v a'`이면 App-Arg로 적용이 한 걸음 가고, 아니면 $`a`도 값이다. 이제 $`f`는 화살표 타입의 닫힌 값이므로 보조정리 3.1에 따라 추상화 $`\lambda x.\,b`이고, β로 적용이 한 걸음 간다. $`\square`

규칙의 순서가 곧 경우 분석의 순서다. 부분 항이 한 걸음 가면 그 걸음을 전체 항으로 올리는 합동 규칙을 쓰고, 부분 항이 값이면 보조정리 3.1로 모양을 확인한 뒤 계산 규칙을 고른다.

# 3.5 보존
%%%
tag := "ch03-v2-s5"
number := false
%%%

*정리 3.3 (보존).* $`\Gamma\vdash t:A`이고 $`t\to_v u`이면 $`\Gamma\vdash u:A`다.

*증명 전략.* $`\Gamma`와 $`A`를 임의로 열어 둔 채 걸음 유도 $`t \to_v u`에 대해 귀납한다. 단순 타이핑은 구문 지향적(항 생성자마다 타이핑 규칙이 하나씩 대응)이므로 각 걸음 규칙마다 역전할 타이핑 전제가 유일하게 정해지며, $`\beta` 경우에서 한 변수 치환 정리(`HasType.inst`, 정리 2.3)를 호출한다.

*증명.* 모든 $`\Gamma`와 $`A`를 두고 $`t\to_v u`의 유도를 따라 귀납한다. 각 경우에서 $`t`의 타입 유도를 역전한다. 항의 모양마다 타입 규칙이 하나이므로, $`t`의 모양이 유도의 마지막 규칙을 정한다.

*경우 If-True와 If-False.* $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,t\,\mathsf{else}\,e:A`의 유도는 If로 끝나므로 결과가 되는 $`\Gamma\vdash t:A`를 담고 있다. If-False에서는 $`e`에 대한 전제를 쓴다.

*경우 If-Cond.* 유도에는 $`\Gamma\vdash c:\mathsf{Bool}`이 있다. $`c\to_v c'`의 귀납가정이 $`\Gamma\vdash c':\mathsf{Bool}`을 주고, 가지는 그대로 둔 채 If가 유도를 다시 만든다.

*경우 App-Fun과 App-Arg.* 같다. 유도는 App으로 끝나고, 귀납가정은 걸음을 간 부분의 타입을 지키며, App이 유도를 다시 만든다.

*경우 β.* 항은 $`(\lambda x.\,b)\,v`이고 결과는 $`b[v/x]`다. 유도는 App으로 끝나며 $`\Gamma\vdash\lambda x.\,b:A'\to A`와 $`\Gamma\vdash v:A'`를 담는다. 앞의 것은 Lam으로 끝나므로 $`\Gamma,x{:}A'\vdash b:A`다. 정리 2.3의 한 변수 형태 `HasType.inst`가 $`\Gamma\vdash b[v/x]:A`를 준다. $`\square`

β만이 귀납가정 이상이 필요한 경우다. 몸의 유도는 타입이 $`A'`인 변수 $`x`에 대한 것인데 결과에서는 그 자리에 인자가 들어가므로, 모자란 것은 치환에 관한 정리다. 증명은 $`v`가 값이라는 사실을 쓰지 않았다. 그 조건은 타입이 아니라 실행에 속한다. 여기서는 걸음을 따라 귀납하는데, TAPL(§8.3)은 타입 유도를 따라 귀납한다. 어느 역전이 필요한지는 걸음이 정해 준다.

*예 3.4.* 보존은 예 3.2의 각 항에 $`\mathsf{Bool}`의 유도가 있음을 약속하고, 새 유도를 이전 유도에서 만드는 방법도 알려 준다. $`D_\mathsf{flip}`을 2장의 $`\Gamma\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}` 유도라 하자. 이 유도는 어떤 문맥에서도 유효하다. 첫 항의 유도는 다음과 같다.

$$`\dfrac{\dfrac{\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash m:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

첫 걸음 Let-Arg는 경우 App-Arg다. 귀납가정이 $`m`의 유도를 $`\mathsf{true}`의 유도, 곧 Lit로 바꾼다.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

둘째 걸음 Let-β는 경우 β이고, 새 유도는 옛 유도의 부분 트리가 아니다. 정리 2.3이 $`s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}`의 유도에서 잎 Var를 $`\vdash\mathsf{true}:\mathsf{Bool}`의 유도로 바꾼다.

$$`\dfrac{D_\mathsf{flip}\qquad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}}{\vdash\mathsf{flip}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{App}`

셋째 걸음은 다시 β다. 마지막 유도를 역전하면 $`x{:}\mathsf{Bool}\vdash\mathsf{if}\,x\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}`의 유도가 드러나고, 정리 2.3을 $`x\mapsto\mathsf{true}`로 적용하면 $`x`의 잎이 Lit로 바뀐다. 마지막 걸음 If-True는 참 가지의 전제를 가져온다.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}`

유도는 다섯 개이고 타입은 하나다. 각 유도는 증명의 경우 하나로 앞의 유도에서 나왔다.

# 3.6 Lean: 논리합·존재의 제거와 실행 경로
%%%
tag := "ch03-v2-s6"
number := false
%%%

진행은 $`t`가 값이거나 걸음이 있다고 결론짓는데, 걸음이 있다는 것은 그 걸음으로 도달하는 항이 존재한다는 뜻이다. 두 연결사가 `∨`와 `∃`다. 2장은 `⟨_, _⟩`로 `∧`와 `∃`의 증거를 만들었다. 이 절은 그런 증거를 분해하는 법과 `∨`의 증거를 만드는 법을 가르치고, 3.3–3.5절의 정리를 증명한다. 증명에 아직 없는 정의가 하나 필요한데, 유한 실행 $`t\to_v^{*}u`다.

공유 모듈은 유한 실행을 `Step`의 반사 추이 폐포를 직접 써서 귀납 술어로 정의한다. 선언은 다음과 같다.

```
inductive Steps : Tm → Tm → Prop where
  | refl : Steps a a
  | head : Step a b → Steps b c → Steps a c
```

생성자를 다시 진술하는 예 두 개를 보자.

```lean
example : Steps a a := .refl

example (s : Step a b) (rest : Steps b c) :
    Steps a c :=
  .head s rest
```

모든 항은 0걸음에 자기 자신에 도달하고, $`a`가 $`b`로 한 걸음 가고 $`b`가 $`c`에 도달하면 $`a`가 $`c`에 도달한다. 폐포를 직접 정의하면 경로를 다루는 증명이 생성자마다 경우 하나씩인 귀납이 되고, `head`에서 걸음이 앞에 오므로 귀납이 첫 걸음을 떼어 낸다. 이는 보존이 필요로 하는 순서다. Lean 핵심 라이브러리에는 이런 폐포가 없다. Mathlib의 `Relation.ReflTransGen`이 같은 생각이지만 이 책은 Mathlib을 가져오지 않는다. 두 경로를 이어 붙이는 보조정리는 동반 파일의 `Steps.trans`다.

논리합의 증거는 왼쪽을 증명하는 `h`로 만든 `Or.inl h`이거나 오른쪽을 증명하는 `Or.inr h`다. 증거는 경우 나누기로 *제거*한다. `rcases h with p | q`는 `h : P ∨ Q`를 두 목표로 나누고, 하나에는 `p : P`가, 다른 하나에는 `q : Q`가 있다. 패턴 `⟨u, s⟩`는 `h : ∃ u, Step t u`를 증인 `u`와 증거 `s : Step t u`로 나누며, `rcases ih with v | ⟨u, s⟩`처럼 패턴은 중첩할 수 있다. `obtain pattern := proof`는 증명 항에 쓰는 `rcases`다. `obtain ⟨b, rfl⟩ := canonical_bool v hc`에서 증명은 `∃ b, v = .lit b`이고, `rfl`은 이 등식을 모든 곳에 *대입*해서 `v`가 `.lit b`로 바뀌어 사라지게 한다. 등식의 한쪽은 변수여야 하며, 양쪽 모두 변수가 아니면 `rcases`가 오류를 낸다.

정준형에는 귀납이 필요 없다. 값은 리터럴이거나 추상화이고, 불가능한 조합에서는 맞는 생성자가 타입 유도에 없으며 `cases h`가 이를 찾아낸다. 화살표 타입의 경우인 `canonical_arr`는 역할만 바꾼 같은 증명이며 동반 파일에 있다.

```lean
theorem canonical_bool (hv : Value v)
    (h : HasType Γ v .bool) : ∃ b, v = .lit b := by
  cases hv with
  | lit => exact ⟨_, rfl⟩
  | lam => cases h
```

진행에는 Hitchhiker's Guide 6.7절의 요령이 필요하다. `h : HasType [] t A`에 `induction h`를 쓰면 실패한다. `[]`는 `HasType`의 인자인데 변수가 아니기 때문이다. 그래서 임의의 `Γ`와 가정 `hΓ : Γ = []`을 두고 진술을 증명하고, `[]`일 때의 정리는 `rfl`로 얻는다. `hΓ`가 `Γ`를 언급하므로 귀납은 이를 모든 경우로 가져오고, 그래서 각 귀납가정은 `Γ = [] → …`로 읽힌다. 패턴 `@ite Γ c t A e hc _ _ ihc _ _`는 암시적 인자 `Γ c t A e`, 전제 셋, 그리고 귀납 전술이 더하는 귀납가정에 이름을 붙이며, `ihc`가 조건의 귀납가정이다.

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

여기서 ✝는 Lean이 만든 이름으로, 증명에서 언급할 수 없음을 뜻한다. `subst_vars`는 한쪽이 변수인 가정 `x = e`나 `e = x`가 같다고 하는 변수를 모두 그 식으로 바꾸고 가정을 지우는데, 여기서는 `Γ✝`를 `[]`로 바꾼다. 변수가 아닌 두 식 사이의 등식, 예를 들어 `[] = A :: Γ`는 대입할 수 없고, 그런 등식은 `cases`나 `simp at`이 대신 닫는다. 그 뒤의 상태는 다음과 같다.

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

`cases b`는 이것을 `iteTrue`를 쓰는 `true`와 `iteFalse`를 쓰는 `false`로 나눈다. `⟨_, .iteFalse⟩`에서 밑줄은 증인이며, Lean이 걸음에서 읽어 낸다.

보존은 걸음을 따라 하는 귀납이다. 타입 `A`는 일반화해야 한다. 귀납가정을 전체의 타입이 아니라 부분의 타입(조건에서는 `Bool`)에서 쓰기 때문이다. 각 경우는 `cases h with | ite hc ht he => …`로 타입 유도를 역전하면서 그 전제에 이름을 붙인다.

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
v✝ b✝ : Tm
a✝ : Value v✝
h : HasType Γ (b✝.lam.app v✝) A
⊢ HasType Γ (inst b✝ v✝) A
```

`rename_i v b hv`는 문맥의 이름 없는 가정 중 마지막 세 개에 나타나는 순서대로 이름을 준다. 곧 `v✝`, `b✝`, `a✝`다.

```
v b : Tm
hv : Value v
h : HasType Γ (b.lam.app v) A
⊢ HasType Γ (inst b v) A
```

세는 것이 중요하다. `rename_i b v`라고 쓰면 `b✝`와 증거 `a✝`에 이름이 붙고 `v✝`는 이름 없이 남는다. 역전하면 `ha : HasType Γ v A'`와 `hb : HasType (A' :: Γ) b A`를 얻고, `ha.inst hb`가 정리 2.3, 곧 `HasType.inst`이며 증명은 `Lang/SimpleMeta.lean`에 있다.

경로를 따라가는 보존은 `Steps`를 따라 하는 귀납이고, 정의의 두 경우를 각각 다룬다. `head`에서는 걸음 `s`가 먼저 오고 `ih`는 경로의 나머지를 다룬다.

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

각 `.head`는 손 계산의 한 줄이며, Lean이 대입을 스스로 계산한다. 첫째 `example`은 경로 끝의 타입을 시작의 타입에서 얻고, 둘째는 한 걸음에서 같은 일을 한다.

안전성에는 도구가 둘 더 필요하다. `simp [Stuck] at hstuck`는 목표 대신 가정을 다시 쓰면서 `Stuck`을 펼친다. 결과가 `False`이면 목표가 닫히고, 아무것도 바뀌지 않으면 오류가 난다.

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

가정은 `hstuck : ¬Value u ∧ ∀ (u_1 : Tm), ¬Step u u_1`이 되고, `hnv`는 값을 반박하며 `hns`는 걸음을 반박한다. 더 짧은 증명은 가정을 정리하는 일을 `simp_all`에 맡긴다. `rcases` 뒤에는 목표가 둘이고 둘 다 `False`다.

```
hstuck : Stuck u
hv : Value u
⊢ False
```

```
hstuck : Stuck u
w : Tm
st : Step u w
⊢ False
```

`simp_all [Stuck]`는 모든 가정과 목표를 서로의 도움을 받아 단순화하고, 받은 정의를 펼친다. 첫째 목표에서는 `hv`가 `Stuck u`의 `Value u`를 `True`로 바꾸어 가정이 거짓이 된다. 둘째 목표에서는 걸음 `st`가 `hns`와 모순된다. 결합자 `tac₁ <;> tac₂`는 `tac₁`이 남긴 모든 목표에 `tac₂`를 적용하므로, 호출 하나로 둘 다 닫는다.

```lean -keep
example (hs : Steps t u) (h : HasType [] t A) :
    ¬ Stuck u := by
  intro hstuck
  rcases progress (reachableType hs h) with
    hv | ⟨w, st⟩ <;> simp_all [Stuck]
```

`simp_all`이 실패하면 어느 가정이 문제인지 메시지가 알려 주지 않으므로 위의 긴 형태를 정리로 둔다.

동반 파일과 해답은 `refine`도 쓴다. 전술 `refine ⟨e₁, ?_⟩`는 빈칸 `?_`가 있는 항을 준다. Lean은 주어진 부분을 검사하고, 빈칸마다 새 목표를 차례로 돌려준다. 그래서 `refine ⟨?_, ?_⟩`는 목표 `P ∧ Q`를 두 목표 `P`와 `Q`로 나눈다.

# 3.7 안전성과 그 한계
%%%
tag := "ch03-v2-s7"
number := false
%%%

*따름정리 3.4 (타입 안전성).* $`\vdash t:A`이고 $`t\to_v^{*}u`이면 $`u`는 막히지 않았다. 그 항은 값이거나 걸음이 있다.

*증명.* 경로를 따라 귀납하면 $`\vdash u:A`를 얻는다. 빈 경로는 유도를 그대로 두고, 걸음으로 시작하는 경로는 먼저 정리 3.3을 적용한다. 그 $`u`에 정리 3.2를 적용한다. $`\square`

Lean 판본은 3.6절의 `safety`이며 “값이거나 걸음이 있다” 대신 `¬ Stuck u`를 쓴다. Hitchhiker's Guide 9.6절은 WHILE에서 상태가 끝 상태인 것은 실행할 문장이 `skip`인 경우에만, 그리고 그 경우에는 언제나임을 확인해 빠진 규칙이 없음을 보인다. 여기서는 진행의 각 경우가 규칙을 찾았다는 것이 같은 확신을 준다.

이 따름정리는 유한 걸음으로 도달한 항이 막히지 않는다는 것만 말하며, 경로가 끝난다고는 말하지 않는다. 이 장의 조각에서는 경로가 실제로 끝나고 3.8절이 이를 보이지만 별개의 정리다. 일반 재귀가 있는 언어(TAPL §11.11)에서는 타입 안전성이 살아남고 종료는 사라진다. 잘 실행되는 프로그램이 모두 타입을 갖는다는 말도 아니다. $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}`은 $`\mathsf{true}`로 실행되지만 타입이 없다. If가 두 가지에 같은 타입을 요구하기 때문이다.

이 요구에는 대가가 있고, 그 대가가 2부를 연다. 신호 판독기에는 두 모드가 있다. 즉시 모드에서는 불 값 $`\mathsf{true}`를, 질의 모드에서는 함수 $`\mathsf{flip}`을 돌려준다. 모드 $`b`로 응답을 고르는 함수는 $`\lambda b.\,\mathsf{if}\,b\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}`일 것이다. 1부는 이 함수에 어떤 타입도 줄 수 없다.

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

Lam과 If에 `cases`를 쓰면 전제는 `ht : HasType _ (.lit true) B`와 `he : HasType _ flipBit B`가 된다. 첫째가 `B`를 `.bool`로 못 박고, 그러면 `he`는 추상화 `flipBit`에 타입 `.bool`을 준다. 이런 유도의 생성자는 없으므로 `cases he`가 끝난다. 판독기 자체가 위험한 것은 아니고 타입이 없을 뿐이다. 같은 타입이라는 요구를 버리면 어떻게 되는지는 3.4절이 보여 준다. If-Type-Then에서는 판독기의 타입이 $`\mathsf{Bool}\to\mathsf{Bool}`이고, 호출 $`\mathsf{if}\,(\mathsf{reader}\ \mathsf{false})\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{false}`의 타입은 $`\mathsf{Bool}`인데도, 두 걸음 뒤에는 $`\mathsf{if}\,\mathsf{flip}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{false}`가 된다. 이 항의 조건은 추상화다.

```lean
namespace Mistaken

def readerTm : Tm :=
  .lam (.ite (.var 0) (.lit true) flipBit)

def callerTm : Tm :=
  .ite (.app readerTm (.lit false)) (.lit true) (.lit false)

theorem callerTm_typed : HasThen [] callerTm .bool :=
  .ite (.app (.lam (.ite (.var .here) .lit
    (ofHasType flipBit_typed))) .lit) .lit .lit

theorem callerTm_runs : Steps callerTm
    (.ite flipBit (.lit true) (.lit false)) :=
  .head (.iteCond (.beta .lit))
    (.head (.iteCond .iteFalse) .refl)

theorem callerTm_stuck :
    Stuck (.ite flipBit (.lit true) (.lit false)) := by
  apply And.intro
  · intro h
    cases h
  · intro u h
    cases h with
    | iteCond h => cases h

end Mistaken
```

그러니 같은 타입이라는 요구를 그냥 버릴 수는 없다. 필요한 것은 $`b`에 의존하는 응답의 타입이다. 그러면 참 가지는 $`\mathsf{Bool}`에 대해, 거짓 가지는 $`\mathsf{Bool}\to\mathsf{Bool}`에 대해 검사한다. 2부가 이 타입을 만든다.

*변수는 막혔고, 문맥이 이를 가른다.* 문맥 $`[\mathsf{Bool}]`에서 변수 $`\#0`의 타입은 $`\mathsf{Bool}`이며, `var_stuck`에 따라 값도 아니고 걸음도 없다. 정리 3.2가 빈 문맥을 요구하는 이유다. 보존에는 이런 조건이 없다.

```lean
example : HasType [.bool] (.var 0) .bool := .var .here
```

*추상화는 몸에 걸음이 남아 있어도 값이다.* 추상화 $`\lambda x.\,m`의 몸 $`m`에는 걸음이 있다. 값 호출에서 이 추상화는 값이고 자기 걸음은 없다. 적용되지 않은 몸을 실행하는 규칙이 없기 때문이다.

```lean
example : Value (.lam m) ∧ ∃ u, Step m u :=
  ⟨.lam, _, .iteFalse⟩
```

그래서 실행은 아직 계산할 식이 남아 있는 값에서 끝날 수 있다. 몸은 추상화가 적용될 때에야 드러난다.

*이 정리는 이 조각에 대한 것이다.* 안전성은 1부의 타입, 항, 걸음 규칙에서만 증명했다. 2부에서는 항의 타입이 다른 항을 언급할 수 있고 걸음이 타입을 바꿀 수 있어서, 보존을 증명하려면 이 장이 쓰지 않은 변환의 성질이 필요하다. 무엇이 모자란지는 5장 5.10절에 있다.

# 3.8 더 나아가기(선택): 논리 관계에 의한 정규화
%%%
tag := "ch03-v2-s8"
number := false
%%%

안전성은 한 가능성을 열어 둔다. 닫히고 타입이 있는 항이 영원히 걸음을 가면서 막히지도 끝나지도 않을 수 있다. 타입 없는 구문에서는 실제로 그렇다. $`\Omega=(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)`는 β로 자기 자신이 되는데, 타입이 없다. 유도하려면 $`A=A\to B`인 타입 $`A`가 있어야 하기 때문이다. 이 절은 닫히고 타입이 있는 항이 모두 값에 도달함을 증명한다. 이것이 *약한 정규화*이며 타입 안전성과 다른 정리다. Mimram의 _Program = Proof_ [§4.2.5 “Weak normalization”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193)(193쪽)이 TAPL 12장을 바탕으로 값 호출에서 이를 증명한다. 아래의 관계는 그 관계를 $`\mathsf{Bool}`과 값 인자에 맞춰 바꾼 것이다. 타입은 관계에 들어가지 않고 기본 정리의 가정이 된다.

*정의 3.5 (멈춤).* 어떤 값 $`v`에 대해 $`t\to_v^{*}v`이면 항 $`t`는 *멈춘다*.

자연스러운 시도는 타입 유도를 따라 귀납하면서 성질을 “문맥이 비어 있으면 $`t`는 멈춘다”로 두는 것이다. 빈 문맥이라는 조건이 필요하다. $`\#0`은 문맥 $`[\mathsf{Bool}]`에서 타입이 $`\mathsf{Bool}`이지만 멈추지 않는다. 귀납은 리터럴, 추상화(값은 빈 경로로 멈춘다), 조건식(조건이 멈추고, 그 값이 도달한 타입은 경로를 따른 보존에서, 모양은 보조정리 3.1에서 얻은 뒤 가지가 이어진다)에서는 통한다. App에서 실패한다. 귀납가정은 $`f`가 값 $`\lambda x.\,b`에 도달하고 $`a`가 값 $`v`에 도달한다고 말한다. 그러면 $`f\,a\to_v^{*}(\lambda x.\,b)\,v\to_v b[v/x]`인데, $`b[v/x]`에 관해서는 아무것도 알 수 없다. $`f\,a`의 부분 항이 아니고, “멈춘다”는 함수 값이 있다는 말이지 그 함수를 적용해도 멈춘다는 말이 아니기 때문이다. 처방은 정의에 빠진 정보를 담은 성질이다. 이 성질은 *타입*을 따르는 재귀로 정의하며, 화살표 타입에서는 함수를 적용했을 때 무슨 일이 일어나는지를 말한다. 타입으로 색인된 이런 술어의 가족을 *논리 관계*라 한다.

*정의 3.6 (좋은 항).* 항의 술어 $`\mathrm{Good}_A`를 타입 $`A`를 따르는 재귀로 정의한다.

$$`\begin{aligned}\mathrm{Good}_{\mathsf{Bool}}(t)&\iff t\to_v^{*}b\ \text{for some literal}\ b\\\mathrm{Good}_{A\to B}(t)&\iff t\ \text{halts, and}\ \mathrm{Good}_B(t\,a)\ \text{for every value}\ a\ \text{with}\ \mathrm{Good}_A(a).\end{aligned}`

재귀는 항이 아니라 타입을 따른다. 둘째 절의 항 $`t\,a`는 $`t`보다 크지만 그 술어는 $`\mathrm{Good}_B`이고 $`B`는 $`A\to B`보다 작다. 화살표 절은 좋은 *값*만 양화한다. 값 호출에서는 인자가 값에 도달한 뒤에야 쓰이기 때문이다. 동반 파일이 `Halts`와 `Good`을 정의하며, 위의 절들이 그 정의와 정의적으로 같음을 Lean이 확인한다.

:::annotatedFormula
값 호출 논리 관계 $`\mathrm{Good}_{A \to B}(t)`의 구조 해부

$$`\mathrm{Good}_{A \to B}(t) \;\iff\; \underbrace{\mathrm{Halts}\ t}_{\text{1. operator halts}} \;\land\; \forall a,\; \underbrace{\mathrm{Value}\ a \land \mathrm{Good}_A(a)}_{\text{2. hereditary value input}} \;\longrightarrow\; \underbrace{\mathrm{Good}_B(t\,a)}_{\text{3. smaller return type } B}`

* *1. 멈춤 기저 조건:* 함수 항 $`t` 자신이 먼저 값에 도달함을 보장한다(화살표 타입에서 보조정리 3.7이 즉시 사용한다).
* *2. 유전적 값 입력:* 값 호출 $`\beta`에 맞추어 이미 $`\mathrm{Good}_A(a)`를 만족하는 값 $`a`만을 시험 입력으로 받는다.
* *3. 정초적인 타입 재귀:* 항 $`t\,a`는 $`t`보다 커지지만 공역 $`B`가 $`A \to B`보다 구조적으로 작으므로 연료 없이도 Lean에서 정초 재귀가 성립한다.
:::

```lean
example : Halts t ↔ ∃ v, Steps t v ∧ Value v := Iff.rfl

example : Good .bool t ↔ ∃ b, Steps t (.lit b) := Iff.rfl

example : Good (.arr A B) t ↔ Halts t ∧
    ∀ a, Value a → Good A a → Good B (.app t a) :=
  Iff.rfl
```

*보조정리 3.7 (좋은 항은 멈춘다).* $`\mathrm{Good}_A(t)`이면 $`t`는 멈춘다. *증명.* $`A`로 경우를 나눈다. $`\mathsf{Bool}`에서는 리터럴이 값이다. 화살표 타입에서는 멈춤이 첫째 성분이다. $`\square`

*보조정리 3.8 (경로를 따른 닫힘).* (1) $`t\to_v^{*}u`이고 $`\mathrm{Good}_A(u)`이면 $`\mathrm{Good}_A(t)`다. (2) $`\mathrm{Good}_A(t)`이고 $`t\to_v^{*}u`이면 $`\mathrm{Good}_A(u)`다.

*증명.* (1) $`A`를 따라 귀납한다. $`\mathsf{Bool}`에서는 $`u`의 경로 앞에 이 경로를 붙인다. 화살표 타입에서는 같은 방법으로 $`t`가 멈춘다는 것을 보이고, 좋은 값 $`a`는 App-Fun이 경로를 $`t\,a\to_v^{*}u\,a`로 올려 주며 $`B`의 귀납가정이 $`\mathrm{Good}_B(u\,a)`를 되돌린다. (2) 한 걸음 $`t\to_v u`를 잡고 경로를 따라 귀납한다. 값 $`v`에 대해 $`t\to_v^{*}v`이면 $`t`는 걸음이 있으므로 값이 아니고, 따라서 경로에 첫 걸음이 있으며 정리 2.4(결정성)에 따라 그 걸음은 $`u`로 간다. 그러므로 $`u\to_v^{*}v`다. 나머지는 (1)과 같다. $`\square`

방향 (2)에서 정리 2.4가 쓰인다. 동반 파일은 결정성을 비공개로 다시 증명한다. 1부의 데모 파일은 공유 언어만 가져오기 때문이다.

*정리 3.9 (기본 정리).* $`\Gamma\vdash t:A`이고, 치환 $`\sigma`가 모든 가정 $`(\#i:B)\in\Gamma`에 대해 $`\mathrm{Good}_B(\sigma(i))`를 만족하면 $`\mathrm{Good}_A(t[\sigma])`다.

*증명 전략.* 최종 목표(따름정리 3.10)는 닫힌 항 $`\vdash t : A`에 대한 것이지만, `Lam` 규칙은 나중에 임의의 좋은 값 $`a`를 건네받을 열린 몸을 문맥 $`A :: \Gamma`에서 다루어야 한다. 따라서 $`\Gamma`의 모든 변수를 `Good` 값으로 보내는 모든 닫는 치환 $`\sigma`에 대해 열린 명제를 동시에 증명하고, 경로의 역방향·순방향 닫힘(보조정리 3.8)으로 적용을 연결한다.

*증명.* 모든 $`\sigma`를 두고 유도를 따라 귀납한다. 경우 Lam에서 치환이 바뀌기 때문이다.

*경우 Var.* $`t[\sigma]=\sigma(i)`는 $`\sigma`의 가정에 따라 좋다.

*경우 Lit.* 리터럴은 자기 자신에 도달한다.

*경우 If.* 조건 $`c[\sigma]`가 리터럴 $`b`에 도달하면 If-Cond가 그 경로를 조건식으로 올리고, If-True나 If-False가 $`b`가 고르는 가지로 한 걸음 더 간다. 그 가지는 귀납가정에 따라 좋고, 보조정리 3.8 (1)이 좋음을 경로를 따라 되돌린다.

*경우 Lam.* $`(\lambda x.\,b)[\sigma]=\lambda x.\,b[\sigma^{\uparrow}]`는 값이므로 멈춘다. 좋은 값 $`a`에 대해 β는 $`(\lambda x.\,b[\sigma^{\uparrow}])\,a\to_v b[\sigma^{\uparrow}][a/x]=b[a\cdot\sigma]`를 준다. 여기서 $`a\cdot\sigma`는 $`\#0`을 $`a`로, $`\#(i+1)`을 $`\sigma(i)`로 보낸다. 인덱스 $`0`에서는 양변이 $`a`를 주고, 인덱스 $`i+1`에서는 왼쪽이 $`\sigma(i)`를 올리고 한 변수 치환이 다시 내린다. 치환 $`a\cdot\sigma`는 문맥 $`A,\Gamma`의 가정을 만족하므로 몸의 귀납가정이 $`\mathrm{Good}_B(b[a\cdot\sigma])`를 주고, 보조정리 3.8 (1)이 적용에서도 이를 준다.

*경우 App.* 귀납가정에 따라 $`f[\sigma]`는 $`A\to B`에서 좋고 $`a[\sigma]`는 $`A`에서 좋다. 보조정리 3.7에 따라 함수는 값 $`g`에 도달하고 인자는 값 $`v`에 도달하며, 보조정리 3.8 (2)에 따라 둘 다 좋다. 화살표 절을 $`g`와 $`v`에 적용하면 $`\mathrm{Good}_B(g\,v)`이고, 경로 $`f[\sigma]\,a[\sigma]\to_v^{*}g\,a[\sigma]\to_v^{*}g\,v`와 보조정리 3.8 (1)이 $`\mathrm{Good}_B(f[\sigma]\,a[\sigma])`를 준다. $`\square`

경우 App에서 더 강한 귀납가정이 필요했던 이유가 드러난다. 함수의 귀납가정이 이제 그 값을 좋은 인자에 적용했을 때 무슨 일이 일어나는지까지 담고 있다.

*따름정리 3.10 (약한 정규화).* $`\vdash t:A`이면 $`t`는 멈춘다.

*증명.* 빈 문맥에서는 $`\sigma`의 조건이 공허하다. $`\#i`를 $`\#i`로 보내는 항등 치환을 잡으면 $`t[\sigma]=t`이고, 정리 3.9가 $`\mathrm{Good}_A(t)`를 주며, 보조정리 3.7이 결론을 낸다. $`\square`

Lean 증명은 `DTBook/Demo/Ch03.lean`에 있으며, 경우 Lam이 쓰는 이름 바꾸기와 치환의 합성 법칙도 거기 있다. 보조정리는 `good_halts`, `good_backward`, `good_forward`다. Lean이 확인하는 두 정리는 다음과 같다.

```lean
example (h : HasType Γ t A) (σ : Nat → Tm)
    (hσ : ∀ {i B}, Lookup Γ i B → Good B (σ i)) :
    Good A (sub σ t) :=
  fundamental h σ hσ

example (h : HasType [] t A) : Halts t := normalize h

example : Halts flipLet := normalize flipLet_typed

end Simple
```

:::disclosure
Lean 4 형식화 · `Simple.normalize`

동반 모듈 `DTBook.Demo.Ch03`이 논리 관계 `Good`, 기본 정리 `fundamental`, 정규화 `normalize`를 형식화한다. [전체 증명 보기](lean/Ch03.html#normalize).
:::

마지막 예는 예 3.2를 다시 한 번 쓴 것이다. $`\mathsf{flipLet}`은 손으로 실행해 보았고, 정리는 실행하지 않고도 이 항이 멈춘다고 말한다. 이 정리는 걸음 수의 상한을 주지 않으며, 도달하는 값은 추상화일 수 있다. $`\mathrm{Good}`의 정의는 단순 타입의 두 생성자와, 화살표보다 작은 정의역과 공역에 기대고 있다. 2부에서는 함수 타입의 공역이 변환과 인자의 대입으로 정해지므로, 거기서 정규화를 보이려면 별도의 논증이 필요하며 이 책은 이를 다루지 않는다(5장 5.10절).

*표 3.1 · 진행, 보존, 타입 안전성, 약한 정규화의 비교.*

:::table +header
*
  * 성질
  * 문맥과 가정
  * 핵심 귀납 원리
  * 정확한 실행 시점 보증
*
  * 진행 (정리 3.2)
  * 빈 문맥 $`[\,] \vdash t : A`
  * 타이핑 유도 귀납 + 정준형 (보조정리 3.1)
  * 현재 항 $`t`가 이미 `Value`이거나 다음 걸음 $`t \to_v u`가 존재함
*
  * 보존 (정리 3.3)
  * 임의 문맥 $`\Gamma \vdash t : A` 및 $`t \to_v u`
  * 걸음 유도 귀납 + `HasType.inst` (정리 2.3)
  * 한 걸음 뒤에도 정확히 같은 타입 $`\Gamma \vdash u : A`가 유지됨
*
  * 타입 안전성 (따름정리 3.4)
  * $`[\,] \vdash t : A` 및 유한 경로 $`t \to_v^* u`
  * 진행과 보존을 결합한 경로 귀납
  * `¬ Stuck u` (막힌 항으로 죽지 않으나 그 자체로는 무한 경로를 배제하지 않음)
*
  * 약한 정규화 (따름정리 3.10)
  * 빈 문맥 $`[\,] \vdash t : A`
  * 닫는 치환 위의 논리 관계 $`\mathrm{Good}_A` (정리 3.9)
  * `Halts t`: 유한 걸음 안에 반드시 어떤 `Value`에 도달해 멈춤
:::

::::proofExercise
*칠판 연습 3.1 (단순 타입의 표현력 장벽).* `Simple.HasType`에 대한 역전으로 다음 항에 부여할 수 있는 단순 타입 $`A \in \mathsf{Ty}`가 *전혀 존재하지 않음*을 보여라.

$$`\vdash \lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip} : A`

`Simple.HasType`에서 어느 타이핑 규칙이 `Simple.Ty` 위에서 불가능한 등식을 강제하는지 짚어 내고, 왜 4장의 계산하는 타입이 필요한지 설명하라.

:::disclosure
증명 개요

$`[\,] \vdash \lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip} : A`라고 가정하자.

1. `Lam`을 역전하면 $`A = D \to C`이고 $`[D] \vdash \mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip} : C`여야 한다.
2. `If`를 역전하면 두 가지가 *동일한* 정적 타입 $`C`를 공유해야 하므로 $`[D] \vdash \mathsf{true} : C`와 $`[D] \vdash \mathsf{flip} : C`가 동시에 성립해야 한다.
3. $`\mathsf{true}`에 대한 `Lit` 역전은 $`C = \mathsf{Bool}`을 강제하고, $`\mathsf{flip}`에 대한 `Lam` 역전은 $`C = B_1 \to B_2`를 강제한다. `Ty.bool ≠ Ty.arr B₁ B₂`이므로 유도는 존재할 수 없으며, 4장은 결과 타입 $`T(b)` 자체가 $`b`에 따라 계산되게 함으로써 이 벽을 허문다.
:::
::::

# 3.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch03-v2-s9"
number := false
%%%

뒤의 장들은 이 구성 요소를 따로 설명하지 않고 쓴다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `.c a₁ … aₙ`
  * 점 생성자 표기. 기대 타입의 네임스페이스에 있는 생성자나 함수 `c`를 뜻한다.
  * 3.1
*
  * `rcases h with p | q`
  * 논리합 `h : P ∨ Q`를 두 목표로 나누고, 하나에는 `p : P`가, 다른 하나에는 `q : Q`가 있다. 패턴 `⟨u, s⟩`는 존재나 논리곱을 나누며 패턴은 중첩할 수 있다.
  * 3.6
*
  * `obtain ⟨b, rfl⟩ := e`
  * 증명 항에 쓰는 `rcases`. 패턴 `rfl`은 증명이 담은 등식을 대입한다.
  * 3.6
*
  * `Or.inl h`, `Or.inr h`
  * 논리합의 왼쪽 또는 오른쪽의 증거. `.inl h`, `.inr h`로도 쓴다.
  * 3.6
*
  * `inductive Steps … where | refl | head`
  * 직접 정의한 반사 추이 폐포. 빈 경로와, 경로 앞에 걸음을 붙이는 경우로 이루어진다.
  * 3.6
*
  * `rename_i x y z`
  * 문맥의 이름 없는 가정 중 마지막 것들에 나타나는 순서대로 이름을 준다.
  * 3.6
*
  * `subst_vars`
  * 가정 `x = e` 또는 `e = x`가 식과 같다고 하는 각 변수를 그 식으로 바꾸고 가정을 지운다.
  * 3.6
*
  * `simp [d] at h`
  * 목표 대신 가정 `h`를 다시 쓰고 정의 `d`를 펼친다.
  * 3.6
*
  * `simp_all [d]`
  * 모든 가정과 목표를 서로의 도움을 받아 함께 단순화하고 `d`를 펼친다.
  * 3.6
*
  * `refine ⟨e, ?_⟩`
  * 빈칸 `?_`가 있는 항을 주고, 빈칸마다 새 목표로 받는다.
  * 3.6
*
  * `tac₁ <;> tac₂`
  * `tac₁`이 남긴 모든 목표에 `tac₂`를 실행한다.
  * 3.6
:::

이 장의 연습 시트, 과제 시트와 그 해답은 별도의 Lean 파일이며, 장 아래의 패널에서 볼 수 있다.

증명은 Benjamin Pierce의 _Types and Programming Languages_(TAPL)를 따른다. [§8.3 “Safety = Progress + Preservation”](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)(95쪽)이 방법에 이름을 붙였고, §9.3 “Properties of Typing”(104쪽)이 이를 값 호출 아래의 단순 타입 λ 계산에 옮겼으며, 12장(149쪽)이 3.8절의 출처다. 3.6절은 증명에 필요한 Lean을 가르친다. _The Hitchhiker's Guide to Logical Verification_도 6.7절과 9.6절에서 관련 내용을 다룬다.
