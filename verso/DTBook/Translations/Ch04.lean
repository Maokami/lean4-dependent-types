-- English SHA-256: 43d73c5666d4f5e8031799974c7f15afcdd5ef0141c8c2ed25bc58f3a1f1a4bb
-- Terminology SHA-256: c416611eb7c990307b59ffd3ec9c9bf62b1d024b1b8a2d714743c1551fd6465f
import VersoManual
import DTBook.Disclosure
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch04
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "타입 안의 계산" =>
%%%
tag := "ch04"
file := "chapter-04"
number := false
%%%

:::chapterGuide
*이 장에서.* 항과 타입을 하나의 문법으로 통합하고, 우주·적형 문맥·변환을 도입하며, 1부에서의 매장을 증명한다.

*선수 지식.* 1부(1–3장: 단순 타입 부여, 치환, 타입 안전성).

*이어지는 내용.* 5장에서는 의존 곱과 Bool의 의존 제거자를 소개한다.
:::

*Lean 4* · [DTBook.Lang.Dep](lean/Dep.html) · [DTBook.Demo.Ch04](lean/Ch04.html) (매장) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [우주](glossary/index.html#term-universe)
  * $`\mathsf{U}_i`
  * Girard 역설을 막기 위해 $`\mathsf{U}_0 : \mathsf{U}_1 : \mathsf{U}_2 : \cdots` 계층으로 나눈 타입들의 타입
  * [§4.3](chapter-04/index.html#ch04-v2-s3)
*
  * [적형 문맥](glossary/index.html#term-well-formed-context)
  * `WF Γ`
  * 선언된 각 타입이 앞선 가정들의 문맥에서 어떤 우주에 속하는 타입인 문맥
  * [§4.3](chapter-04/index.html#ch04-v2-s3)
*
  * [변환](glossary/index.html#term-conversion)
  * $`A \equiv B`
  * 계산 등식, 합동, 동치 관계로 생성되는 타입과 항의 정의적 동치 관계
  * [§4.4](chapter-04/index.html#ch04-v2-s4)
*
  * [매장](glossary/index.html#term-embedding)
  * `embed`
  * 1부의 모든 단순 타입 유도를 2부의 통합 의존 언어로 보존해 옮기는 번역
  * [§4.7](chapter-04/index.html#ch04-v2-s7)
:::

신호 판독기는 입력 모드를 계산해 응답의 타입을 고를 수 있을까? 두 모드의 응답은 불 값과 함수다. 항과 타입을 한 문법에 넣고 우주로 타입을 분류한 뒤, 변환으로 계산 전후의 타입을 비교한다.

# 4.1 두 가지, 두 타입
%%%
tag := "ch04-v2-s1"
number := false
%%%

판독기는 두 모드 중 하나로 응답한다. 즉시 모드에서는 불 값 $`\mathsf{true}`를 돌려주고, 질의 모드에서는 함수 $`\mathsf{flip}`을 돌려준다. 호출자는 이 함수에 다음 신호를 넣는다. 자연스러운 프로그램 $`\lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip}`을 1부가 거부하는 이유는 3.7절에서 보았다. 조건식 규칙은 두 가지에 한 타입을 요구하는데, $`\mathsf{Bool}`과 $`\mathsf{Bool}\to\mathsf{Bool}`은 다른 타입이다.

호출자에게 필요한 것은 모드에 따라 달라지는 타입이다. 이를 조건식으로 쓴다.

$$`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})`

모드가 $`\mathsf{true}`이면 이 타입은 $`\mathsf{Bool}`이어야 하고, $`\mathsf{false}`이면 $`\mathsf{Bool}\to\mathsf{Bool}`이어야 한다. 모드가 아직 변수이면 $`T(b)` 그대로 남아야 한다. 이 장의 질문은 이 식이 타입이 될 수 있느냐다. 모드를 알기 전에 판독기가 돌려줄 값의 타입을 써 둘 수 있는가?

걸림돌은 세 가지다. 1부에서는 항과 타입의 문법이 달라 조건식의 가지에 타입을 놓을 수 없다. 4.2절이 두 문법을 합친다. 타입이 항이 되면 어느 항이 타입인지 정해야 한다. $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}` 같은 식은 타입이 아니어야 한다. 4.3절은 우주와 문맥의 적형성 판단을 들여온다. 또 $`T(\mathsf{true})`는 글자 그대로 $`\mathsf{Bool}`인 것이 아니라 그것으로 계산되는 조건식이다. 4.4절은 *변환*이라는 관계로 타입 규칙이 이런 계산을 꿰뚫어 보게 한다. $`T(b)` 타입의 응답은 아직 만들지 않는다. 무엇이 그것을 막는지는 4.9절이 보이고, 그 막힘은 5장이 푼다.

# 4.2 항과 타입을 한 문법으로
%%%
tag := "ch04-v2-s2"
number := false
%%%

2부와 3부의 언어에는 문법 범주가 하나뿐이다. 항과 타입을 모두 담는 *식*이다. 문법 전체를 여기서 한 번에 선언한다.

$$`\begin{aligned}e\ ::=\ &\#i\mid\mathsf{U}_i\mid\mathsf{Bool}\mid\mathsf{true}\mid\mathsf{false}\mid\Pi x{:}e.\,e\mid\lambda x.\,e\mid e\ e\mid\mathsf{if}\ e\ \mathsf{then}\ e\ \mathsf{else}\ e\\&\mid\mathsf{case}\ e\ \mathsf{return}\ z.e\ \mathsf{of}\ \mathsf{true}\Rightarrow e\mid\mathsf{false}\Rightarrow e\mid\Sigma x{:}e.\,e\mid\langle e,e\rangle\mid\mathsf{fst}\ e\mid\mathsf{snd}\ e\\&\mid\mathrm{Id}_e(e,e)\mid\mathsf{refl}\ e\mid\mathsf{transport}[z.e]\ e\ e\mid(e:e)\end{aligned}`

10장에서 자연수, 단위 타입, 빈 타입을 더한다.

$$`e\ ::=\ \cdots\mid\mathsf{Nat}\mid0\mid S e\mid\mathsf{natrec}[z.e]\ e\ (k\ r.e)\ e\mid\mathsf{Unit}\mid\mathsf{tt}\mid\mathsf{Empty}\mid\mathsf{absurd}\ e\ e`

변수는 2장처럼 de Bruijn 인덱스다. 이름 $`x`와 $`z`는 바인더의 자리만 표시한다. 첫 줄, 곧 변수, 우주 $`\mathsf{U}_i`, $`\mathsf{Bool}`과 두 리터럴, 곱, 추상화, 적용, 조건식이 이 장의 언어다. 나머지 줄은 뒤에서 다룰 구문이다. 공유 모듈에는 모든 규칙이 들어 있다. 5–8장에서는 기존 생성자의 규칙을, 10장에서는 새 자연수·단위 타입·빈 타입 생성자의 규칙을 설명한다. 7장은 수송을 $`\mathsf{transport}[P]\ h\ r`로 쓰고, $`z`는 $`P` 안에서 묶인다. Lean에서 이 문법은 `DTBook/Lang/Dep.lean`의 `Dep.E`다. 아래 블록은 생성자마다 인자 개수를 적고 Lean이 검사한다.

```lean
namespace Dep

example : Nat → E := E.var
example : Nat → E := E.univ
example : E := E.bool
example : Bool → E := E.lit
example : E → E → E := E.pi
example : E → E := E.lam
example : E → E → E := E.app
example : E → E → E → E := E.ite
```

`E.pi A B`는 $`\Pi x{:}A.\,B`이고 $`x`는 `B` 안에서 묶인다. `E.lam b`는 $`\lambda x.\,b`이고, 1부처럼 타입 주석이 없다. 나머지 생성자와 그것을 설명하는 장은 다음과 같다.

```lean
example : E → E → E → E → E := E.elim       -- Chapter 5
example : E → E → E := E.sigma               -- Chapter 6
example : E → E → E := E.pair
example : E → E := E.fst
example : E → E := E.snd
example : E → E → E → E := E.id              -- Chapter 7
example : E → E := E.refl
example : E → E → E → E := E.transport
example : E → E → E := E.ann                 -- Chapter 8
```

10장에서는 같은 식 타입에 아래 생성자를 더한다.

```lean -keep
example : E := E.nat
example : E := E.zero
example : E → E := E.succ
example : E → E → E → E → E := E.natrec
example : E := E.unit
example : E := E.tt
example : E := E.empty
example : E → E → E := E.absurd
```

문법은 $`\mathsf{Bool}`이 타입이고 $`\mathsf{true}`가 항이라고 말하지 않는다. 둘 다 식이고 $`\mathsf{true}\ \mathsf{Bool}`도 식이다. 이런 무의미한 식을 걸러 내는 일은 4.3절의 타입 판단이 맡는다.

관통 예제는 모양을 유지한다. 화살표는 생성자가 아니라, 공역이 묶인 변수를 쓰지 않는 곱 $`A\to B`의 약기다. de Bruijn 인덱스에서는 $`B`가 새 바인더를 보지 않도록 $`B`의 자유 인덱스를 모두 하나씩 올린다는 뜻이다. 공유 모듈은 `arr A B`를 `E.pi A (ren Nat.succ B)`로 정의한다.

```lean
example :
    m = E.ite (E.lit false) (E.lit false) (E.lit true) :=
  rfl

example : flipBit =
    E.lam (E.ite (E.var 0) (E.lit false) (E.lit true)) :=
  rfl

example (b : E) :
    T b = E.ite b E.bool (arr E.bool E.bool) :=
  rfl
```

`T`는 대상 언어의 함수가 아니라 트리를 만드는 Lean 함수이고, $`T(b)`는 $`b`마다 조건식 하나의 약기다. $`\mathsf{Bool}`의 인덱스를 올려도 바뀌는 것이 없으므로 $`\mathsf{Bool}\to\mathsf{Bool}`은 곱 $`\Pi x{:}\mathsf{Bool}.\,\mathsf{Bool}`이다.

이름 바꾸기와 치환은 2장처럼 생성자마다 한 줄씩 정의한다. 새로운 것은 바인더의 수다. 1부에서는 λ만 변수를 묶었지만, 이제 바인더 자리는 다섯 곳이다. 추상화의 몸, 곱의 공역, 제거자의 가족, Σ 타입의 둘째 성분, 수송의 가족이다. 이 자리마다 이름 바꾸기는 `#0`을 두고 `#(i+1)`을 `#(ρ i + 1)`로 보내는 `up ρ`를, 치환은 `#0`을 두고 `#(i+1)`을 `σ i`의 자유 인덱스를 올린 식으로 보내는 `lift σ`를 넘긴다. 다섯 중 두 곳을 보인다.

```lean
example (ρ : Nat → Nat) (A B : E) :
    ren ρ (E.pi A B) = E.pi (ren ρ A) (ren (up ρ) B) :=
  rfl

example (ρ : Nat → Nat) (P c t e : E) :
    ren ρ (E.elim P c t e) =
      E.elim (ren (up ρ) P) (ren ρ c) (ren ρ t) (ren ρ e) :=
  rfl
```

`up`을 빠뜨리기 쉽다. 곱의 정의역은 바인더 바깥에, 공역은 안쪽에 있기 때문이다. 구체적인 계산으로 차이를 보자.

```lean
example : ren Nat.succ (E.pi E.bool (T (E.var 0))) =
    E.pi E.bool (T (E.var 0)) :=
  rfl

example : ren Nat.succ (E.pi E.bool (T (E.var 1))) =
    E.pi E.bool (T (E.var 2)) :=
  rfl

example : inst (T (E.var 0)) m = T m :=
  rfl
```

첫 곱에서 $`\#0`은 곱 자신의 변수라서 그대로 남는다. 둘째 곱에서 $`\#1`은 자유 변수라서 $`\#2`가 된다. 마지막 줄은 가족의 인스턴스 $`T(z)[m/z]=T(m)`이다. `inst B a`는 2장처럼 $`\#0`을 `a`로 바꾸고 다른 자유 인덱스는 하나씩 내린다.

# 4.3 우주와 적형 문맥
%%%
tag := "ch04-v2-s3"
number := false
%%%

타입이 식이면 “$`A`는 타입이다”도 원소가 타입인 타입에 관한 타입 판단이 된다. 그런 타입이 *우주* $`\mathsf{U}_0,\mathsf{U}_1,\ldots`이다. 판단 $`\Gamma\vdash A:\mathsf{U}_i`는 “$`A`는 $`i`층 우주에 속하는 타입이다”로 읽는다. $`\mathsf{Bool}`과 $`\mathsf{Bool}\to\mathsf{Bool}`은 레벨 $`0`, $`\mathsf{U}_0`은 레벨 $`1`의 타입이다.

우주를 하나만 두고 $`\mathsf{U}:\mathsf{U}`로 하면 안 되는가? Mimram의 [§8.2.1](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=380)은 이것을 type-in-type 규칙이라 부르고, 이 규칙이 체계를 모순으로 만든다는 Girard의 결과를 소개한다. Russell 역설의 변형이다. 해결책은 계층 $`\mathsf{U}_0:\mathsf{U}_1:\mathsf{U}_2:\cdots`이다. 레벨 $`i`와 $`j`의 타입으로 만든 타입은 레벨 $`\max(i,j)`에 놓인다.

두 번째 질문은 문맥이 언제 말이 되느냐다. 1부에서는 어떤 타입 리스트든 문맥이 되었다. 이제는 타입이 앞선 변수를 언급할 수 있다. $`b{:}\mathsf{Bool},\ r{:}T(b)`에서 $`r`의 타입은 $`b`를 가리킨다. 순서가 중요하다. 뒤집은 문맥 $`r{:}T(b),\ b{:}\mathsf{Bool}`은 $`b`를 선언하기 전에 언급한다. 문맥 $`b{:}\mathsf{U}_0,\ r{:}T(b)`는 그 변수에 우주를 타입으로 주므로, 조건이 불 값이어야 하는 $`T(b)`가 여기서는 형성되지 않는다. 각 타입이 자기보다 앞선 가정들의 문맥에서 타입일 때 문맥이 *적형*이라고 하고, $`\vdash\Gamma`로 쓴다.

*정의 4.1 (적형 문맥과 우주).* 빈 문맥은 적형이다. $`\Gamma`가 적형이고 어떤 레벨 $`i`에서 $`\Gamma\vdash A:\mathsf{U}_i`이면 $`\Gamma,x{:}A`는 적형이다. 다른 문맥은 적형이 아니다.

$$`\dfrac{}{\vdash\cdot}\;\textsf{WF-Empty}\qquad\dfrac{\vdash\Gamma\qquad\Gamma\vdash A:\mathsf{U}_i}{\vdash\Gamma,x{:}A}\;\textsf{WF-Ext}`

모든 문맥에서 $`\mathsf{Bool}`은 레벨 $`0`의 타입이고, 각 우주는 다음 레벨의 타입이다.

$$`\dfrac{}{\Gamma\vdash\mathsf{Bool}:\mathsf{U}_0}\;\textsf{Bool-Form}\qquad\dfrac{}{\Gamma\vdash\mathsf{U}_i:\mathsf{U}_{i+1}}\;\textsf{Univ}`

누적성 규칙은 없다. $`\Gamma\vdash A:\mathsf{U}_i`에서 $`\Gamma\vdash A:\mathsf{U}_{i+1}`를 끌어내는 규칙은 없다.

Rocq에는 그런 규칙이 있고, Agda(기본 설정)와 Lean에는 없으며, 이 책의 언어에도 없다(Mimram §8.2.4가 두 선택을 비교한다). 그래서 곱의 형성 규칙은 두 부분이 서로 다른 레벨에 있도록 허용하고 더 큰 레벨을 택한다.

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash B:\mathsf{U}_j}{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_{\max(i,j)}}\;\Pi\textsf{-Form}`

5장은 정의 5.1에서 함수를 만들고 적용하는 규칙과 함께 이 규칙을 다시 진술하고, $`B`가 $`x`를 언급해도 되는 이유를 설명한다. 여기서는 화살표 때문에 이 규칙이 필요하다. $`A`와 $`B`가 레벨 $`i`와 $`j`의 타입이면 $`A\to B`도 레벨 $`\max(i,j)`의 타입이고, 특히 $`\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_{\max(0,0)}=\mathsf{U}_0`이다.

나머지 규칙은 1부의 규칙을 새 문법으로 옮긴 것이다.

$$`\dfrac{b\in\{\mathsf{true},\mathsf{false}\}}{\Gamma\vdash b:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{\Gamma\vdash c:\mathsf{Bool}\qquad\Gamma\vdash t:A\qquad\Gamma\vdash e:A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e:A}\;\textsf{If}`

$$`\dfrac{\Gamma=\Gamma_1,x{:}A,\Gamma_2\qquad\Gamma_2\ \text{has}\ i\ \text{entries}}{\Gamma\vdash\#i:{\uparrow}^{i+1}A}\;\textsf{Var}`

If 규칙은 1부의 규칙과 같지만, 이제 $`A`가 우주일 수 있다. $`A=\mathsf{U}_0`이면 조건식이 두 타입 중 하나를 고른다. 이것이 $`T(b)`의 발상 전부다.

변수 규칙은 좀 더 자세히 읽어야 한다. $`A`의 자유 인덱스를 모두 하나씩 올린 식을 $`{\uparrow}A`(`ren Nat.succ A`)로 쓰고, $`k`번 올린 식을 $`{\uparrow}^{k}A`로 쓴다. $`x`의 타입 $`A`는 $`\Gamma_1`에서 쓰였고, 거기서 $`\#0`은 $`\Gamma_1`의 가장 새로운 가정을 뜻했다. 문맥 전체에서 보면 그 가정은 $`x`와 $`\Gamma_2`의 항목 $`i`개 뒤에 있다. 그래서 $`A`의 모든 자유 인덱스를 $`i+1`번 올려야 한다. $`b{:}\mathsf{Bool},\ r{:}T(b)`는 가장 새로운 것부터 적으면 리스트 $`[T(\#0),\mathsf{Bool}]`이고, 변수 $`r`는 $`\#0`이며 타입 $`T(\#1)`을 받는다.

타입 판단은 문맥 전체를 검사하지 않는다. 변수 규칙은 한 위치만 읽고, $`\vdash\Gamma`를 요구하는 규칙은 없다. 그 이유는 4.6절에서 설명한다.

# 4.4 변환
%%%
tag := "ch04-v2-s4"
number := false
%%%

If 규칙은 $`T(\mathsf{true})`를 레벨 $`0`의 타입으로 만들 뿐 $`\mathsf{Bool}`과 같은 타입으로 만들지는 않는다. 그러나 $`T(\mathsf{true})` 타입의 값은 불 값이어야 하고, $`\mathsf{true}`는 $`T(\mathsf{true})` 타입이어야 한다. “$`A`와 $`B`는 계산으로 같다”로 읽는 관계 $`A\equiv B`와, $`A` 타입의 항을 $`B` 타입으로 쓰게 하는 규칙이 필요하다.

*예 4.1.* 1장에서 조건식 전체는 두 걸음에 계산되었다. 첫걸음은 조건 자리의 입력선을 계산하고, 둘째 걸음은 바깥 조건식의 가지를 고른다. $`\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\to_v\mathsf{false}`이다. 타입 $`T(m)`도 가지에 타입이 들어 있을 뿐 같은 모양이고, 같은 두 계산이 적용된다.

$$`T(m)=\mathsf{if}\ m\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})\ \equiv\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})\ \equiv\ \mathsf{Bool}`

첫 등식은 조건 안에서 $`m`이 else 가지 $`\mathsf{true}`를 고르는 계산이다. 1장에서는 조건 자리의 걸음 규칙이 이 일을 했고, 여기서는 합동 규칙이 한다. 둘째 등식은 뿌리에서 then 가지를 고른다. 실행되는 것은 없다. 두 식이 같은 타입을 나타낼 뿐이다.

변환은 실행과 달리 곱의 정의역을 포함해 어디서든 계산하고, 대칭이다. $`\mathsf{true}`에 타입 $`T(\mathsf{true})`를 주려면 계산을 거꾸로 읽은 $`\mathsf{Bool}\equiv T(\mathsf{true})`를 쓴다.

*정의 4.2 (변환).* 변환 $`\equiv`은 계산 등식을 포함하고, 합동이며, 동치 관계인 식 위의 가장 작은 관계다. 이 장의 계산 등식은 다음과 같다.

$$`(\lambda x.\,b)\,a\equiv b[a/x]\;\beta\qquad\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\equiv t\;\textsf{If-True}\qquad\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\equiv e\;\textsf{If-False}`

합동은 생성자마다 규칙이 하나 있다는 뜻이다. 생성자가 같고 부분끼리 변환 가능한 두 식을 잇는다. 조건식과 곱의 합동 규칙은 다음과 같다.

$$`\dfrac{c\equiv c'\qquad t\equiv t'\qquad e\equiv e'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\equiv\mathsf{if}\ c'\ \mathsf{then}\ t'\ \mathsf{else}\ e'}\;\textsf{Cong-If}\qquad\dfrac{A\equiv A'\qquad B\equiv B'}{\Pi x{:}A.\,B\equiv\Pi x{:}A'.\,B'}\;\textsf{Cong-}\Pi`

다른 모든 생성자에도 같은 규칙이 있다. 리터럴, 변수, 우주에는 비교할 부분이 없으므로 Refl로 충분하다. 동치 관계라는 것은 다음 세 규칙을 뜻한다.

$$`\dfrac{}{A\equiv A}\;\textsf{Refl}\qquad\dfrac{A\equiv B}{B\equiv A}\;\textsf{Sym}\qquad\dfrac{A\equiv B\qquad B\equiv C}{A\equiv C}\;\textsf{Trans}`

변환은 규칙 하나를 통해 타입 판단에 들어온다.

$$`\dfrac{\Gamma\vdash t:A\qquad A\equiv B\qquad\Gamma\vdash B:\mathsf{U}_i}{\Gamma\vdash t:B}\;\textsf{Conv}`

5–8장은 각자의 생성자에 대한 계산 등식을 펼쳐 보이고, 공유 정의에는 그것이 이미 들어 있다. “가장 작은”은 이 규칙들의 유한한 유도가 두 식을 이을 때만 변환 가능하다는 뜻이다. 긍정적인 사실은 유도를 보여 증명한다. 반면 $`\mathsf{Bool}\not\equiv\mathsf{Bool}\to\mathsf{Bool}` 같은 부정적인 사실은 유도가 없다는 것을 보여야 하고, 4.9절은 이것을 범위 밖으로 둔다.

Conv 규칙은 이렇게 읽는다. (1) $`t`가 $`A`의 원소이고 (2) $`A`와 $`B`가 계산으로 같고 (3) $`B`가 타입이면, $`t`는 $`B`의 원소다. 전제 (3)이 필요한 것은 변환이 어느 식이 타입인지 모르기 때문이다. If-True를 거꾸로 읽으면 $`\mathsf{Bool}\equiv\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`이다. 전제 (3)이 없으면 Conv는 $`\vdash\mathsf{true}:\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`를 주는데, 오른쪽은 타입이 아니다. 이 식을 형성하려면 If 규칙은 리터럴 $`\mathsf{true}`가 $`\mathsf{Bool}`과 같은 레벨의 타입이기를 요구한다. 9장은 기대 타입의 분류를 잊은 검사기에서 이 식을 다시 만난다. Mimram의 §8.1.7은 변환에 타입을 붙여 $`\Gamma\vdash A=B:\mathsf{Type}`로 쓰므로 이 전제가 필요 없다.

:::annotatedFormula
타입 변환 규칙(Conv)의 구조 해부

$$`\dfrac{\overbrace{\Gamma \vdash t : A}^{\text{1. source typing}} \qquad \overbrace{A \equiv B}^{\text{2. definitional conversion}} \qquad \overbrace{\Gamma \vdash B : \mathsf{U}_i}^{\text{3. target universe guard}}}{\Gamma \vdash t : B}\;\textsf{Conv}`

* *1. 출발 타입 유도:* 문맥 $`\Gamma`에서 항 $`t`가 이미 출발 타입 $`A`에 속함을 보인다.
* *2. 대칭적 계산 다리:* 타입 내부 어디서나 양방향 계산을 허용하는 `Conv A B`로 $`A`와 $`B`를 잇는다.
* *3. 도착 우주 검증:* $`\Gamma \vdash B : \mathsf{U}_i`를 확인해 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`처럼 타입이 아닌 식으로 $`t`가 넘어가는 일을 차단한다.
:::

:::figureDiagram "ch04-universe-conv"
계층화된 우주 `U₀ : U₁ : U₂`가 타입 식을 분류하고, `Has.conv`는 도착 식이 적법한 타입임을 확인한 뒤에만 `T(m) ≡ Bool`을 이어 준다.
:::

2부의 실행도 값 호출이다. 적용과 조건식의 실행 규칙은 1장과 2장의 규칙 그대로다.

$$`\dfrac{f\to_v f'}{f\,a\to_v f'\,a}\;\textsf{App-Fun}\qquad\dfrac{v\ \text{value}\qquad a\to_v a'}{v\,a\to_v v\,a'}\;\textsf{App-Arg}\qquad\dfrac{v\ \text{value}}{(\lambda x.\,b)\,v\to_v b[v/x]}\;\beta`

$$`\dfrac{c\to_v c'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v\mathsf{if}\ c'\ \mathsf{then}\ t\ \mathsf{else}\ e}\;\textsf{If-Cond}\qquad\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v t\;\textsf{If-True}\qquad\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v e\;\textsf{If-False}`

계산 규칙 β, If-True, If-False는 정의 4.2의 등식과 이름이 같고, 어느 판단인지는 문맥으로 안다. 위치 규칙 App-Fun, App-Arg, If-Cond는 합동에 대응한다. 예컨대 If-Cond는 두 가지에 Refl을 둔 Cong-If다. 그래서 걸음마다 대응하는 변환이 있지만 역은 성립하지 않는다. 달라지는 것은 값의 집합이다. 이제 함수가 타입을 인자로 받으므로, 리터럴과 추상화 외에 우주, $`\mathsf{Bool}`, 곱도 값이다. $`\Pi X{:}\mathsf{U}_0.\,\mathsf{Bool}`이 레벨 $`1`의 타입이므로 $`(\lambda X.\,\mathsf{true})\ \mathsf{Bool}`는 타입이 $`\mathsf{Bool}`인 닫힌 항이다. $`\mathsf{Bool}`이 값이 아니라면 App-Arg는 그것의 걸음을 요구하고 β는 적용되지 않으므로 이 항이 막힌다.

```lean
example :
    Step (E.app (E.lam (E.lit true)) E.bool) (E.lit true) :=
  Step.beta Value.bool

example : Steps (E.app flipBit m) (E.lit false) :=
  Steps.head (Step.appArg Value.lam Step.iteFalse)
    (Steps.head (Step.beta Value.lit)
      (Steps.head Step.iteTrue Steps.refl))
```

둘째 블록은 2장의 $`\mathsf{flip}\ m\to_v\mathsf{flip}\ \mathsf{true}\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\to_v\mathsf{false}`이고, 새 문법에서도 바뀌지 않는다.

*표 4.1 (값 수준 실행 vs 타입 수준 변환).*

:::table +header
*
  * 비교 축
  * 값 수준 실행
  * 타입 수준 변환
*
  * 판단 및 Lean 관계
  * $`t \to_v u` (`Step t u`)
  * $`A \equiv B` (`Conv A B`)
*
  * 방향성
  * 왼쪽에서 오른쪽으로 향하는 단방향 계산만 허용
  * 대칭적 동치 관계(`Refl`, `Sym`, `Trans`)
*
  * 계산 위치
  * 가장 바깥 평가 위치에서만 실행(`λ`나 `Π` 아래 진입 금지)
  * 모든 생성자와 바인더 아래 전체 합동(`Cong-Π`, `Cong-If`)
*
  * 값 전제
  * β 걸음에 인자의 값 전제(`Value v`) 필요
  * 임의의 열린 식에 대해 값 전제 없이 β 등식 성립
:::

# 4.5 응답의 타입 유도하기
%%%
tag := "ch04-v2-s5"
number := false
%%%

*정리 4.3 (응답 타입의 가족).* $`\Gamma`가 적형이라고 하자. $`\Gamma\vdash b:\mathsf{Bool}`이면 $`\Gamma\vdash T(b):\mathsf{U}_0`이다. 또 $`T(\mathsf{true})\equiv\mathsf{Bool}`이고 $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`이다.

*증명 전략.* 직접 규칙 적용이다. 조건식 타입 규칙을 우주 $`A = \mathsf{U}_0`에서 인스턴스화해 두 가지를 모두 레벨 $`0`의 타입으로 분류한 뒤, 두 계산 등식을 바로 읽어 낸다.

*증명.* 형성은 $`A=\mathsf{U}_0`로 If 규칙을 한 번 쓴 것이다. 전제는 가정 $`\Gamma\vdash b:\mathsf{Bool}`, Bool-Form에 의한 $`\Gamma\vdash\mathsf{Bool}:\mathsf{U}_0`, 그리고 $`\Gamma\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0`이다. 마지막 전제는 $`\Gamma`와 $`\Gamma,x{:}\mathsf{Bool}`에서 각각 Bool-Form을 쓴 뒤 레벨 $`\max(0,0)=0`에서 Π-Form을 적용해 얻는다. 두 변환은 If-True와 If-False다. $`\square`

이 장의 질문에 답하는 경우는 모드가 변수인 경우다. 문맥 $`b{:}\mathsf{Bool}`은 WF-Empty와 Bool-Form에서 WF-Ext로 적형이고, 변수 규칙은 $`b:{\uparrow}\mathsf{Bool}=\mathsf{Bool}`을 준다. 유도의 모든 잎은 공리다.

$$`\dfrac{\dfrac{}{b{:}\mathsf{Bool}\vdash b:\mathsf{Bool}}\;\textsf{Var}\qquad\dfrac{}{b{:}\mathsf{Bool}\vdash\mathsf{Bool}:\mathsf{U}_0}\;\textsf{Bool-Form}\qquad\dfrac{b{:}\mathsf{Bool}\vdash\mathsf{Bool}:\mathsf{U}_0\qquad b{:}\mathsf{Bool},x{:}\mathsf{Bool}\vdash\mathsf{Bool}:\mathsf{U}_0}{b{:}\mathsf{Bool}\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_{\max(0,0)}}\;\Pi\textsf{-Form}}{b{:}\mathsf{Bool}\vdash T(b):\mathsf{U}_0}\;\textsf{If}`

$`b`에 대해 알려진 것은 없는데도 $`T(b)`는 레벨 $`0`의 타입이다. 이제 WF-Ext로 문맥 $`b{:}\mathsf{Bool},\ r{:}T(b)`도 적형이다. 5장은 이 문맥에서 판독기의 응답을 검사한다.

둘째 유도 $`\vdash\mathsf{true}:T(\mathsf{true})`는 이미 아는 항에 조건식 타입을 준다. $`\mathsf{true}`는 조건식이 아니므로 If 규칙은 쓸 수 없다. Lit 규칙이 $`\mathsf{true}:\mathsf{Bool}`을 주고, Conv가 그것을 옮긴다. 전제 (2)는 Sym으로 거꾸로 읽은 등식 If-True이고, 전제 (3)은 정리 4.3의 형성 부분이다.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{T(\mathsf{true})\equiv\mathsf{Bool}}{\mathsf{Bool}\equiv T(\mathsf{true})}\;\textsf{Sym}\qquad\dfrac{\vdash\mathsf{true}:\mathsf{Bool}\quad\cdots}{\vdash T(\mathsf{true}):\mathsf{U}_0}\;\textsf{If}}{\vdash\mathsf{true}:T(\mathsf{true})}\;\textsf{Conv}`

$`\vdash\mathsf{flip}:T(\mathsf{false})`는 If-False로 같은 방식으로 유도하고, $`\vdash\mathsf{true}:T(m)`는 등식 하나 대신 예 4.1의 사슬로 유도한다. 어느 경우든 타입 유도에는 규칙이 하나뿐이고, 일은 변환이 한다.

# 4.6 Lean: 판단과 적형성
%%%
tag := "ch04-v2-s6"
number := false
%%%

공유 모듈은 4.3절과 4.4절의 규칙을 세 귀납 관계로 선언하고, 규칙 하나에 생성자 하나를 둔다. 타입 판단 `Has Γ t A`, 적형성 `WF Γ`, 변환 `Conv A B`이다. 문맥은 가장 새로운 가정이 맨 앞에 오는 리스트이므로 `A :: Γ`는 $`\Gamma,x{:}A`다. 이 장의 규칙을 하나씩, 증명이 그 생성자인 `example`로 보인다.

```lean
example : WF [] :=
  WF.nil

example (hΓ : WF Γ) (hA : Has Γ A (E.univ i)) :
    WF (A :: Γ) :=
  WF.cons hΓ hA

example : Has Γ E.bool (E.univ 0) :=
  Has.bool

example : Has Γ (E.univ i) (E.univ (i + 1)) :=
  Has.univ

example (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ j)) :
    Has Γ (E.pi A B) (E.univ (max i j)) :=
  Has.pi hA hB

example : Has Γ (E.lit b) E.bool :=
  Has.lit

example (hc : Has Γ c E.bool) (ht : Has Γ t A)
    (he : Has Γ e A) :
    Has Γ (E.ite c t e) A :=
  Has.ite hc ht he

example (h : Lookup Γ i A) : Has Γ (E.var i) A :=
  Has.var h

example : Lookup (A :: Γ) 0 (ren Nat.succ A) :=
  Lookup.here

example (ht : Has Γ t A) (hc : Conv A B)
    (hB : Has Γ B (E.univ i)) :
    Has Γ t B :=
  Has.conv ht hc hB
```

레벨은 `Nat`이고, `Has.pi`의 결론에는 두 자연수의 최댓값 `max i j`가 들어 있다. 변수 규칙은 둘로 나뉜다. `Lookup`은 위치를 찾으며 지나는 항목마다(가장 새로운 항목은 `here`, 더 오래된 항목은 `there`) 저장된 타입을 한 번씩 올리고, `Has.var`는 찾은 결과를 타입 판단으로 바꾼다. 이 장에서 쓰는 변환 규칙은 다음과 같다.

```lean
example : Conv A A := Conv.refl
example (h : Conv A B) : Conv B A := Conv.symm h
example (h₁ : Conv A B) (h₂ : Conv B C) : Conv A C :=
  Conv.trans h₁ h₂

example : Conv (E.app (E.lam b) a) (inst b a) := Conv.beta
example : Conv (E.ite (E.lit true) t e) t := Conv.iteTrue
example : Conv (E.ite (E.lit false) t e) e := Conv.iteFalse

example (hc : Conv c c') (ht : Conv t t') (he : Conv e e') :
    Conv (E.ite c t e) (E.ite c' t' e') :=
  Conv.ite hc ht he

example (hA : Conv A A') (hB : Conv B B') :
    Conv (E.pi A B) (E.pi A' B') :=
  Conv.pi hA hB
```

*두 판단, 두 정의.* `Has`는 `WF`를 언급하지 않고, `WF`는 전제 하나에서 `Has`를 쓴다. Mimram의 [§8.1.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374)는 반대로 세 판단을 한꺼번에 정의하므로, 변수 규칙이 적형 문맥을 요구할 수 있다. Lean도 `mutual … end`로 그런 정의를 선언하지만 `induction` 전술은 “The `induction` tactic does not support the type … because it is mutually inductive”라며 거부한다. 이름 바꾸기와 치환의 타입 보존(5장의 치환 보조정리 포함)은 유도에 대한 귀납인데, 판단을 나누면 각각이 `DTBook/Lang/DepMeta.lean`의 `Has.rename`, `Has.subst`처럼 평범한 `induction`이 된다. 대가는 `Has`가 말이 안 되는 문맥에서도 판단을 유도한다는 것이다. 그래서 문맥이 중요한 정리는 `WF Γ`를 가정하거나 적형 문맥에서 읽는다(5장에 그런 무의미한 유도의 예가 있다).

`max`로 계산한 레벨은 목표의 레벨과 맞아야 한다. 전제가 두 레벨을 모두 정하면 Lean이 최댓값을 직접 계산한다.

```lean
example : Has [] (arr E.bool E.bool) (E.univ 0) :=
  Has.pi Has.bool Has.bool
```

하지만 Lean의 계산은 변수에서 멈춘다. 모든 `i`에 대해 `max i i`는 `i`와 같지만, 이는 수에 관한 사실이지 `max`를 펼쳐서 드러나지 않는다. 그래서 알 수 없는 레벨 `i`의 두 타입으로 만든 곱은 레벨 `i`에서 거부된다.

```lean -keep +error
example (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ i)) :
    Has Γ (E.pi A B) (E.univ i) :=
  Has.pi hA hB
```

Lean은 `E.univ (max i i)`와 `E.univ i`가 맞지 않는다고 보고한다. 전제가 문맥에서 읽은 변수일 때도 같다. Lean은 `?i`와 `?j`를 정하는 조회를 계산하기 전에 `max ?i ?j`를 목표의 레벨과 맞춰야 한다. 해결책은 레벨 등식을 별도의 목표로 진술하는 것이다.

```lean
theorem Has.piAtLevel (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ j)) (hk : max i j = k) :
    Has Γ (E.pi A B) (E.univ k) := by
  rw [← hk]
  exact Has.pi hA hB

example (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ i)) :
    Has Γ (E.pi A B) (E.univ i) :=
  Has.piAtLevel hA hB (by omega)
```

`rw [← hk]`는 목표의 `k`를 `max i j`로 바꾸고, 그러면 `Has.pi`가 딱 맞는다. 이런 등식은 새 전술 둘로 증명한다. `omega`는 변수, 수, `+`, `≤`, `<`, `=`, `max`, `min`으로 된 자연수·정수의 선형 산술을 증명한다. `max i i = i`와 `max i j = max j i`는 증명하지만 식 사이의 등식은 증명하지 못한다. `decide`는 `max 1 0 = 1`이나 `T (E.lit true) ≠ E.bool`처럼 자유 변수가 없는 명제를 Lean의 결정 절차로 계산해 증명하고, 변수를 계산할 수 없는 `max i i = i`에서는 실패한다.

4.5절의 유도는 Lean 항이 된다.

```lean
theorem familyIsType :
    Has [E.bool] (T (E.var 0)) (E.univ 0) :=
  Has.ite (Has.var Lookup.here) Has.bool
    (Has.pi Has.bool Has.bool)

theorem trueAtTrue : Has [] (E.lit true) (T (E.lit true)) :=
  Has.conv Has.lit (Conv.symm T_true) (T_typed Has.lit)

example : WF [T (E.var 0), E.bool] :=
  WF.cons (WF.cons WF.nil Has.bool) familyIsType

example :
    Has [T (E.var 0), E.bool] (E.var 0) (T (E.var 1)) :=
  Has.var Lookup.here
```

`familyIsType`과 `trueAtTrue`는 4.5절의 두 트리다. Lean은 `ren Nat.succ E.bool`를 `E.bool`로 계산하므로 `Lookup.here`가 맞는다. `T_true`, `T_false`, `T_typed`는 정리 4.3의 세 부분에 공유 모듈이 붙인 이름이다. 마지막 두 예는 $`b{:}\mathsf{Bool},\ r{:}T(b)`를 확인한다. 이 문맥은 적형이고, $`r`는 올린 타입 $`T(\#1)`을 받는다.

*변환의 방향.* `T_true`는 계산할 식(redex)에서 결과로 가는 `Conv (T (E.lit true)) E.bool`인데, `Has.conv`는 가진 타입에서 원하는 타입으로 가는 변환을 요구한다. `true`를 옮기려면 현재 타입 `Bool`에서 목표 타입 `T(true)` 쪽으로 가는 방향이 필요하므로, 반대 방향의 사실을 그대로 주면 거부된다.

```lean -keep +error
example : Has [] (E.lit true) (T (E.lit true)) :=
  Has.conv Has.lit T_true (T_typed Has.lit)
```

Lean은 `Conv E.bool (T (E.lit true))`를 기대한 자리에 `T_true`의 타입 `Conv (T (E.lit true)) E.bool`이 왔다고 보고한다. 해결책은 `Conv.symm`이다. 계산 등식은 실행 방향대로 redex에서 결과로 진술하고, 필요한 방향이 그 반대일 때 `Conv.symm`을 쓰는 습관이 좋다. 5장 판독기의 호출자처럼 `T(true)`를 `Bool`로 바꿀 때는 `symm`이 필요 없다.

*타입 안에서 계산하기.* 예 4.1은 `Conv.trans`의 사슬이 된다. 사슬의 고리는 뿌리에서의 등식이거나, 등식을 감싸고 나머지 부분은 `Conv.refl`로 그대로 두는 합동이다. 합동의 인자 자리가 계산이 일어나는 위치를 표시한다.

```lean
example : Conv (T m) E.bool :=
  Conv.trans
    (Conv.ite Conv.iteFalse Conv.refl Conv.refl)
    Conv.iteTrue

example : Has [] (E.lit true) (T m) :=
  Has.conv Has.lit
    (Conv.symm (Conv.trans T_m T_true))
    (T_typed m_typed)
```

`Conv.ite`의 첫 인자는 조건이고, 거기서 `Conv.iteFalse`가 $`m`을 $`\mathsf{true}`로 바꾼다. 두 가지는 그대로다. 둘째 고리는 뿌리의 If-True다. 공유 모듈은 첫 고리를 `T_m`으로 부르고, 둘째 블록이 그것을 쓴다.

Lean에도 우주의 계층이 있다. `Bool : Type`, `Type : Type 1`, `Type 1 : Type 2`로 이어지고, `Type`은 `Type 0`의 줄임이다. 명제는 `Prop : Type`에 산다. Lean은 `Prop`까지 포함하려고 `Sort u`를 쓴다. `Sort 0`은 `Prop`이고 `Sort (u + 1)`은 `Type u`이다. 공역이 명제인 함수 타입은 그 자체로 명제다. 그 밖의 함수 타입은 Π-Form처럼 정의역과 공역의 레벨 중 큰 쪽에 놓인다.

```lean
end Dep

namespace LeanTypes

example : Type := Bool → Bool
example : Type 1 := Type
example : Sort 1 := Bool
example : Type 1 := (X : Type) → X → X

end LeanTypes
```

마지막 줄은 $`\Pi X{:}\mathsf{U}_0.\,X\to X:\mathsf{U}_1`의 Lean 판이다. 4.9절은 이것을 이 책의 언어에서 유도한다. Lean에도 누적성은 없다.

```lean -keep +error
example : Type 1 := Bool
```

Lean은 `Type 1`을 기대한 자리에 타입이 `Type`인 `Bool`이 왔다고 보고한다. 작은 타입은 `ULift`가 명시적으로 올린다. 이 책의 언어와 달리 Lean의 레벨은 변수일 수 있고, Lean의 `Prop`은 비술어적이다. `∀ p : Prop, p → p` 자신이 명제다(_The Hitchhiker's Guide_ 12.2절).

# 4.7 1부를 2부에 매장하기
%%%
tag := "ch04-v2-s7"
number := false
%%%

새 언어가 $`\mathsf{flip}`과 $`m`에 타입을 줄 수 없다면 1–3장은 헛걸음이었을 것이다. 두 언어는 “$`t`의 매장”으로 읽는 번역 $`\ulcorner t\urcorner`로 이어진다. 번역은 타입 생성자만 바꾼다. $`\ulcorner\mathsf{Bool}\urcorner=\mathsf{Bool}`이고, 화살표는 새 문법의 화살표가 되며, 항은 모양과 인덱스를 그대로 유지하고, $`\ulcorner\Gamma\urcorner`는 가정을 하나씩 번역한다. 동반 파일 `DTBook/Demo/Ch04.lean`은 번역을 구조적 재귀로 정의한다.

```lean
namespace Dep

example : embedTy Simple.Ty.bool = E.bool :=
  rfl

example (A B : Simple.Ty) :
    embedTy (Simple.Ty.arr A B) =
      arr (embedTy A) (embedTy B) :=
  rfl

example (b : Simple.Tm) :
    embed (Simple.Tm.lam b) = E.lam (embed b) :=
  rfl

example (Γ : List Simple.Ty) : embedCtx Γ = Γ.map embedTy :=
  rfl
```

*정리 4.4 (매장).* 1부에서 $`\Gamma\vdash t:A`이면 2부에서 $`\ulcorner\Gamma\urcorner\vdash\ulcorner t\urcorner:\ulcorner A\urcorner`이다. 화살표는 $`\ulcorner A\to B\urcorner=\mathsf{arr}\ \ulcorner A\urcorner\ \ulcorner B\urcorner`로 번역한다.

주의할 곳은 화살표다. 공역의 인덱스를 올리지 않은 채 같은 두 트리의 곱으로 번역해도 1부에서는 문제가 없는데, 단순 타입에 변수가 없기 때문일 뿐이다. 문맥 $`x{:}\mathsf{Bool}`에서 타입 $`T(x)\to T(x)`를 보자. 모드 $`x`의 응답을 받아 같은 모드의 응답을 돌려주는 함수, 곧 5장의 후처리기 $`\mathsf{post}`의 타입이다. $`x=\#0`이므로 순진한 트리는 $`\Pi(T(\#0)).\,T(\#0)`이다. 그러나 공역에서 $`\#0`은 곱이 묶은 응답이고 $`x`는 $`\#1`이 되었다. 공역이 응답을 조건으로 쓰므로 형성이 깨진다. 변수 규칙은 응답에 타입 $`T(\#1)`을 주는데, If 규칙은 $`\mathsf{Bool}`을 요구한다. 올바른 번역은 $`\Pi(T(\#0)).\,T(\#1)`이고, `arr`가 만드는 것이 바로 이것이다.

```lean
example : arr (T (E.var 0)) (T (E.var 0)) =
    E.pi (T (E.var 0)) (T (E.var 1)) :=
  rfl

example : Lookup [T (E.var 0), E.bool] 0 (T (E.var 1)) :=
  Lookup.here

example : Has [E.bool] (arr (T (E.var 0)) (T (E.var 0)))
    (E.univ 0) :=
  Has.pi (T_typed (Has.var Lookup.here))
    (T_typed (Has.var (Lookup.there Lookup.here)))

example :
    inst (E.pi (T (E.var 0)) (T (E.var 0))) (E.lit true) =
      E.pi (T (E.lit true)) (T (E.var 0)) :=
  rfl
```

둘째 예가 걸림돌이다. 공역의 문맥에서 `#0`의 타입은 $`T(\#1)`이고, 어느 규칙도 $`\mathsf{Bool}`을 주지 않는다. 변환의 사슬로도 줄 수 없다는 것은 부정적 사실 $`T(\#1)\not\equiv\mathsf{Bool}`이라 4.9절이 설명하듯 범위 밖이다. 셋째 예는 올바른 타입을 유도한다. 마지막 예는 모드를 알 때 순진한 트리의 뜻을 보여 준다. $`x`에 $`\mathsf{true}`를 대입하면 받은 응답에 따라 결과 타입이 달라지는 함수의 타입 $`\Pi r{:}T(\mathsf{true}).\,T(r)`가 된다. 이것은 $`T(\mathsf{true})\to T(\mathsf{true})`가 아니다. 이 실수는 타입 검사를 통과하는 곳에서도 다른 뜻이 된다.

*증명 전략.* 1부 타입 유도 `Simple.HasType Γ t A`에 대한 구조적 귀납법이다. 매장에 들어간 모든 단순 타입이 닫혀 있고(`ren Nat.succ (embedTy A) = embedTy A`) 임의의 문맥에서 $`\mathsf{U}_0`에 속한다는 `Simple.Ty` 위의 두 보조 귀납법을 함께 쓴다.

*증명.* $`\Gamma\vdash t:A`의 유도에 대한 귀납이다. 번역된 타입에 관한 두 사실을 계속 쓴다. 둘 다 단순 타입에 대한 귀납으로 증명한다. 번역된 타입은 닫혀 있어서 올려도 바뀌지 않는다. 곧 $`{\uparrow}\ulcorner A\urcorner=\ulcorner A\urcorner`이고 $`\ulcorner A\to B\urcorner=\Pi x{:}\ulcorner A\urcorner.\,\ulcorner B\urcorner`이다. 또 번역된 타입은 모든 문맥에서 레벨 $`0`의 타입이다. $`\mathsf{Bool}`은 Bool-Form으로, 화살표는 레벨 $`\max(0,0)=0`에서 Π-Form으로 얻는다.

*LIT 경우와 IF 경우.* 두 부의 규칙이 같고, 귀납가정이 전제를 준다.

*VAR 경우.* 1부는 $`\Gamma`의 위치 $`i`에서 $`A`를 찾는다. 2부는 $`\ulcorner\Gamma\urcorner`의 같은 위치에서 $`\ulcorner A\urcorner`를 찾고, 지나는 위치마다 한 번씩 올린다. 닫힌 타입은 올려도 바뀌지 않으므로 변수는 $`\ulcorner A\urcorner`를 받는다.

*LAM 경우.* 1부의 λ 규칙에는 전제가 하나 있고, 그 번역이 귀납가정 $`\ulcorner\Gamma\urcorner,x{:}\ulcorner A\urcorner\vdash\ulcorner b\urcorner:\ulcorner B\urcorner`이다. 2부의 λ 규칙, 곧 5장의 Π-Intro는 곱 $`\Pi x{:}\ulcorner A\urcorner.\,\ulcorner B\urcorner`이 타입이기를 추가로 요구한다. 이 전제는 유도가 아니라 닫힌 타입에서 나온다. 두 부분이 모든 문맥에서 레벨 $`0`의 타입이므로 Π-Form을 쓴다.

*APP 경우.* 귀납가정이 $`\ulcorner f\urcorner:\ulcorner A\to B\urcorner`와 $`\ulcorner a\urcorner:\ulcorner A\urcorner`를 준다. 2부의 적용 규칙, 곧 5장의 Π-Elim은 공역 $`{\uparrow}\ulcorner B\urcorner`에 인자를 대입한다. 이 공역에는 묶인 변수가 나타나지 않으므로 결과는 $`\ulcorner B\urcorner`다. $`\square`

Lean 증명은 동반 파일의 `embed_typed`이다. `embed_lookup`이 VAR 경우이고, `embedTy_typed`이 LAM 경우의 형성 전제를 주며, APP 경우는 공유 법칙 `inst_ren_succ`으로 다시 쓴다. 올린 식에 대입하면 원래 식이 돌아온다는 법칙이다. 동반 파일은 번역된 문맥이 적형임도 증명한다.

```lean
example (h : Simple.HasType Γ t A) :
    Has (embedCtx Γ) (embed t) (embedTy A) :=
  embed_typed h

example : WF (embedCtx Γ) :=
  embedCtx_wf Γ
```

:::disclosure
Lean 4 형식화 · `Dep.embed_typed`

동반 모듈 `DTBook.Demo.Ch04`가 매장 `embed`를 정의하고 1부의 모든 타입 유도에 대해 `embedCtx_wf`와 `embed_typed`를 증명한다. [전체 증명 보기](lean/Ch04.html#embed_typed).
:::

$`m`과 $`\mathsf{flip}`의 번역은 공유 모듈의 트리 `m`과 `flipBit`이고, 2장의 유도 $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`도 번역된다.

```lean
example : embed Simple.m = m := rfl
example : embed Simple.flipBit = flipBit := rfl

theorem flipFromPart1 :
    Has [] flipBit (arr E.bool E.bool) := by
  show Has (embedCtx []) (embed Simple.flipBit)
    (embedTy (Simple.Ty.arr Simple.Ty.bool Simple.Ty.bool))
  exact embed_typed Simple.flipBit_typed
```

`show`는 목표를 `embed_typed`의 결론 모양으로 다시 적는다. 두 모양은 같은 트리로 계산된다. 과제 시트는 $`\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\ s`에 대해 같은 일을 한다.

정리 4.4가 옮기는 것은 유도이지 정리가 아니다. 따름정리 3.4는 5장의 판독기처럼 새 언어만 타입을 줄 수 있는 프로그램에 대해서는 아무것도 말하지 않는다. 역방향도 주장하지 않는다. $`\mathsf{flip}`은 타입 $`T(\mathsf{false})`도 가지는데, 이것은 어떤 단순 타입의 번역도 아니다.

# 4.8 세 가지 같음
%%%
tag := "ch04-v2-s8"
number := false
%%%

이 장은 “같다”라는 말을 붙일 만한 관계를 세 가지 썼다.

*구문 트리의 같음.* `T (E.lit true) = E.bool`은 Lean 타입 `E`의 두 값에 관한 Lean 명제이고, 거짓이다. 한 트리는 조건식이고 다른 트리는 상수다. Lean은 `E`의 생성자를 비교하는 `DecidableEq` 인스턴스를 자동으로 만들므로 이런 등식을 판정하고, `decide`가 부등식을 증명한다.

*변환.* $`T(\mathsf{true})\equiv\mathsf{Bool}`, Lean으로는 `Conv (T (E.lit true)) E.bool`는 대상 언어의 판단이고 If-True로 성립한다. 아무도 대신 계산해 주지 않는다. 우리가 유도를 만들면 Lean은 그것이 `Conv`의 생성자로 이루어졌는지 검사한다. 이 관계는 정의 4.2가 허용하는 것만 뜻한다. 예를 들어 $`\lambda x.\,f\,x`와 $`f`를 잇는 η 규칙은 없다.

*Lean의 정의상 같음.* Lean이 명제 `a = b`의 증명으로 `rfl`을 받아들이거나 `B`를 기대한 자리에서 `A` 타입의 항을 받아들였다면, 두 쪽을 정의상 같다고 판단한 것이다. 정의 펼치기, β 축약, 생성자에 맞춘 경우 고르기라는 Lean의 규칙으로 두 쪽이 같은 항이 된다. 이 관계는 Lean의 것이고, Lean의 타입 검사기가 별도의 유도를 입력받지 않고 자체 알고리즘으로 검사한다. 4.2절에서 `inst (T (E.var 0)) m = T m`이 `rfl`로 성립한 것도 이 때문이다.

명령 `#reduce e`는 Lean의 정의상 같음이 허용하는 데까지 `e`를 계산해 결과를 출력한다. 이 책의 `T`에 쓰면 Lean 함수를 펼친 뒤 대상 언어의 조건식에서 멈춘다.

```lean
#reduce T (E.lit true)

example : T (E.lit true) ≠ E.bool := by
  decide

example : Conv (T (E.lit true)) E.bool :=
  T_true
```

출력 `(E.lit true).ite E.bool (E.bool.pi E.bool)`은 트리 `E.ite (E.lit true) E.bool (E.pi E.bool E.bool)`이다. Lean은 `E.ite c t e`를 첫 명시적 인자를 앞에 둔 `c.ite t e`로 출력한다. `arr`와 `ren`은 Lean 함수라서 화살표는 곱이 되었지만, If-True는 `Conv`의 생성자이지 Lean이 수행하는 계산이 아니므로 조건식은 `E.bool`이 되지 않았다.

Lean도 조건식으로 타입을 고를 수 있고, 이때는 Lean 자신이 그 선택을 계산한다. 인자에 대한 경우 나눔으로 정의한 `Bool`에서 `Type`으로 가는 함수를 *큰 제거*라고 한다. 불 값을 데이터의 타입이 아니라 우주로 제거한다는 뜻이다.

```lean
end Dep

namespace LeanTypes

def T (b : Bool) : Type := if b then Bool else (Bool → Bool)

#reduce (types := true) T true

example : T true := true
example : T false := fun x => !x
example : T true = Bool := rfl

end LeanTypes
```

`#reduce`는 보통 타입을 건드리지 않지만, 옵션 `(types := true)`를 주면 타입 안까지 계산해 `Bool`을 출력한다. 여기서 `T true`와 `Bool`은 정의상 같으므로, `true`는 변환 단계 없이 타입 `T true`로 받아들여진다. Lean이 `T true`와 `Bool`을 정의상 같다고 판단하므로, Lean 자신의 `T`에 대해서는 등식 `T true = Bool`을 `rfl`로 증명할 수 있다. 이 책의 `T`에서 대응하는 사실은 우리가 유도하는 변환이다.

Lean의 정의상 같음에는 계산이 아닌 규칙도 둘 있다. `fun x => f x`와 `f`를 같게 만드는 함수의 η와, 한 명제의 두 증명을 같게 만드는 증명 무관성이다.

```lean
example (f : Nat → Nat) : (fun x => f x) = f := rfl

example (p q : 2 + 2 = 4) : p = q := rfl
```

둘 다 대상 언어로 옮겨지지 않는다. 정의 4.2에는 η 규칙도 증명 무관성 규칙도 없다. 7장의 두 증명 항은 같은 동일성 타입에 속한다는 이유만으로 변환 가능해지지 않는다. “분명히 같은 함수”라는 Lean의 직관은 $`\equiv`에 대해 아무것도 증명하지 않는다.

:::table +header
*
  * 같음
  * 기호
  * 잇는 것
  * 판정하는 주체
  * 예
*
  * 구문 트리의 같음
  * `E` 위의 `a = b`
  * Lean 타입 `E`의 값
  * Lean의 결정 절차(`decide`)
  * `T (E.lit true) ≠ E.bool`
*
  * 변환
  * $`A\equiv B`, `Conv A B`
  * 대상 언어의 식
  * 우리, 유도로
  * $`T(\mathsf{true})\equiv\mathsf{Bool}`
*
  * 정의상 같음
  * `rfl`이 받아들임
  * Lean의 항
  * Lean의 타입 검사기
  * `inst (T (E.var 0)) m = T m`
:::

7장은 네 번째를 더한다. 대상 언어의 항 $`h:\mathrm{Id}_A(a,b)`이다. 프로그램이 받고, 넘기고, 쓸 수 있는 등식의 증거다.

# 4.9 경계 사례와 한계
%%%
tag := "ch04-v2-s9"
number := false
%%%

이 장에는 판독기의 응답 타입은 있지만 판독기는 없다. If 규칙이 두 가지에 한 타입 $`A`를 주므로, $`\lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip}`은 여전히 실패하고 변환도 이를 구하지 못한다.

```lean
namespace Dep

example (hb : Has Γ b E.bool)
    (ht : Has Γ (E.lit true) A) (he : Has Γ flipBit A) :
    Has Γ (E.ite b (E.lit true) flipBit) A :=
  Has.ite hb ht he
```

후보는 $`A=T(b)`이다. 문맥 $`b{:}\mathsf{Bool}`에서 변환은 $`\mathsf{true}:\mathsf{Bool}`을 $`\mathsf{true}:T(\mathsf{true})`로 바꾸지만 $`\mathsf{true}:T(b)`로는 바꾸지 못한다. 왼쪽에서 오른쪽으로 읽은 어떤 계산 등식도 조건이 변수인 조건식을 줄이지 않기 때문이다. then 가지에서는 $`b`가 $`\mathsf{true}`임을 알지만, If 규칙은 두 가지를 같은 문맥, 같은 타입으로 검사하므로 그 지식을 쓰지 않는다. 5장은 각 가지에 해당하는 불 리터럴을 타입 가족에 넣어 기대 타입을 정하는 의존 제거자를 더한다.

*열린 가족은 계산되지 않는다.* $`T(\#0)`에서는 실행할 걸음이 없다. If-Cond는 조건의 걸음을 요구하고, If-True와 If-False는 리터럴을 요구한다.

```lean
theorem T_var_no_step : ¬ Step (T (E.var 0)) e := by
  intro h
  cases h with
  | iteCond h => cases h
```

`cases h`는 조건식에서 걸음을 만들 수 있는 `Step`의 생성자를 모두 시도한다. 맞는 것은 `iteCond`뿐이고, 그 전제인 `E.var 0`에서의 걸음을 만드는 생성자는 없다. 변환에서도 조건이 변수인 조건식을 왼쪽에 둔 계산 등식은 없으므로 $`T(b)`는 어느 가지의 타입으로도 계산되지 않는다. 변환은 응답 $`r:T(b)`에 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ T(b)\ \mathsf{else}\ T(b)`처럼 $`T(b)`로 계산되는 타입을 줄 수는 있다. 그러나 불 값이나 함수로 쓰려면 모드로 갈라야 하고, If 규칙은 그 갈림을 활용하지 않는다.

*정의역 안의 계산.* $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}`과 $`\Pi z{:}\mathsf{Bool}.\,\mathsf{Bool}`은 정의역에 If-True를 쓴 Cong-Π로 변환 가능하다.

```lean
example : Conv (E.pi (T (E.lit true)) E.bool)
    (E.pi E.bool E.bool) :=
  Conv.pi T_true Conv.refl
```

가장 바깥 위치에서만 계산하면 두 곱에서 모두 멈추고 서로 다른 트리를 얻는다. 계산할 곳은 첫째 곱의 정의역이다. If-True로 그 조건식을 불 타입으로 줄인다. Cong-Π를 쓰면 공역은 그대로 두고 정의역의 변환을 곱 전체의 변환으로 올릴 수 있다. 8장의 검사기는 이 변환을 스스로 찾아야 한다.

*$`\mathsf{U}_0:\mathsf{U}_0`을 주는 규칙은 없다.* Univ는 $`\mathsf{U}_0:\mathsf{U}_1`을 준다. 변환의 사슬로도 $`\mathsf{U}_0:\mathsf{U}_0`에 이르지 못한다는 것을 보이려면 $`\mathsf{U}_0\not\equiv\mathsf{U}_1`이 필요하다. 이런 분리는 아래에서 다룬다.

*곱을 분류하는 두 방식.* Barendregt의 λ 큐브는 타입을 위한 $`\ast`와 카인드를 위한 $`\square`라는 두 sort로 곱을 분류한다. 규칙 $`(s_1,s_2)`는 $`A:s_1`과 $`B:s_2`에서 $`\Pi x{:}A.\,B`를 만들어 $`s_2`에 둔다. System F에는 표의 처음 두 규칙이 있다. 그 규칙 $`(\square,\ast)`에 따르면 다형 항등 함수의 타입 $`\Pi\alpha{:}\ast.\,\alpha\to\alpha`는 자신이 정량화하는 타입들과 함께 $`\ast`에 있다. Lean의 `Prop`처럼 비술어적이다.

:::table +header
*
  * 규칙
  * 함수
  * 예
*
  * $`(\ast,\ast)`
  * 항에서 항으로
  * $`\mathsf{Bool}\to\mathsf{Bool}`
*
  * $`(\square,\ast)`
  * 타입에서 항으로
  * $`\Pi\alpha{:}\ast.\,\alpha\to\alpha`
*
  * $`(\square,\square)`
  * 타입에서 타입으로
  * $`\ast\to\ast`
*
  * $`(\ast,\square)`
  * 항에서 타입으로
  * $`\mathsf{Bool}\to\ast`
:::

이 책의 Π-Form은 두 레벨의 최댓값을 택하는데 정의역 $`\mathsf{U}_0`이 $`\mathsf{U}_1`에 있으므로, 같은 타입이 한 레벨 위에 놓인다.

```lean
theorem polyIdBody :
    Has [E.univ 0] (arr (E.var 0) (E.var 0)) (E.univ 0) :=
  Has.piAtLevel (Has.var Lookup.here)
    (Has.var (Lookup.there Lookup.here)) (by decide)

example : Has [] (E.pi (E.univ 0) (arr (E.var 0) (E.var 0)))
    (E.univ 1) :=
  Has.piAtLevel Has.univ polyIdBody (by decide)

end Dep
```

`polyIdBody`에서 문맥은 $`X{:}\mathsf{U}_0`이다. 정의역 $`X`는 $`\#0`이고 타입은 $`{\uparrow}\mathsf{U}_0=\mathsf{U}_0`이며, 화살표의 바인더 아래에서 $`X`는 $`\#1`이다. 바깥 곱의 레벨은 $`1`과 $`0`이고, `decide`가 `max 1 0 = 1`을 증명한다.

*이 장을 넘어서.* 이 장에 필요했던 사실 몇은 부정적이다. 4.7절의 $`T(\#1)\not\equiv\mathsf{Bool}`, Conv의 전제 (3)을 위한 ‘$`\mathsf{true}`는 타입이 아니다’, 그리고 $`\mathsf{U}_i\not\equiv\mathsf{U}_{i+1}`이다. 표준 도구는 계산 등식을 왼쪽에서 오른쪽으로 읽은 축약의 합류성(Church–Rosser 성질), 곧 변환 가능한 두 식이 공통의 식으로 계산된다는 성질이다. 우주와 $`\mathsf{Bool}`은 자기 자신으로만, 곱은 곱으로만 계산되므로, 이런 모양의 두 식이 변환 가능하면 바깥 생성자가 같고 두 우주는 레벨도 같다. 앞의 정의역 예처럼 변환 가능한 두 곱이 같은 트리일 필요는 없다. $`T(\#1)`과 $`\mathsf{Bool}`은 계산할 곳이 없고 서로 다르므로 공통의 식으로 계산될 수도 없다. [11장](chapter-11/index.html#ch11-v2-s5)에서는 병렬 환원으로 합류성을 증명한다. 8장의 검사기는 여전히 걸음 한도를 쓰며 “exhausted”를 돌려줄 수 있다.

과제 4.7에서는 실행에 대해 우주를 구분한다. 우주에서 시작하는 실행 걸음은 없으므로 유한 번 실행해서 도달할 수 있는 식은 그 우주뿐이다. 두 우주의 실행 결과가 같다면 레벨도 같아야 한다. 변환에서는 계산 등식을 거꾸로 쓰거나 식 안쪽에 적용할 수 있다. 우주도 그 우주로 줄어드는 조건식과 변환 관계에 있으므로, 실행에 대한 논증만으로는 변환 아래에서 우주를 구분할 수 없다.

::::proofExercise
*칠판 연습 4.1 (`Has.conv`에 우주 검증 전제가 필요한 이유).* $`\mathsf{Bool} \equiv \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`를 보이는 유도를 구성하고, `Has.conv`에서 셋째 전제 $`\Gamma \vdash B : \mathsf{U}_i`를 빼면 왜 `E.lit true`에 콜론 오른쪽이 타입이 아닌 식을 부여하게 되는지 설명하라.

:::disclosure
증명 개요

1. `Conv.iteTrue`로 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true} \equiv \mathsf{Bool}`이므로 `Conv.symm`을 적용하면 $`\mathsf{Bool} \equiv \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`를 얻는다.
2. `Has.lit`로 $`\vdash \mathsf{true} : \mathsf{Bool}`이 성립하므로, 우주 검증이 없는 변환 규칙은 곧바로 $`\vdash \mathsf{true} : \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`를 결론짓는다.
3. 그러나 `Has.ite`로 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true} : \mathsf{U}_i`를 형성하려면 두 가지가 같은 우주 $`\mathsf{U}_i`에 속해야 하는데, `E.lit true`의 타입은 $`\mathsf{U}_i`가 아니라 $`\mathsf{Bool}`이다. `Has.conv`의 셋째 전제가 이 비적형 도착 타입을 차단한다.
:::
::::

# 4.10 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch04-v2-s10"
number := false
%%%

뒤의 장들은 이 구성 요소를 따로 설명하지 않고 쓴다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * 두 귀납 판단
  * `WF`는 전제에서 `Has`를 쓰고 `Has`는 `WF`를 언급하지 않는다. 그래서 상호 귀납 정의를 거부하는 평범한 `induction`으로 각각에 대해 증명할 수 있다.
  * 4.6
*
  * `Nat` 레벨과 `max`
  * 우주의 레벨은 자연수이고, 곱의 레벨은 `max i j`다.
  * 4.6
*
  * `omega`
  * `Nat`과 `Int` 위의 선형 산술을 증명한다. 변수, `max`, `min`도 다룬다.
  * 4.6
*
  * `decide`
  * `max 0 0 = 0`이나 구문 트리의 부등식 같은 닫힌 결정 가능 명제를 결정 절차로 계산해 증명한다.
  * 4.6, 4.8
*
  * `Type`, `Type u`, `Sort u`
  * Lean의 우주. `Sort 0`은 `Prop`, `Sort (u + 1)`은 `Type u`이고 `Type u : Type (u + 1)`이다. 누적성은 없다.
  * 4.6
*
  * `def T (b : Bool) : Type := …`
  * 큰 제거. 인자에 대한 경우 나눔으로 정의한, 우주로 가는 함수다. Lean은 그 값을 정의상 같음으로 계산한다.
  * 4.8
*
  * `#reduce e`
  * Lean의 정의상 같음으로 계산한 `e`를 출력한다. `(types := true)`를 주면 타입 안까지 계산한다.
  * 4.8
:::

이 장의 연습 시트, 과제 시트와 그 해답은 별도의 Lean 파일이며, 장 아래의 패널에서 볼 수 있다.

규칙은 Samuel Mimram의 _Program = Proof_를 따른다. [§8.1.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374)는 정의상 같음이 왜 필요한지 설명하고, [§§8.1.6–8.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375)은 문맥과 변환의 규칙을, [§8.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=388)는 우주의 계층을 준다. _The Hitchhiker's Guide to Logical Verification_의 4.6절은 한 문법을 쓰는 이유를 말한다. 콜론 오른쪽의 타입도 왼쪽의 항과 같은 타입 체계로 검사해야 한다는 것이다. 같은 책의 12.1절은 Lean의 우주를 설명한다.
