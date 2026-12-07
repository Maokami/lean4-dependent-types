-- English SHA-256: 3cf9aca2bf6ff41697f343b3ef2788c6b27dd28fc40274e658ec2317b19469e0
-- Terminology SHA-256: 1057ac7702312d0e34587b72ba213daf7254e0c227dac68c80d1480ad4759d8f
import VersoManual
import DTBook.Lang.Simple
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "한 걸음 의미론" =>
%%%
tag := "ch22"
file := "chapter-22"
number := false
%%%

# 1.1 신호를 읽는 회로
%%%
tag := "ch22-s1"
number := false
%%%

신호 판독기는 배선이 식으로 주어진 장치다. 1부는 타입 검사를 통과한 프로그램이 실행 중에 막히지 않는지를 묻는다. 이 질문을 하려면 먼저 ‘실행’이 무엇인지 정확히 말해야 한다. 이 장과 다음 두 장의 규칙은 판독기의 이상화된 실행기다. 계산이 한 걸음 가면 무엇이 일어나는지를 규칙으로 말해 두면, 디버거로 프로그램을 따라가듯 사람도 증명도 장치를 한 걸음씩 따라갈 수 있다. 이 장은 가장 작은 회로, 곧 두 리터럴과 두 갈래 스위치로 만든 회로를 다룬다. 2장은 함수를 더하고, 3장은 1부의 질문으로 돌아온다. 서술은 Benjamin Pierce의 _Types and Programming Languages_ 3장을 따른다. [§3.4 “Semantic Styles”와 §3.5 “Evaluation”](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)이 불 조건식 언어에 대해 같은 규칙과 그 결정성을 준다. 귀납 술어와 작은 걸음 의미론은 _The Hitchhiker's Guide to Logical Verification_의 6장과 9장(§6.3, §§9.5–9.6)을 따른다.

장치에는 입력선과 회로가 있다. 입력선은 신호를 싣고, 회로는 장치가 무엇을 출력할지 정한다. 신호는 리터럴 $`\mathsf{true}`와 $`\mathsf{false}`로 쓰고, 회로는 두 갈래 스위치 $`\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e`로 쓴다. 제어선 $`c`가 $`\mathsf{true}`를 실으면 출력은 $`t`에 연결되고, $`\mathsf{false}`를 실으면 $`e`에 연결된다. 제어선 자리에는 아직 값이 정해지지 않은 스위치가 올 수도 있다. 이 책의 입력선은 $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`이고, 처음 다룰 회로는 여기에 인버터를 단 $`\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`이다.

이 회로에는 스위치 둘이 중첩되어 있고, 그중 하나가 먼저 정해져야 한다. 바깥 스위치는 제어선이 아직 스위치인 동안에는 가지를 고를 수 없으므로 안쪽이 먼저 정해진다. 사람에게는 당연한 일이다. 이 장의 질문은 이 일이 규칙 체계에도 똑같이 당연한 이유다. 중첩된 회로가 한 걸음 갈 때 다음 식은 왜 하나로 정해지는가? 답은 세 단계로 구한다. 먼저 한 걸음이 무엇인지 세 규칙으로 정한다(정의 1.1). 다음으로 걸음 뒤에 있는 규칙의 트리를 그려 걸음을 읽는다. 마지막으로 다음 식이 유일하다는 것을 Lean으로 증명한다(정리 1.3). Lean은 이 장에서 처음부터 가르친다.

두 언어가 함께 쓰이므로 구별해 둔다. *대상 언어*는 우리가 연구하는 회로의 언어다. *메타언어*는 그 언어를 연구하는 데 쓰는 언어로, 본문에서는 한국어와 수학, 코드 블록에서는 Lean이다. 회로는 트리를 저장하는 Lean 타입의 값이고, ‘이 회로가 한 걸음 가면 저 회로가 된다’ 같은 회로에 대한 진술은 Lean 명제다. Lean이 회로를 실행하지는 않는다. 어느 스위치가 동작하는지는 우리가 쓰는 규칙이 정한다.

Haskell이나 OCaml 같은 언어로 쓴 짧은 함수형 프로그램을 읽을 수 있다고 가정한다. Lean은 필요한 자리에서 가르치며, 지금까지 소개한 것은 §1.9에 모은다.

# 1.2 구문과 한 걸음
%%%
tag := "ch22-s2"
number := false
%%%

1부의 항은 리터럴, 조건식, 변수, 추상화, 적용으로 만든다. 모듈 `DTBook.Lang.Simple`이 이 항들을 1–3장을 위해 한 번 선언해 두며, 선언은 §1.4에서 보인다. 이 장은 앞의 두 형태만 쓴다.

$$`t\ ::=\ \mathsf{true}\ \mid\ \mathsf{false}\ \mid\ \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`

항 $`t_1`은 *조건*, $`t_2`는 *then 가지*, $`t_3`는 *else 가지*다. *값*은 더 할 일이 남지 않은 항이다. 지금은 두 리터럴이 값이다. 2장(§2.4)에서는 λ-추상화도 값이 된다. 몸에 아직 계산이 남아 있어도 그렇다.

이 장의 판단은 $`t\to_v u`이고, ‘$`t`는 계산이 한 걸음 가면 $`u`가 된다’로 읽는다. 이것은 두 회로에 대한 진술이지 우리가 수행하는 계산이 아니다. 주어진 쌍에 대해 참이거나 거짓일 뿐, 어떤 쌍을 만나게 될지는 말하지 않는다. 아래 첨자 $`v`는 2장의 값 먼저 순서를 뜻한다. 조건식에서는 가지보다 조건을 먼저 계산한다는 뜻일 뿐이다. 2장은 이 관계에 함수 규칙을 더한다. 조건식에 관한 부분도 $`\to_v`로 쓰며, Lean에서는 공유 모듈의 전체 관계 `Step`과 구별하려고 `IfStep`이라 부른다.

*정의 1.1 (조건식의 한 걸음).* 관계 $`t\to_v u`는 아래 세 규칙에 닫힌 가장 작은 관계다.

$$`\dfrac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ e}\;\textsf{If-False}`

$$`\dfrac{c\to_v c'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ \mathsf{if}\ c'\ \mathsf{then}\ t\ \mathsf{else}\ e}\;\textsf{If-Cond}`

‘규칙에 닫힌 가장 작은 관계’란, $`t\to_v u`가 성립하는 것은 맨 아래 줄이 $`t\to_v u`인 규칙 적용의 유한한 트리가 있을 때뿐이라는 뜻이다. 이런 트리를 *유도*라 한다. 규칙은 줄 위의 전제에서 줄 아래의 결론으로 읽는다. 전제가 없는 규칙은 공리이며, 줄 위가 비어 있다.

If-True와 If-False는 계산 규칙이다. 제어선이 리터럴을 싣고 있으므로 스위치는 출력을 고른 가지에 연결하고 다른 가지는 버린다. $`t`와 $`e`는 임의의 항을 나타내며, 버려지는 가지에는 아무 조건도 없다. If-Cond는 천천히 읽어야 하는 규칙이다. (1) 조건 $`c`가 한 걸음 가서 $`c'`가 되면, (2) 조건식 전체도 한 걸음 가서 조건 자리에 $`c'`가 들어간 조건식이 되고, 두 가지는 그대로 남는다. 전제는 부분의 한 걸음이고 결론은 전체의 한 걸음이다. 곧 이 규칙은 조건의 한 걸음을 조건식 전체의 한 걸음으로 올린다.

If-Cond를 보는 다른 방법이 있다. 회로에는 무언가 일어날 수 있는 자리가 많은데, 규칙은 그중 다음 계산이 일어나는 한 자리를 가리킨다. 제어선이 리터럴이 아닌 동안 If-Cond는 조건 자리를 가리키고, 전제가 그 자리에서 일어나는 일을 말한다. 조건이 리터럴이 되면 가리키는 곳이 스위치 자체에 닿아 If-True나 If-False가 동작한다. 가지를 가리키는 규칙은 없다. 다음 걸음이 정해진다는 것은 가리키는 자리가 많아야 하나이고, 그 자리에 맞는 규칙도 많아야 하나라는 뜻이다.

규칙이 말하지 않는 것도 말하는 것만큼 중요하다. 리터럴에는 할 일이 없으므로 리터럴을 위한 규칙은 없다. 가지 안으로 들어가는 규칙도 없다. 그래서 고르지 않은 가지는 아무리 이상해 보여도 계산되지 않는다. 또 $`\to_v`는 함수가 아니라 관계다. 다음 회로가 없는 회로도 있고, 규칙만으로는 다음 회로가 둘 이상이 아니라는 보장도 없다. 앞의 것은 §1.8에서, 뒤의 것은 §1.6에서 다시 다룬다.

# 1.3 손으로 따라간 두 걸음
%%%
tag := "ch22-s3"
number := false
%%%

첫 회로를 계산해 보자. 회로를 $`t_0=\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`로, 입력선이 정해진 뒤의 회로를 $`t_1=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`로 쓴다.

*예 1.1.* 이 회로는 두 걸음 가서 리터럴 $`\mathsf{false}`로 끝난다.

$$`\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{false}`

첫 걸음에서는 입력선이 정해진다. $`m`이 $`\mathsf{true}`가 되고, 그것을 둘러싼 인버터는 그대로다. 둘째 걸음에서는 제어선이 $`\mathsf{true}`인 스위치가 동작해 출력이 then 가지 $`\mathsf{false}`에 연결된다. $`\mathsf{true}`를 받은 인버터는 $`\mathsf{false}`를 내보내므로, 기대한 대로다.

각 걸음은 어느 규칙이 만드는가? $`t_0`의 제어선은 리터럴이 아니라 조건식 $`m`이다. 그래서 If-True도 If-False도 맞지 않고, 유도를 끝낼 수 있는 규칙은 If-Cond뿐이다. $`t_1`의 제어선은 리터럴 $`\mathsf{true}`다. If-True가 적용되고, If-Cond는 걸음 $`\mathsf{true}\to_v c'`을 필요로 하는데 그런 걸음을 주는 규칙은 없다. 두 회로 모두 맞는 규칙은 꼭 하나다. 이것이 우연이 아님은 정리 1.3이 보인다.

첫 걸음의 유도는 다음과 같다. 전제는 입력선의 한 걸음이다. $`m`의 조건이 $`\mathsf{false}`이고 else 가지가 $`\mathsf{true}`이므로, 이 걸음은 공리 If-False의 사례다.

$$`\dfrac{\dfrac{}{m\ \to_v\ \mathsf{true}}\;\textsf{If-False}}{\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}}\;\textsf{If-Cond}`

유도를 잎에서부터 읽어 보자. 실제로 계산이 일어나는 곳은 잎뿐이다. 안쪽 스위치 $`m`은 조건이 $`\mathsf{false}`이므로 else 가지 $`\mathsf{true}`를 고른다. 그 아래의 If-Cond는 아무것도 계산하지 않는다. 결과를 바깥 스위치의 조건 자리로 옮기고 가지는 그대로 둘 뿐이다. §1.2에서 말한 ‘가리키는 자리’는 유도의 뿌리에서 잎까지 내려가는 경로다. 둘째 걸음에는 전제가 전혀 필요 없다.

$$`\dfrac{}{t_1\ \to_v\ \mathsf{false}}\;\textsf{If-True}`

유도는 증거다. 판단 $`t_0\to_v t_1`은 하나의 진술이고, 그 트리는 세 규칙을 아는 사람이면 누구나 한 줄씩 확인할 수 있는 증명이다. 다음 절들에서는 이런 증거를 Lean으로 만든다. 확인은 Lean이 한다. 그런 다음 모든 유도에 대한 진술을 한꺼번에 증명한다.

# 1.4 규칙을 Lean의 귀납 술어로
%%%
tag := "ch22-s4"
number := false
%%%

모듈 `DTBook.Lang.Simple`은 1부의 항을 선언한다. 아래 선언은 거기서 가져온 것이며 `deriving` 절과 주석은 뺐다.

```
inductive Tm where
  | lit (b : Bool)
  | ite (c t e : Tm)
  | var (i : Nat)
  | lam (body : Tm)
  | app (f a : Tm)
```

`inductive` 선언은 생성자를 나열해 타입을 만든다. 각 생성자는 받는 인자도 함께 적는다. `Tm.lit`은 Lean의 `Bool` 하나를, `Tm.ite`는 항 셋을 받는다. 이 타입의 값은 생성자로 만들 수 있는 것뿐이고, 서로 다른 생성자로 만든 값은 서로 다르다. `Tm.lit true`는 `Tm.lit false`도 아니고 `Tm.ite`도 아니다. 모든 값이 어떤 생성자로 만들어졌다는 것과, 서로 다른 생성자는 서로 다른 값을 준다는 것이 아래 `cases`와 `induction`의 원리다. `Tm.lit false`는 Lean 값 `false : Bool`을 담은 대상 언어의 트리라는 점을 눈여겨보자. `Tm.ite c t e`를 쓰면 트리가 만들어질 뿐 계산은 일어나지 않는다. 생성자 `Tm.var`, `Tm.lam`, `Tm.app`은 2장을 위한 것이며, 이 장은 §1.8까지 쓰지 않는다. 이 모듈은 입력선에도 `m`이라는 이름을 붙여 둔다. 첫 블록에서 예 1.1의 두 회로에 이름을 붙이고, `m`이라는 이름이 그 트리와 같은지 확인한다.

```lean
namespace Simple

example :
    m = Tm.ite (Tm.lit false) (Tm.lit false)
      (Tm.lit true) :=
  rfl

def nestedIf : Tm := Tm.ite m (Tm.lit false) (Tm.lit true)

def reducedIf : Tm :=
  Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true)
```

키워드 `def`는 항에 이름을 붙인다. `example`의 증명 `rfl`은 정의를 펼친 뒤 Lean이 양변을 같다고 볼 수 있는 등식 `a = b`를 증명한다. 여기서는 `m`을 펼친다.

정의 1.1의 세 규칙은 하나의 귀납 술어가 된다. *술어*는 `Prop`, 곧 명제의 타입으로 가는 함수다. `IfStep : Tm → Tm → Prop`은 회로 둘을 받아 ‘앞의 것이 한 걸음에 뒤의 것이 된다’는 명제를 돌려준다. 생성자 하나가 규칙 하나다. 마지막 화살표 앞의 인자가 전제이고, 결과가 결론이며, 전제가 없는 생성자는 공리다. `IfStep t u`의 증명은 생성자로 만든 값이고, 그것이 곧 유도다. §1.3의 트리는 생성자를 중첩해 적용한 것이다.

```lean
inductive IfStep : Tm → Tm → Prop where
  | iteTrue : IfStep (Tm.ite (Tm.lit true) t e) t
  | iteFalse : IfStep (Tm.ite (Tm.lit false) t e) e
  | iteCond : IfStep c c' →
      IfStep (Tm.ite c t e) (Tm.ite c' t e)
```

정의 1.1과의 대응은 일대일이다. `iteTrue`가 If-True, `iteFalse`가 If-False, `iteCond`가 If-Cond다. `t`, `e`, `c`, `c'`는 선언하지 않았다. Lean은 시그니처에 나온, 묶이지 않은 소문자 이름을 암시적 인자로 만든다. 그래서 `iteTrue`는 ‘모든 항 `t`와 `e`에 대해’라는 뜻이 되며, 종이 규칙의 도식 문자와 같은 역할을 한다. `IfStep`은 `inductive`로 선언했으므로 생성자에 닫힌 가장 작은 술어다. 이것이 ‘규칙에 닫힌 가장 작은 관계’의 뜻이다. `IfStep t u`의 증명이 있는 것은 유한 개의 생성자로 그것을 만들 수 있을 때뿐이다. 다음 절들의 경우 나누기와 귀납이 이 사실에 근거한다.

왜 다음 회로를 돌려주고 없으면 `none`을 돌려주는 함수 `step : Tm → Option Tm`이 아니라 관계로 쓸까? 이 세 규칙이라면 함수로도 충분하다. 관계를 고르는 것은 다음에 하려는 말 때문이다. 함수는 결과가 많아야 하나라고 이미 정해 놓았다. 관계로 쓰면 그것을 정리로 진술하고 증명할 수 있고, 잘못된 규칙이 어디서 그것을 깨는지도 볼 수 있다. 또 관계에서는 겹치는 규칙이 서로 다른 생성자로 드러난다. 함수는 가지의 순서로 겹침을 해소해 버린다. 관계는 규칙이 없는 항과 규칙이 둘인 항을 모두 말할 수 있다. 2장은 규칙을 더 보태는데, 술어에서는 생성자가 더 늘 뿐이다.

증명하기 전에 진술을 먼저 적어 두면 좋다. Lean은 증명 자리에 자리표시자 `sorry`를 둔 정리를 받아 주고 경고만 낸다. 그래서 `sorry`로 끝나는 진술의 파일은 Lean이 진술의 형식을 이미 검사해 준 할 일 목록이 된다. _The Little Typer_의 언어 Pie도 두 단계를 이렇게 나눈다. `claim`이 타입을 진술하고 `define`이 항을 준다. 예 1.1의 첫 걸음은 아래 진술이다. 키워드 `theorem`은 진술과 증명에 이름을 붙이고, `example`은 이름 없이 같은 일을 한다.

```lean -keep
theorem stepNested : IfStep nestedIf reducedIf := sorry
```

이 책의 시트에 있는 모든 문제가 이 모양이다. `sorry`로 끝나는 진술이 주어지고, 그것을 증명으로 바꾼다.

# 1.5 뒤로 가는 증명
%%%
tag := "ch22-s5"
number := false
%%%

`IfStep nestedIf reducedIf`를 증명하려면 유도를 만들어야 하고, 방법은 두 가지다. 항 자체를 쓸 수 있다. 생성자를 중첩해 적용하면 §1.3의 트리를 잎에서 뿌리로 읽는 셈이다. 아니면 진술에서 거꾸로 갈 수 있다. 유도를 끝낼 수 있는 규칙을 고르고, 적용하고, 남은 전제를 증명한다. 두 번째가 *전술 증명*이며 `by`로 시작한다. Lean은 매 시점에 *목표*를 보여 준다. 아직 증명할 명제와 쓸 수 있는 가정이다. 먼저 필요한 전술은 둘이다. `apply r`는 규칙 `r`의 결론이 목표와 맞으면 목표를 그 규칙의 전제로 바꾼다. `exact e`는 타입이 목표인 항 `e`로 목표를 닫는다.

```lean
theorem stepNested : IfStep nestedIf reducedIf := by
  apply IfStep.iteCond
  exact IfStep.iteFalse

theorem stepReduced : IfStep reducedIf (Tm.lit false) := by
  exact IfStep.iteTrue
```

처음에 `stepNested`의 목표는 `IfStep nestedIf reducedIf`다. 이것을 `iteCond`의 결론 `IfStep (Tm.ite c t e) (Tm.ite c' t e)`와 맞춰 보려고 Lean은 `nestedIf`와 `reducedIf`를 펼친다. 그러면 `c := m`, `t := Tm.lit false`, `e := Tm.lit true`, `c' := Tm.lit true`임을 알게 되고, `apply`는 규칙의 전제인 목표 `IfStep m (Tm.lit true)` 하나를 남긴다. 다음으로 `exact IfStep.iteFalse`의 결론은 `IfStep (Tm.ite (Tm.lit false) t e) e`인데, Lean이 `m`을 펼치면 `t := Tm.lit false`, `e := Tm.lit true`일 때 이것이 그 목표와 같다. 남는 목표가 없으므로 증명이 끝난다. 둘째 정리는 전제가 없는 유도이므로 `exact` 하나로 충분하다.

같은 유도를 항 하나로 쓰면 `IfStep.iteCond IfStep.iteFalse`다. 규칙은 전제의 유도를 받아 결론의 유도를 돌려주는 함수다. 스크립트와 항은 같은 값을 만들고 Lean은 같은 규칙으로 그것을 검사하므로, 전술이 믿음을 더하지는 않는다. 전술 증명은 목표를 보면서 항을 구성하는 방법이다.

항과 스크립트의 차이는 순수하게 논리적인 진술에서도 나타난다. 함의 `A → B`는 `A`의 증명을 `B`의 증명으로 보내는 함수이고, `fun g f a => e`는 인자 셋을 받는 함수를 쓰는 Lean의 표기다. `B`가 `C`를 함의하고, `A`가 `B`를 함의하고, `A`가 성립한다고 하자. 항으로는 `f`를 적용한 결과에 `g`를 적용한다. 스크립트로는 `C`에서 거꾸로 간다.

```lean
example {A B C : Prop} : (B → C) → (A → B) → A → C :=
  fun g f a => g (f a)

example {A B C : Prop} : (B → C) → (A → B) → A → C := by
  intro g f a
  apply g
  apply f
  exact a
```

중괄호는 `A`, `B`, `C`를 암시적으로 만들어 Lean이 추론하게 한다. 항에서는 인자가 `g`, `f`, `a` 순서로 오지만 쓰이는 순서는 `a`, `f`, `g`다. 스크립트에서 `intro g f a`는 가정 셋을 문맥으로 옮기고 목표 `C`를 남긴다. `apply g`는 목표를 `B`로, `apply f`는 `A`로 바꾸고, `exact a`가 그것을 닫는다. 앞에서 `apply IfStep.iteCond`가 한 일이 이것이다. 전제가 있는 생성자는 함수이고, 그것을 목표에 거꾸로 적용하면 전제가 새 목표로 남는다. 스크립트는 §1.3의 유도를 뿌리에서부터 읽는다. 유도를 끝내는 규칙을 먼저 고르고, 그 전제가 남은 일이다.

거꾸로 가는 증명으로 어떤 일이 불가능하다는 것도 보일 수 있다. 리터럴에서 나가는 걸음이 있다면 세 규칙 중 하나로 끝나야 하는데, 어느 규칙이든 출발점이 조건식이다.

*보조정리 1.2 (리터럴은 걸음이 없다).* 모든 불 값 $`b`와 모든 항 $`u`에 대해, 리터럴 $`b`에서 나가는 걸음 $`b\to_v u`의 유도는 없다.

*증명.* 세 규칙의 결론의 출발점은 모두 조건식이고, 리터럴은 조건식이 아니다. 따라서 $`b\to_v u`의 유도를 끝낼 수 있는 규칙은 없다. $`\square`

```lean
theorem IfStep.lit_no_step : ¬ IfStep (Tm.lit b) u := by
  intro h
  cases h
```

부정 `¬ P`는 `P → False`를 뜻한다. 그래서 `intro h`는 유도 `h : IfStep (Tm.lit b) u`를 가정하고 목표 `False`를 남긴다. 전술 `cases h`가 *역전*이다. `IfStep`의 생성자 중 `h`를 만들 수 있었던 것을 하나씩 살펴 그 결론을 `h`의 인덱스와 맞춰 보고, 맞는 생성자마다 경우를 하나 남긴다. 세 결론은 모두 `Tm.ite`로 시작하고 `h`의 출발점은 `Tm.lit`으로 시작하며, 서로 다른 생성자는 서로 다른 항을 주므로 맞는 경우가 없다. 그래서 `cases`가 목표를 닫는다. 역전은 논리에 덧붙인 규칙이 아니다. ‘규칙에 닫힌 가장 작은 관계’라는 정의의 내용 그 자체다. 모든 유도는 규칙 중 하나로 끝난다.

같은 증명을 항으로는 `fun h => nomatch h`로 쓸 수 있다. `nomatch h`는 경우가 하나도 없는 경우 나누기다. 서로 다른 생성자가 서로 다른 항을 준다는 원리는 거짓인 등식에서 목표를 닫는 데도 쓰이며, 이것이 `contradiction`의 일이다.

```lean
example : Tm.lit true ≠ Tm.lit false := by
  intro h
  contradiction

example : Tm.lit true ≠ Tm.ite m m m := by
  intro h
  contradiction
```

두 예에서 `intro h`는 등식을 가정한다. `a ≠ b`는 `a = b → False`를 뜻하기 때문이다. `contradiction`은 성립할 수 없는 가정을 찾는데, 여기서는 서로 다른 생성자로 시작하는 두 트리 사이의 등식이다. `P`와 `¬ P`가 함께 가정에 있을 때도 목표를 닫는다.

# 1.6 결정성
%%%
tag := "ch22-s6"
number := false
%%%

정의 1.1의 규칙에는 다음 회로가 유일하다는 보장이 딸려 있지 않다. 결정성은 어떤 규칙을 갖느냐에 달려 있고, 무해해 보이는 규칙 하나가 결정성을 깨뜨릴 수 있다. 회로가 어디서나 계산된다고 생각하는 설계자는 then 가지 안에서도 동작하는 규칙을 더하고 싶을 수 있다.

$$`\dfrac{t\to_v t'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ \mathsf{if}\ c\ \mathsf{then}\ t'\ \mathsf{else}\ e}\;\textsf{If-Then}`

$`s=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`라 하고 회로 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ s\ \mathsf{else}\ \mathsf{false}`를 보자. If-True에 따르면 이 회로는 한 걸음에 $`s`가 된다. If-Then에, If-False가 주는 걸음 $`s\to_v\mathsf{true}`를 넣으면 한 걸음에 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`도 된다. 두 회로는 서로 다르므로 다음 회로가 더는 하나로 정해지지 않는다. 둘 다 한 걸음 더 가면 $`\mathsf{true}`에 이르지만, 그것은 따로 논증해야 한다. 이 계산을 Lean으로 확인한다. 규칙을 하나 더한 관계의 사본을 따로 만들어 자기 이름공간에 두면 진짜 관계와 헷갈리지 않는다.

```lean
namespace Faulty

inductive BranchStep : Tm → Tm → Prop where
  | iteTrue : BranchStep (Tm.ite (Tm.lit true) t e) t
  | iteFalse : BranchStep (Tm.ite (Tm.lit false) t e) e
  | iteCond : BranchStep c c' →
      BranchStep (Tm.ite c t e) (Tm.ite c' t e)
  | iteThen : BranchStep t t' →
      BranchStep (Tm.ite c t e) (Tm.ite c t' e)

def branchy : Tm :=
  Tm.ite (Tm.lit true)
    (Tm.ite (Tm.lit false) (Tm.lit false) (Tm.lit true))
    (Tm.lit false)

theorem branch_left : BranchStep branchy
    (Tm.ite (Tm.lit false) (Tm.lit false) (Tm.lit true)) :=
  BranchStep.iteTrue

theorem branch_right : BranchStep branchy
    (Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)) :=
  BranchStep.iteThen BranchStep.iteFalse

theorem branch_not_deterministic :
    ¬ (∀ t u v,
        BranchStep t u → BranchStep t v → u = v) := by
  intro h
  cases h branchy _ _ branch_left branch_right

end Faulty
```

`branch_not_deterministic`의 증명은 같은 항에서 나가는 두 걸음이 언제나 같다고 가정하고, 그 가정을 위의 두 걸음에 적용해, 서로 다른 두 트리 사이의 등식을 얻은 뒤 `cases`로 반박한다. `IfStep`의 모든 유도는 §1.8의 귀납에 따라 `BranchStep`의 유도이기도 하므로, 이 실수는 유도를 더하기만 하고 빼지는 않는다. 그래서 몇 가지 예로는 결정성을 확정할 수 없고, 모든 유도에 대한 증명이 필요하다.

*정리 1.3 (한 걸음의 결정성).* 모든 항 $`t`, $`u`, $`v`에 대해, $`t\to_v u`이고 $`t\to_v v`이면 $`u=v`이다.

이 정리는 유도 둘을 가정으로 갖는다. 다음 회로가 있다면 그것은 유일하다고 말할 뿐, 다음 회로가 있다고 말하지는 않는다. 증명은 첫 유도에 대한 귀납이고, 둘째 도착점은 일반화한다.

*증명.* $`t\to_v u`의 유도에 대한 귀납으로, 모든 $`v`에 대해 $`t\to_v v`이면 $`u=v`임을 증명한다. 유도에 대한 귀납을 규칙 귀납이라고도 하며, 트리가 만들어지는 과정에 대한 귀납이다. 각 규칙에 대해, 그 규칙으로 끝나는 유도에서 주장을 증명한다. 이때 전제의 유도에 대한 주장, 곧 *귀납가정*을 쓸 수 있다. $`v`에 대한 양화는 주장 안에 들어간다. If-Cond의 경우 둘째 유도는 자기 도착점을 가진 조건의 걸음을 내놓는다. 귀납 전에 $`v`를 고정해 버리면 귀납가정은 그 $`v`에 대해서만 말하게 되어 쓸 수 없다. 모든 경우에 둘째 유도를 보조정리 1.2에서처럼 역전한다.

*경우 If-True.* 항은 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ a\ \mathsf{else}\ b`이고 $`u=a`이다. 둘째 유도는 If-False로 끝날 수 없다. If-False의 조건은 $`\mathsf{false}`이기 때문이다. If-True로 끝나면 $`v=a=u`이다. If-Cond로 끝나면 그 전제는 걸음 $`\mathsf{true}\to_v c'`인데, 이것은 보조정리 1.2가 배제한다.

*경우 If-False.* 항은 $`\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ a\ \mathsf{else}\ b`이고 $`u=b`이다. 앞의 경우와 대칭이다.

*경우 If-Cond.* 항은 $`\mathsf{if}\ c\ \mathsf{then}\ a\ \mathsf{else}\ b`이고, 도착점은 $`u=\mathsf{if}\ c'\ \mathsf{then}\ a\ \mathsf{else}\ b`이며, 전제는 걸음 $`c\to_v c'`이고 귀납가정은 ‘$`c`에서 나가는 모든 걸음은 $`c'`에 닿는다’이다. 둘째 유도가 If-True나 If-False로 끝나면 $`c`는 리터럴이고, 전제 $`c\to_v c'`는 리터럴에서 나가는 걸음이므로 보조정리 1.2가 배제한다. If-Cond로 끝나면 그 전제는 걸음 $`c\to_v c''`이고 $`v=\mathsf{if}\ c''\ \mathsf{then}\ a\ \mathsf{else}\ b`이다. 귀납가정이 $`c''=c'`을 준다. 두 규칙 모두 가지 $`a`와 $`b`를 그대로 두므로 $`v=u`이다. $`\square`

두 유도가 서로 다른 규칙으로 끝나는 세 경우는 계산 규칙과 If-Cond가 겹치는 경우이고, 보조정리 1.2가 그 모두를 배제한다. ‘리터럴을 가리키는 규칙은 없다’는 말의 내용이 이것이 전부다. 잘못된 규칙이 있으면 같은 증명이 꼭 한 곳에서 깨진다. If-True의 경우에서 둘째 유도가 If-Then으로 끝나면 그 전제 $`a\to_v a'`은 임의의 항인 then 가지 $`a`에 대한 것이며, 보조정리 1.2는 이것에 대해 아무 말도 하지 않는다.

증명이 짧으므로 Lean 판본을 본문에 두고 경우를 하나씩 따라간다.

```lean
theorem ifStep_deterministic {t u v : Tm}
    (hu : IfStep t u) (hv : IfStep t v) : u = v := by
  induction hu generalizing v with
  | iteTrue =>
    cases hv with
    | iteTrue => rfl
    | iteCond h => exact absurd h IfStep.lit_no_step
  | iteFalse =>
    cases hv with
    | iteFalse => rfl
    | iteCond h => exact absurd h IfStep.lit_no_step
  | iteCond h ih =>
    cases hv with
    | iteTrue => exact absurd h IfStep.lit_no_step
    | iteFalse => exact absurd h IfStep.lit_no_step
    | iteCond k =>
      cases ih k
      rfl
```

헤더에서 중괄호 `{t u v : Tm}`는 암시적 인자를 선언하고, 괄호 `(hu : …)`와 `(hv : …)`는 두 유도다. 증명에서 가리킬 수 있도록 이름을 붙였다. 전술 `induction hu generalizing v with`는 `hu`에 대한 귀납을 시작한다. 절 `generalizing v`는 먼저 `v`와 그것을 언급하는 모든 가정, 여기서는 `hv`를 목표 안으로 되돌려 놓는다. 그래서 귀납가정 `ih`는 ‘모든 `v`에 대해 `c`에서 `v`로 가는 걸음은 `c'`에 닿는다’는 뜻이 된다. `with` 뒤에는 생성자마다 그 이름으로 대안이 하나씩 오고, 그 생성자가 묶는 인자의 이름이 이어진다. `iteCond h ih`에서 `h`는 전제이고 `ih`는 그 귀납가정이다. 각 대안에서 `cases hv with`가 둘째 유도를 역전한다. 일어날 수 없는 대안은 적지 않으며, 필요 없는 대안을 적으면 Lean이 오류를 낸다. 항 `absurd h IfStep.lit_no_step`은 유도 `h`와 그런 유도가 있을 수 없다는 증명을 합쳐 어떤 목표든 증명한다. 보조정리 1.2를 쓰는 자리다. 마지막 경우의 목표는 `Tm.ite c' t e = Tm.ite c'' t e`이고 `ih k : c' = c''`이다. 전술 `cases ih k`는 이 등식으로 한쪽을 다른 쪽으로 바꾸고, 남은 것은 `rfl`이 증명한다.

# 1.7 역전 규칙과 simp
%%%
tag := "ch22-s7"
number := false
%%%

§1.5와 §1.6의 경우 나누기는 Lean에 맡길 수 있다. *역전 보조정리*는 어떤 모양의 결론으로 끝날 수 있는 유도를 동치 하나로 말해 준다. 전술 `simp`는 더 적용할 수 없을 때까지 목표를 등식과 동치로 다시 쓰고, `@[simp]`를 붙인 보조정리는 그 기본 집합에 들어간다. 알맞은 역전 보조정리에 이 표시를 붙여 두면, `simp`가 구체적인 회로에서 정의 1.1의 규칙을 끝까지 따라간다.

```lean
@[simp] theorem IfStep.lit_iff :
    IfStep (Tm.lit b) u ↔ False := by
  apply Iff.intro
  · intro h
    exact absurd h IfStep.lit_no_step
  · intro h
    cases h

@[simp] theorem IfStep.true_iff :
    IfStep (Tm.ite (Tm.lit true) t e) u ↔ u = t := by
  apply Iff.intro
  · intro h
    cases h with
    | iteTrue => rfl
    | iteCond h' => exact absurd h' IfStep.lit_no_step
  · intro h
    cases h
    exact IfStep.iteTrue

@[simp] theorem IfStep.false_iff :
    IfStep (Tm.ite (Tm.lit false) t e) u ↔ u = e := by
  apply Iff.intro
  · intro h
    cases h with
    | iteFalse => rfl
    | iteCond h' => exact absurd h' IfStep.lit_no_step
  · intro h
    cases h
    exact IfStep.iteFalse

@[simp] theorem IfStep.cond_iff :
    IfStep (Tm.ite c t e) (Tm.ite c' t e) ↔
      IfStep c c' := by
  apply Iff.intro
  · intro h
    cases h with
    | iteCond h' => exact h'
  · intro h
    exact IfStep.iteCond h

@[simp] theorem IfStep.nested_lit_iff :
    IfStep (Tm.ite (Tm.ite a b c) t e) (Tm.lit d) ↔
      False := by
  apply Iff.intro
  · intro h
    cases h
  · intro h
    cases h
```

다섯 보조정리는 차례로 이렇게 말한다. 리터럴에서는 걸음이 없다. 조건이 $`\mathsf{true}`인 조건식은 then 가지로 가고 다른 곳으로는 가지 않는다. $`\mathsf{false}`와 else 가지도 마찬가지다. 두 가지를 그대로 두는 걸음은 조건의 걸음에서 온다. 조건이 조건식인 조건식은 리터럴로 가지 않는다. 둘째와 셋째는 자기 모양에 대해 정리 1.3을 담고 있다. 등식 `u = t`가 다른 도착점을 남기지 않기 때문이다. 증명마다 방향이 둘이다. 전술 `apply Iff.intro`는 방향마다 목표를 하나씩 남기고, 글머리 `·`는 그 아래 들여쓴 블록이 닫을 때까지 남은 첫 목표에 집중한다. 글머리 블록이 목표를 열어 둔 채 끝나면 Lean이 오류를 낸다. `true_iff`의 둘째 방향은 `h : u = t`를 가정하고 `cases h`로 `u`를 `t`로 바꾼다. 그러면 목표가 공리가 된다.

이 보조정리들이 있으면 `simp`는 `apply`가 한 것처럼 뿌리부터 §1.3의 유도를 스스로 찾는다. 펼칠 정의는 이름으로 적어 준다. `simp`는 적어 준 정의만 펼치기 때문이다.

```lean
example : IfStep nestedIf reducedIf := by
  simp [nestedIf, reducedIf, m]

example : ¬ IfStep reducedIf (Tm.lit true) := by
  simp [reducedIf]

example : ¬ IfStep nestedIf (Tm.lit false) := by
  simp [nestedIf, m]
```

첫 예에서 `cond_iff`가 목표를 `IfStep m (Tm.lit true)`로 바꾸고, `false_iff`가 `Tm.lit true = Tm.lit true`로 바꾸며, `simp`가 그것을 `rfl`로 닫는다. 둘째 예에서 `true_iff`는 `Tm.lit true = Tm.lit false`를 주고, 두 트리가 서로 다른 생성자로 시작하므로 `simp`는 이 등식이 거짓임을 안다. 셋째 예에서 `nested_lit_iff`가 목표를 `¬ False`로 다시 쓴다. 경우 나누기를 손으로 쓸 필요가 없다.

펼침은 어디서 멈출까? 맞는 보조정리가 없는 곳에서 멈춘다. 조건이 모르는 항 `c`, 곧 메타언어의 변수라면 다섯 보조정리 어느 것도 좌변이 목표와 맞지 않아 `simp`가 할 수 있는 일이 없다.

```lean -keep +error
example (c t e : Tm) : IfStep (Tm.ite c t e) e := by
  simp
```

오류 ‘`simp` made no progress’는 옳은 답이다. 이 회로가 `e`로 가는 것은 제어선이 $`\mathsf{false}`일 때뿐인데, 목표는 `c`에 대해 아무 말도 하지 않는다. 빠진 사실을 주면 `simp`가 그것으로 다시 쓰고 계속 나아간다.

```lean
example (c t e : Tm) (hc : c = Tm.lit false) :
    IfStep (Tm.ite c t e) e := by
  simp [hc]
```

이 도구에는 주의할 점이 셋 있다. `@[simp]`를 붙인 보조정리는 가정이 아니라 증명한 것이어야 한다. 증명하지 않은 다시 쓰기는 이후의 모든 `simp` 증명을 그 보조정리만큼 못 믿게 만든다. simp 보조정리는 더 단순한 쪽으로 다시 써야 한다. 위의 보조정리는 모두 항의 걸음을 그 부분에 대한 진술이나 등식으로 바꾸므로 `simp`가 구체적인 회로에서 끝난다. 반면 `IfStep t u ↔ IfStep t' u`처럼 `t'`가 더 큰 보조정리는 끝없이 돈다. 마지막으로 `simp` 증명은 읽을 수 있는 유도를 남기지 않는다. 걸음 하나를 이해하려면 §1.5의 명시적 증명이 낫고, 진술이 성립하는지만 알고 싶을 때 `simp`를 쓴다.

# 1.8 막힌 항과 다음 장
%%%
tag := "ch22-s8"
number := false
%%%

이 장의 회로는 입력선이 납땜되어 있다. $`m`이 항의 일부다. 입력이 나중에 들어오는 장치는 함수 $`\lambda x.\,t`이고, 입력에 적용한 것이 $`(\lambda x.\,t)\ a`다. 2장이 둘을 소개한다. 문법 `Tm`에는 이미 둘이 있다. `Tm.lam`은 함수의 몸을 받고 그 안에서 인자는 변수 `Tm.var 0`이며, `Tm.app`은 함수를 인자에 적용한다. 항등 함수를 신호 $`\mathsf{true}`에 적용한 것은 `Tm.app (Tm.lam (Tm.var 0)) (Tm.lit true)`다. 이 장의 규칙은 이런 항에 대해 아무 말도 하지 않으며, 그 항에서 출발하는 유도가 없음을 Lean이 확인해 준다.

```lean
example :
    ¬ IfStep (Tm.app (Tm.lam (Tm.var 0)) (Tm.lit true)) u :=
  fun h => nomatch h
```

이 항은 리터럴이 아닌데도 적용되는 규칙이 없다. §1.2에서 우리가 한 단순화가 여기서 드러난다. ‘적용되는 규칙이 없다’는 말이 ‘끝났다’는 뜻처럼 보였다. 리터럴에서는 보조정리 1.2에 따라 그렇다. 이 적용에서는 그렇지 않다. $`(\lambda x.\,x)\ \mathsf{true}`에는 아직 할 일이 남아 있기 때문이다. 2장이 그 일을 하는 규칙을 더하고, §3.1이 이 차이에 이름을 붙인다. *막힌 항*은 값이 아니면서 한 걸음도 갈 수 없는 항이다. 공유 모듈에는 이미 전체 관계 `Step`이 있고, 그 규칙에 우리 규칙이 들어 있다. 다음 정리는 이 장의 모든 걸음이 전체 관계의 걸음임을 확인한다. 그래서 2장이 규칙을 더해도 여기서 유도에 대해 증명한 것은 사라지지 않는다.

```lean
theorem IfStep.toStep (h : IfStep t u) : Step t u := by
  induction h with
  | iteTrue => exact Step.iteTrue
  | iteFalse => exact Step.iteFalse
  | iteCond _ ih => exact Step.iteCond ih
```

이것은 `generalizing` 없는 귀납이다. 따로 고려할 둘째 유도가 없기 때문이다. 같은 세 줄짜리 귀납으로 `IfStep`의 모든 유도가 §1.6의 잘못된 관계 `Faulty.BranchStep`의 유도이기도 함을 보일 수 있다.

§1.3에서처럼 정의를 경계에서 시험해 보자.

*한 걸음은 한 걸음이다.* 첫 회로가 한 걸음에 $`\mathsf{false}`에 이르는가? 곧 $`t_0\to_v\mathsf{false}`가 성립하는가? 그 유도는 출발점이 $`t_0`인 규칙으로 끝나야 한다. If-True와 If-False는 조건이 리터럴이어야 하는데 $`t_0`의 조건은 $`m`이다. If-Cond의 도착점은 조건식이고 $`\mathsf{false}`는 조건식이 아니다. 그래서 마지막에 놓을 수 있는 규칙이 없고, 예 1.1의 두 걸음을 하나로 합칠 수 없다. §1.5의 역전은 이것을 따로 알려 주지 않아도 찾아낸다.

```lean
example : ¬ IfStep nestedIf (Tm.lit false) := by
  intro h
  cases h
```

*리터럴이 끝이다.* 보조정리 1.2에 따라 $`\mathsf{false}`에서 나가는 걸음은 없다. 자기 자신으로 가는 걸음도 없다. 그래서 예 1.1의 실행은 거기서 멈춘다.

*고르지 않은 가지는 계산되지 않는다.* 가지 안으로 들어가는 규칙이 없으므로 가지에는 무엇이든, 아무도 계산할 수 없는 항까지도 들어 있을 수 있다. 회로는 그것을 보지도 않고 걸음을 간다.

```lean
example : IfStep
    (Tm.ite (Tm.lit true) (Tm.lit false)
      (Tm.app (Tm.lit true) (Tm.lit true)))
    (Tm.lit false) :=
  IfStep.iteTrue
```

else 가지는 리터럴에 리터럴을 적용한 것으로 말이 되지 않지만, 들여다보지도 않고 버려진다. 항이 말이 되는지는 타입(2·3장)의 문제이지 걸음의 문제가 아니다.

*불 값이 아닌 제어선.* 회로 $`\mathsf{if}\ (\lambda x.\,x)\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`에는 걸음이 없다. 조건이 리터럴이 아니고, 걸음도 가지 않는다. 규칙은 불평하지 않고 멈춘다. 이런 제어선을 막는 것은 2장 타입 체계의 일이다. 후보인 두 규칙이 모두 실패한다는 것을 Lean은 안다. If-True와 If-False는 리터럴을 필요로 하고, If-Cond는 함수의 걸음을 필요로 하는데 함수에는 걸음이 없다.

```lean
example : ¬ IfStep
    (Tm.ite (Tm.lam (Tm.var 0)) (Tm.lit false)
      (Tm.lit true)) u := by
  intro h
  cases h with
  | iteCond h' => cases h'

end Simple
```

이 장에서는 증명한 것보다 더 많은 것이 참이다. 리터럴과 조건식으로 만든 회로는 리터럴이거나 한 걸음 간다. 조건이 리터럴이면 If-True나 If-False가 적용되고, 아니면 귀납에 따라 조건이 한 걸음 가며 If-Cond가 그것을 올린다. 또 이런 회로에서 출발하는 걸음의 열은 모두 유한하다. 걸음마다 회로가 엄격히 작아지기 때문이다. 두 주장 모두 회로의 구조에 대한 귀납이면 되는데, 여기서는 증명하지 않는다. 앞의 것은 3장 진행 정리에서 함수가 없는 부분이다. 함수가 있으면 둘째 주장은 더 이상 참이 아니다. 2장의 규칙에서는 항 $`(\lambda x.\,x\ x)\ (\lambda x.\,x\ x)`가 한 걸음에 자기 자신이 되고, 이것이 끝없이 되풀이된다. 타입 검사기는 이런 항을 막지만, 타입이 맞는 모든 닫힌 항이 값에 이른다는 것을 증명하려면 구조적 귀납법 이상이 필요하다. 타입에 대한 재귀로 귀납가정을 강화하는 논리 관계가 필요하며, §3.8의 심화가 이것을 다룬다. 다음 장은 함수를 더하고, 함수와 함께 인자를 변수에 대입할 때 엉뚱한 것을 포획하지 않으려면 어떻게 해야 하는가 하는 질문을 더한다.

# 1.9 이 장에서 새로 나온 Lean 구성 요소
%%%
tag := "ch22-s9"
number := false
%%%

뒤의 장들은 이 구성 요소를 따로 설명하지 않고 쓴다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `inductive T where | c …`
  * 생성자를 나열해 타입을 선언한다. 이 타입의 값은 생성자가 만드는 트리뿐이다.
  * 1.4
*
  * `inductive P : A → B → Prop where`
  * 규칙으로 술어를 선언한다. 생성자는 규칙, 인자는 전제, 증명은 유도다.
  * 1.4
*
  * `def`, `theorem`, `example`
  * 항에 이름을 붙인다. 진술을 세우고 증명한다. 이름 없이 같은 일을 한다.
  * 1.4
*
  * `sorry`
  * 자리표시 증명이며 Lean이 경고를 낸다. 시트의 진술이 이것으로 끝난다.
  * 1.4
*
  * `rfl`
  * 정의를 펼친 뒤 양변이 같은 등식을 증명한다.
  * 1.4
*
  * `by`
  * 전술 증명을 시작한다. Lean은 전술마다 목표를 보여 준다.
  * 1.5
*
  * `intro`, `apply`, `exact`
  * 가정을 문맥으로 옮긴다. 목표를 규칙의 전제로 바꾼다. 항으로 목표를 닫는다.
  * 1.5
*
  * `cases h`, `cases h with | c x => …`
  * 역전. `h`를 만들 수 있는 생성자마다 경우가 하나다. 등식에도 쓸 수 있다.
  * 1.5
*
  * `contradiction`, `nomatch h`
  * 거짓인 등식이나 `P`와 `¬ P`에서 목표를 닫는다. 경우가 없는 경우 나누기다.
  * 1.5
*
  * `fun x => e`
  * 이름 없는 함수. 여기서는 함의의 증명을 쓰는 데 쓴다.
  * 1.5
*
  * `induction h generalizing v with`
  * 유도에 대한 규칙 귀납. 먼저 `v`와 그것을 언급하는 가정을 일반화한다.
  * 1.6
*
  * 헤더의 `{x : A}`와 `(h : P)`
  * 암시적 인자와 명시적 인자. 묶이지 않은 소문자 이름은 암시적 인자가 된다.
  * 1.6
*
  * `simp`, `simp [defs]`, `@[simp]`
  * 등식과 동치로 다시 쓴다. 적어 준 정의를 펼친다. 증명한 보조정리를 기본 집합에 넣는다.
  * 1.7
*
  * `·`
  * 남은 첫 목표에 집중한다. 그 아래 블록이 목표를 닫아야 한다.
  * 1.7
:::

이 장의 연습 시트, 과제 시트와 그 해답은 별도의 Lean 파일이며, 장 아래의 패널에서 볼 수 있다.
