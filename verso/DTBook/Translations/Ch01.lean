-- English SHA-256: c816af4d2b7f736f7088aedcc4adfe75599f17a78246046599b2e2ebc5f5c456
-- Terminology SHA-256: f729ec95a1903cddf6bbb83e7b7a84cc2df4ef490b149a7bfff3a310f6cf41c1
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "함수와 함의" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

타입이 `Nat → Nat`인 함수는 자연수를 받아 자연수를 돌려준다. Lean은 두 명제 사이에도 같은 화살표를 쓴다. `A → B`의 증명은 함수다. `A`의 증명을 주면 `B`의 증명을 돌려준다. 이 책 전체를 관통하는 대응이 여기서 처음 나타난다. 명제는 타입으로 읽고, 그 명제의 증명은 그 타입의 프로그램으로 읽는다.

세 가지를 안다고 하자. $`B`가 성립하면 $`C`가 성립하고, $`A`가 성립하면 $`B`가 성립하며, $`A`가 성립한다. 종이 위에서는 두 규칙을 잇는다. $`A`에서 $`B`를 얻고, $`B`에서 $`C`를 얻는다. $`C`로 가는 규칙은 맨 먼저 _주어졌지만_ 맨 나중에 _쓰인다_는 점에 주목하자. 증명 검사기는 “둘을 이으면 된다”는 말을 논증으로 받아들이지 못한다. 주장과 한 단계씩 대조해 볼 수 있는 대상이 필요하다.

Lean에서 그 대상은 중첩된 적용 `g (f a)`다. 검사기는 각 인자의 타입을 함수가 기대하는 타입과 비교한다. `a`를 곧바로 `g`에 넘기면, `g`는 `B`의 증명을 기대했는데 `A`의 증명을 받았다고 알려 준다. 거절된 단계가 빠진 증거를 정확히 짚어 주는 것이다.

이 장에서는 Lean의 명제와 증명을 소개하고, 함의를 함수 타입으로 읽으며, 같은 증명을 항과 전술열이라는 두 방식으로 쓴다. 이 장을 마치면 두 함의의 합성을 Lean 명제로 진술하고 두 방식으로 증명할 수 있으며, 거절된 적용을 보고 어떤 증거가 빠졌는지 설명할 수 있다.

# 명제와 증명
%%%
tag := "ch01-s1"
%%%

*정의 1.1 (명제와 증명).* Lean에서 `Prop`은 명제들의 타입이다. 선언 `A : Prop`은 `A`가 명제라는 뜻이다. 선언 `a : A`는 `a`가 `A`의 증명이라는 뜻이다. 이때 `a`를 `A`의 *증명 항* 또는 *증거*라고 부른다. 증명을 검사하는 일은 타입 판단을 검사하는 일이다. Lean은 항 `a`의 타입이 `A`일 때, 그리고 그때에만 `a : A`를 받아들인다.

증명이 있는 가장 단순한 명제는 `True`이고 그 증명은 `True.intro`다. 키워드 `example`은 결과에 이름을 붙이지 않고 항을 타입에 대조해 검사하라고 Lean에 요청한다.

```lean
namespace Ch01

example : True := True.intro
```

Mimram은 책의 첫 부분(§0.2)부터 타입을 명제로 읽는다. 이 읽기는 나중에 덧붙인 비유가 아니다. Lean의 검사기는 하나이고, “이 프로그램의 타입이 이것이다”와 “이 증명이 이 명제를 증명한다”를 같은 검사기가 판정한다.

# 함의는 함수 타입이다
%%%
tag := "ch01-s2"
%%%

*정의 1.2 (함의).* 명제 `A`와 `B`에 대해 `A → B`도 명제다. `A → B`의 증명은 `A`의 모든 증명을 `B`의 증명으로 보내는 함수다. 이런 증명을 만들고 쓰는 방법은 두 규칙이 정한다. 여기서 $`\Gamma`는 현재 쓸 수 있는 가정의 목록이다.

$$`\frac{\Gamma,\ a : A \vdash b : B}{\Gamma \vdash (\mathsf{fun}\ a \Rightarrow b) : A \to B}\qquad\frac{\Gamma \vdash f : A \to B \quad \Gamma \vdash a : A}{\Gamma \vdash f\,a : B}`

왼쪽 규칙은 *도입*이다. `A`의 증명 `a`를 가정한 채 `B`의 증명 `b`를 만들 수 있으면 `fun a => b`가 `A → B`를 증명한다. 오른쪽 규칙은 *제거*다. `A → B`의 증명 `f`를 `A`의 증명 `a`에 적용하면 `B`의 증명 `f a`를 얻는다. 논리로 읽으면 이 둘은 자연 연역에서 함의의 도입 규칙과 제거 규칙이고(Mimram §2.2.4), 제거 규칙은 전건 긍정(modus ponens)이다. 프로그램으로 읽으면 단순 타입 λ-계산에서 추상화와 적용의 타입 규칙이다(Mimram §4.1.4). Mimram §4.1.7은 두 읽기를 규칙 하나하나 맞대어 놓는다.

*예 1.1 (항등 함수).* 인자를 그대로 돌려주는 함수는 모든 명제가 자기 자신을 함의한다는 증명이다. 중괄호는 `A`를 암묵적 인자로 만든다. Lean은 정리가 쓰이는 문맥에서 그 값을 알아낸다.

```lean
example {A : Prop} : A → A := fun a => a
```

화살표는 오른쪽으로 결합한다. `A → B → C`는 `A → (B → C)`라는 뜻이다. 그 증명은 `A`의 증명을 받아 `B → C`의 증명을 돌려주고, 돌려받은 증명은 다시 `B`의 증명을 받는다. 실제로는 인자가 둘인 함수로 읽으면 된다. 함의를 _인자로_ 받으려면 괄호가 필요하다. `(A → B) → C`는 다른 명제이고, 그 증명은 사실이 아니라 규칙을 받는다.

*예 1.2 (인자 두 개).* 규칙 `f : A → B → C`가 있으면 부분 적용 `f a`가 이미 `B → C`를 증명하고, `f a b`는 `C`를 증명한다.

```lean
example {A B C : Prop} (f : A → B → C) (a : A) (b : B) :
    C :=
  f a b
```

# 전술 증명
%%%
tag := "ch01-s3"
%%%

항은 증명 전체를 한 번에 적는다. `by` 뒤에 쓰는 전술 증명은 그 항을 한 단계씩 만든다. 단계마다 Lean은 현재 *목표*, 곧 쓸 수 있는 가정과 아직 증명해야 할 명제를 보여 준다. 이 장에서는 전술 세 개면 충분하다.

* `intro a`는 도입 규칙을 거꾸로 적용한다. 목표가 `A → B`일 때 가정 `a : A`를 추가하고 목표 `B`를 남긴다.
* `exact t`는 타입이 목표와 같은 항 `t`로 목표를 닫는다.
* `apply f`는 제거 규칙을 거꾸로 적용한다. `f : A → B`이고 목표가 `B`일 때 목표를 `f`가 아직 필요로 하는 입력 `A`로 바꾼다.

*예 1.3.* 항등 함수의 증명을 이번에는 전술로 쓴다. `intro a` 뒤에 목표는 `A`이고 `a : A`를 쓸 수 있다.

```lean
example {A : Prop} : A → A := by
  intro a
  exact a
```

*예 1.4.* `f : A → B`가 있고 목표가 `B`일 때 전술 `apply f`는 목표 `A`를 남기고, `exact a`가 그 목표를 닫는다.

```lean
example {A B : Prop} (f : A → B) (a : A) : B := by
  apply f
  exact a
```

전술을 쓴다고 믿어야 할 것이 늘지는 않는다. 전술 스크립트는 결국 평범한 증명 항(여기서는 `f a`)을 만들어 내고, Lean 커널은 정의 1.2와 같은 규칙으로 그 항을 검사한다. 전술 증명은 목표를 보면서 항을 _만드는_ 한 방법이다.

# 거절된 적용 읽기
%%%
tag := "ch01-s4"
%%%

적용이 타입 검사를 통과하지 못하면 Lean은 두 타입을 보여 준다. 함수가 인자에 기대하는 타입과 인자가 실제로 가진 타입이다. 논리로 읽으면, 규칙이 필요로 한 명제와 우리가 대신 내민 명제를 알려 주는 메시지다.

*예 1.5.* 규칙 `f : A → B`에는 `A`의 증명이 필요하다. 증명 `b : B`를 넘기면 거절된다.

```lean -keep +error
example {A B : Prop} (f : A → B) (b : B) : B := f b
```

Lean은 적용의 타입 불일치를 보고한다. 인자 `b`의 타입은 `B`인데 기대하는 타입은 `A`라는 것이다. 기대하는 타입은 `f`의 정의역에서, 실제 타입은 `b`의 선언에서 온다. 이 목표는 `b` 하나로 닫을 수 있다. 오류는 목표가 거짓이라는 뜻이 아니라 `f`를 쓴 단계가 잘못되었다는 뜻이다.

# 연습문제
%%%
tag := "ch01-s5"
number := false
%%%

아래 Lean 편집기나 이 장의 코드를 내려받은 로컬 사본에서 연습문제를 풀어 보자.

*1.1.* `A B C : Prop`에 대한 다음 진술을 Lean 명제로 써라. `B`가 `C`를 함의하고 `A`가 `B`를 함의하면 `A`는 `C`를 함의한다. 인자는 `B`에서 `C`로 가는 규칙, `A`에서 `B`로 가는 규칙, 마지막으로 `A`의 증명 순서로 받는다. 괄호가 꼭 필요한 곳은 어디인가?

:::disclosure
힌트

최종 결론을 맨 오른쪽에 놓는다. 인자로 받는 규칙은 각각 함의이므로 저마다 괄호가 필요하다. `A`의 증명은 마지막에 받는다.
:::

*1.2.* 연습문제 1.1의 명제를 항으로 증명하라.

```lean -keep
theorem composeTerm {A B C : Prop} :
    (B → C) → (A → B) → A → C :=
  sorry
```

:::disclosure
힌트

`fun g f a => _`로 시작해 세 인자에 이름을 붙인다. 각 규칙의 입력과 출력을 종이에 적는다. 그다음 `B`의 증명이 _필요한_ 곳과 `B`의 증명이 _나오는_ 곳을 연결한다. 인자가 들어오는 순서와 호출하는 순서는 같지 않아도 된다.
:::

*1.3.* 같은 명제를 전술 `intro`, `apply`, `exact`로 증명하라.

```lean -keep
theorem composeTactic {A B C : Prop} :
    (B → C) → (A → B) → A → C := by
  sorry
```

:::disclosure
힌트

세 인자를 도입한 뒤 목표 `C`에서 거꾸로 따라간다. `apply`를 할 때마다 목표가 적용한 규칙의 입력으로 바뀐다.
:::

*1.4.* 연습문제 1.2에서 쓴 항의 `g (f a)`를 `g a`로 바꿔 보라. 실행하기 전에 Lean이 보고할 기대 타입과 실제 타입을 예측하라. 어떤 증거가 빠졌는가? 확인한 뒤에는 원래대로 되돌린다.

*1.5.* 세 번째 규칙 `h : C → D`를 쓸 수 있다고 하자. `composeTerm`으로 만든 증명을 `h`에 넘겨 `a : A`로부터 `D`를 증명하라. `h`는 어느 명제의 증명을 요구하는가?

```lean -keep
theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D := by
  sorry
```

:::disclosure
힌트

`composeTerm`은 최종 명제로 가는 규칙을 먼저 받는다. `f`와 `g` 중 `C`로 끝나는 것은 어느 쪽인가?
:::

# 해답과 더 읽을거리
%%%
tag := "ch01-s6"
number := false
%%%

*1.1.* 명제는 `(B → C) → (A → B) → A → C`다. 두 규칙은 인자이므로 각각 괄호로 묶는다. 나머지에는 괄호가 필요 없다. 화살표가 오른쪽으로 결합하므로 이 명제는 `(B → C) → ((A → B) → (A → C))`로 읽힌다.

*1.2.* 규칙 `g`에는 `B`의 증명이 필요하다. 손에 있는 `a`는 `A`의 증명이므로 먼저 `f`를 적용하고 그 결과를 `g`에 넘긴다. `g (f a)`에서는 중간 명제 `B`가 두 규칙을 잇는다.

```lean
theorem composeTerm {A B C : Prop} :
    (B → C) → (A → B) → A → C :=
  fun g f a => g (f a)
```

*1.3.* `intro g f a` 뒤에 목표는 `C`다. `g`를 적용하면 목표가 `B`로, `f`를 적용하면 `A`로 바뀌고, `a`가 목표를 닫는다.

```lean
theorem composeTactic {A B C : Prop} :
    (B → C) → (A → B) → A → C := by
  intro g f a
  apply g
  apply f
  exact a
```

*1.4.* 인자 `a`의 타입은 `A`인데 `g`는 타입 `B`를 기대한다. 빠진 증거는 `B`의 증명이고, 그것을 줄 수 있는 것은 `f`뿐이다.

```lean -keep +error
example {A B C : Prop} : (B → C) → (A → B) → A → C :=
  fun g f a => g a
```

*1.5.* 규칙 `h`는 `C`의 증명을 요구한다. 항 `composeTerm g f a`의 타입이 `C`이므로 `h`에 넘길 수 있다. `f`와 `g`를 바꾸면 실패한다. `composeTerm`의 첫 인자는 최종 명제로 끝나야 하기 때문이다.

```lean
theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D :=
  h (composeTerm g f a)
```

다음 검사는 세 정리가 임의의 명제에 대해 진술한 타입을 가짐을 확인한다.

```lean
example {A B C : Prop} : (B → C) → (A → B) → A → C :=
  composeTerm
example {A B C : Prop} : (B → C) → (A → B) → A → C :=
  composeTactic
example {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D :=
  composeThree f g h a

end Ch01
```

*더 읽을거리 · 타입으로서의 명제.* Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 편집본. 아래 절 번호와 쪽수는 이 판본을 따른다. 타입을 명제로 읽는 [§0.2, 11쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=11)을 읽고, 이어서 [§2.2, 47쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47)을 읽는다. 그중 §2.2.4는 함의 규칙으로 가정에서 결론을 만든다. 이를 [§4.1.4, 176쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176)의 추상화와 적용의 타입 규칙, [§4.1.7, 180쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=180)의 대응과 비교해 보자. 읽으면서 이 장의 항과 전술이 각각 어느 가정을 쓰는지 추적하자.

*더 읽을거리 · 형식 규칙.* Rob Nederpelt·Herman Geuvers, [_Type Theory and Formal Proof: An Introduction_](https://doi.org/10.1017/CBO9781139567725) (Cambridge University Press, 2014). §2.4(39쪽)는 이 장의 함수 타입을 형식적인 유도 규칙으로 제시한다. [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

# 출처와 형식화
%%%
tag := "ch01-s7"
number := false
%%%

타입으로서의 명제와 함의 규칙은 Mimram의 [§0.2](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=11), [§2.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47), [§§4.1.4, 4.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176)을 따른다. 연습문제와 Lean 증명은 이 책을 위해 새로 작성했다.

* *정의 1.1.* Mimram §0.2에 대응한다.
* *정의 1.2.* Mimram §2.2.4(함의 도입과 제거)와 §4.1.4(추상화와 적용)에 대응한다. Nederpelt–Geuvers §2.4도 참고.
* *연습문제 1.2–1.5.* 자체 진술. Lean으로 검사됨 (`composeTerm`, `composeTactic`, `composeThree`).
