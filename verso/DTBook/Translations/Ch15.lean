-- English SHA-256: bb9932d2ff2f7b4db4a6bbb38f485e89499e6fdacd80cf2424b3b6b51998aa5f
-- Terminology SHA-256: 997c7fcd94e8e8b5bf440adeb88d2768091a238b4414c26e124ac6d3029b3d38
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "의존의 세 축: 람다 큐브" =>
%%%
tag := "ch15"
file := "chapter-15"
%%%

[14장](chapter-14/index.html)에서는 단순 타입 언어에 타입 변수를 더했다. 다형 항등 함수 $`\Lambda\alpha.\,\lambda x{:}\alpha.\,x`의 타입은 $`\forall\alpha.\,\alpha\to\alpha`이고, 여기에 타입 $`\mathsf{bool}`를 적용하면 타입이 $`\mathsf{bool}\to\mathsf{bool}`인 함수를 얻는다. 이제 항이 타입을 인자로 받을 수 있다. 그러나 이 언어에는 여전히 두 문법, 타입을 위한 `SystemF.Ty`와 항을 위한 `SystemF.Tm`가 따로 있고, 인자를 받는 타입은 하나도 없다.

그래서 아직 두 종류의 추상화가 빠져 있다. $`\lambda\alpha.\,\alpha\to\alpha` 같은 *타입 연산자*(type operator)는 타입을 받아 타입을 돌려줄 것이다. System F에는 이를 쓸 구문이 없다. 길이가 $`n`인 벡터의 타입 $`\mathsf{Vec}\ n` 같은 *타입 가족*(type family)은 항을 받아 타입을 돌려줄 것이다. 5장과 6장에서 Lean의 `Vector α n`으로 사용한 바로 그 의존이다. System F의 타입에는 항이 들어갈 수 없으므로 이것도 표현할 수 없다.

Barendregt의 *λ-큐브*(λ-cube)는 이 확장들을 한눈에 정리한다. 항과 타입을 한 문법으로 쓰고, sort $`\ast`는 타입을, sort $`\square`는 kind를 분류하며 $`\ast:\square`이다. 정의역 $`A`가 sort $`s_1`에, 공역 $`B`가 sort $`s_2`에 속할 때, 체계에 규칙 $`(s_1,s_2)`가 있으면 곱 $`\Pi x{:}A.\,B`를 만들 수 있다. 단순 타입 람다 계산에는 규칙 $`(\ast,\ast)`만 있다. 나머지 세 쌍은 각각 독립된 축이며, 그중 어떤 부분집합을 고르느냐에 따라 큐브의 여덟 꼭짓점 가운데 하나가 정해진다.

이 장에서는 아직 의존 타입 체계를 만들지 않는다. 그 체계는 [16장](chapter-16/index.html)에서 만든다. 16장의 곱 규칙은 세 축을 한꺼번에 모두 켜고, 두 sort 대신 우주 계층 $`\mathsf{U}_0:\mathsf{U}_1:\cdots`을 쓴다. 여기서는 형성 규칙을 고르는 일만 모형으로 만든다. 세 Bool 플래그로 이루어진 설정과, 그 설정이 어떤 sort 쌍을 허용하는지 말하는 귀납 관계다. 이 장을 마치면 각 축의 형성 규칙이 그 플래그가 켜졌을 때에만 유도됨을 증명하고, 타입 연산자만 켠 설정이 $`\square`에서 $`\square`로 가는 곱은 만들지만 $`\square`에서 $`\ast`로 가는 곱은 만들지 못함을 증명할 수 있다.

# sort와 곱의 형성
%%%
tag := "ch15-s1"
%%%

*정의 15.1 (sort).* sort는 두 개다. sort $`\ast`는 타입을 분류한다. $`\mathsf{Nat}:\ast`이고 $`\mathsf{Nat}\to\mathsf{Bool}:\ast`이다. sort $`\square`는 kind를 분류한다. $`\ast:\square`이고 $`\ast\to\ast:\square`이다. Lean에서는 두 sort가 `SortTag`의 생성자다.

```lean
namespace Cube

inductive SortTag where | star | box deriving DecidableEq
```

*정의 15.2 (곱의 형성 규칙).* sort $`s_1,s_2`에 대해 규칙 $`(s_1,s_2)`는 다음과 같다.

$$`\dfrac{\Gamma\vdash A:s_1\qquad\Gamma,\,x{:}A\vdash B:s_2}{\Gamma\vdash\Pi x{:}A.\,B:s_2}\;(s_1,s_2)`

첫 전제는 정의역의 sort를, 둘째 전제는 공역의 sort를 정한다. 공역에는 바인딩된 변수 $`x`가 나타날 수 있다. 결론은 공역의 sort에 속한다. $`B`에 $`x`가 나타나지 않으면 $`\Pi x{:}A.\,B`를 $`A\to B`로 쓴다.

네 쌍은 네 종류의 함수를 기술한다.

1. $`(\ast,\ast)`: $`\mathsf{Nat}\to\mathsf{Bool}:\ast`처럼 항에서 항으로 가는 함수. 단순 타입 람다 계산 $`\lambda{\to}`이다.
2. $`(\square,\ast)`: 타입에 의존하는 항. 곱 $`\Pi\alpha{:}\ast.\,\alpha\to\alpha`의 정의역은 sort $`\square`에, 공역은 sort $`\ast`에 속한다. 이것이 14장의 타입 $`\forall\alpha.\,\alpha\to\alpha`이며, 이 규칙을 더하면 System F, 곧 $`\lambda 2`가 된다.
3. $`(\square,\square)`: 타입에 의존하는 타입. 타입 연산자 $`\lambda\alpha{:}\ast.\,\alpha\to\alpha`의 kind $`\ast\to\ast`가 이 규칙으로 만들어진다. $`(\ast,\ast)`에 이 규칙만 더하면 $`\lambda\underline{\omega}`이다.
4. $`(\ast,\square)`: 항에 의존하는 타입. 가족 $`\mathsf{Vec}`의 kind $`\mathsf{Nat}\to\ast`가 이 규칙으로 만들어진다. $`(\ast,\ast)`에 이 규칙만 더하면 $`\lambda P`이다.

*정의 15.3 (설정과 허용 규칙).* *설정*(configuration)은 Bool 세 개의 순서쌍 $`(\mathit{poly},\mathit{operator},\mathit{family})`다. 설정은 규칙 $`(\ast,\ast)`를 언제나 허용하고, $`\mathit{poly}`가 참이면 $`(\square,\ast)`를, $`\mathit{operator}`가 참이면 $`(\square,\square)`를, $`\mathit{family}`가 참이면 $`(\ast,\square)`를 허용한다.

```lean
structure Axes where
  poly : Bool
  operator : Bool
  family : Bool

inductive Forms (cfg : Axes) : SortTag → SortTag → Prop where
  | simple : Forms cfg .star .star
  | poly : cfg.poly = true → Forms cfg .box .star
  | operator : cfg.operator = true → Forms cfg .box .box
  | family : cfg.family = true → Forms cfg .star .box
```

`Forms cfg s₁ s₂`는 메타언어인 Lean의 명제다. 설정 `cfg`에 규칙 $`(s_1,s_2)`가 들어 있다는 뜻이다. 이것은 타입 판단이 아니다. 여기에는 문맥도 항도 타입도 없고 두 sort의 이름만 있다. `Forms`의 각 생성자는 정의 15.3의 규칙 하나이며, 전제가 있다면 그것은 해당 축을 켜는 등식이다. 생성자 `simple`에는 전제가 없다.

여덟 설정이 큐브의 여덟 꼭짓점이다. $`(\mathit{poly},\mathit{operator},\mathit{family})` 순서로 쓰면 $`(\mathsf{f},\mathsf{f},\mathsf{f})`는 $`\lambda{\to}`, $`(\mathsf{t},\mathsf{f},\mathsf{f})`는 $`\lambda 2`, $`(\mathsf{f},\mathsf{t},\mathsf{f})`는 $`\lambda\underline{\omega}`, $`(\mathsf{f},\mathsf{f},\mathsf{t})`는 $`\lambda P`, $`(\mathsf{t},\mathsf{t},\mathsf{f})`는 $`\lambda\omega`(System $`F_\omega`), $`(\mathsf{t},\mathsf{f},\mathsf{t})`는 $`\lambda P2`, $`(\mathsf{f},\mathsf{t},\mathsf{t})`는 $`\lambda P\underline{\omega}`, $`(\mathsf{t},\mathsf{t},\mathsf{t})`는 구성의 계산(calculus of constructions) $`\lambda C`이다.

*예 15.1.* System F의 설정 $`(\mathsf{t},\mathsf{f},\mathsf{f})`에서 규칙 $`(\square,\ast)`는 생성자 `poly`를 $`\mathsf{true}=\mathsf{true}`의 증명 `rfl`에 적용해 유도한다.

```lean
example : Forms ⟨true, false, false⟩ .box .star := .poly rfl
```

# 역전: 규칙에서 설정 읽어 내기
%%%
tag := "ch15-s2"
%%%

예 15.1은 플래그에서 규칙으로 간다. 거꾸로, 어떤 규칙이 허용되지 *않음*은 어떻게 보일까? `Forms cfg .box .star`의 유도가 있다고 하자. 그 마지막 생성자의 결론 인덱스는 $`(\square,\ast)`여야 한다. 네 생성자의 인덱스 쌍은 모두 다르므로 `poly`만 맞고, 그 전제에서 `cfg.poly = true`를 얻는다. 이것이 *역전*(inversion)이다. 어떤 판단의 유도가 주어지면, 그 판단을 결론으로 낼 수 있는 유일한 규칙의 전제를 되찾는다. Lean에서는 그런 유도 `h`에 `cases h`를 쓰면 바로 이 분석이 이루어지고 경우가 하나만 남는다.

*정리 15.2 (각 축은 자신의 플래그가 결정한다).* 모든 설정 $`c`에 대해 다음이 성립한다.

* (a) $`c`가 $`(\square,\ast)`를 허용하는 것은 $`c`에서 $`\mathit{poly}=\mathsf{true}`일 때, 그리고 그때에만이다.
* (b) $`c`가 $`(\square,\square)`를 허용하는 것은 $`c`에서 $`\mathit{operator}=\mathsf{true}`일 때, 그리고 그때에만이다.
* (c) $`c`가 $`(\ast,\square)`를 허용하는 것은 $`c`에서 $`\mathit{family}=\mathsf{true}`일 때, 그리고 그때에만이다.

오른쪽에서 왼쪽 방향은 그 축의 생성자를 적용하면 된다. 왼쪽에서 오른쪽 방향은 방금 설명한 역전이다. 세 부분은 아래 연습문제 15.1–15.3이다. (a)를 보면 $`\lambda\underline{\omega}`의 설정 $`(\mathsf{f},\mathsf{t},\mathsf{f})`가 다형 항등 함수의 타입 $`\Pi\alpha{:}\ast.\,\alpha\to\alpha`를 거부하는 이유를 알 수 있다. $`(\square,\ast)`의 유도가 있다면 $`\mathsf{false}=\mathsf{true}`가 나오기 때문이다. 규칙 $`(\ast,\ast)`는 어떤 플래그에도 매여 있지 않으며 모든 설정에서 허용된다.

# 연습문제
%%%
tag := "ch15-s3"
number := false
%%%

연습문제는 아래 Lean 편집기에서 풀거나 이 장의 코드를 로컬에 복사해 푼다. `sorry`마다 완성할 증명이 하나씩 있다.

*15.1.* 정리 15.2(a)를 증명하라.

```lean -keep
theorem poly_iff : Forms c .box .star ↔ c.poly = true := by
  sorry
```

:::disclosure
힌트

`constructor`로 두 방향을 나눈다. 왼쪽에서 오른쪽으로는 `intro h; cases h`를 쓰면 결론 인덱스가 `.box .star`인 생성자의 경우만 남고, 그 전제가 바로 필요한 등식이다. 오른쪽에서 왼쪽으로는 그 생성자를 적용한다.
:::

:::disclosure
힌트 2

`simple`에는 플래그 전제가 없고, 나머지 세 생성자의 결론 인덱스는 서로 모두 다르다. 그래서 `cases h`가 남기는 경우는 많아야 하나다.
:::

*15.2.* 정리 15.2(b)를 증명하라.

```lean -keep
theorem operator_iff : Forms c .box .box ↔ c.operator = true := by
  sorry
```

:::disclosure
힌트

생성자 `operator`를 쓴다는 점만 빼면 연습문제 15.1과 증명의 모양이 같다.
:::

*15.3.* 정리 15.2(c)를 증명하라.

```lean -keep
theorem family_iff : Forms c .star .box ↔ c.family = true := by
  sorry
```

:::disclosure
힌트

생성자 `family`를 쓴다는 점만 빼면 연습문제 15.1과 증명의 모양이 같다.
:::

*15.4.* 타입 연산자만 켠 설정 $`(\mathsf{f},\mathsf{t},\mathsf{f})`를 생각하자. $`\square`에서 $`\square`로 가는 곱과 $`\square`에서 $`\ast`로 가는 곱 가운데 무엇을 만들 수 있는가? 답을 예측한 뒤 증명하라. 정리 15.2의 여섯 방향 가운데 어느 것이 거부를 설명하는가?

```lean -keep
theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star := by
  sorry
```

:::disclosure
힌트

첫째 연언항은 필드 `operator`를, 둘째는 필드 `poly`를 읽는다. 둘째에서는 유도를 가정하고 연습문제 15.1로 Bool 사이의 등식으로 바꾼다.
:::

*15.5.* 세 플래그를 모두 끄자. 이 설정으로도 $`\ast`에서 $`\ast`로 가는 곱을 만들 수 있는가? 나머지 세 쌍 가운데 어느 것이 거부되며, 정리 15.2의 어느 방향 때문인가?

# 해답과 더 읽을거리
%%%
tag := "ch15-s4"
number := false
%%%

*15.1.* 왼쪽에서 오른쪽으로는 유도에 대한 경우 분석이 `poly`만 남기고, 그 전제가 목표다. 오른쪽에서 왼쪽으로는 `Forms.poly`가 등식을 유도로 바꾼다.

```lean
theorem poly_iff : Forms c .box .star ↔ c.poly = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.poly
```

*15.2.* 생성자 `operator`로 같은 논증을 한다.

```lean
theorem operator_iff : Forms c .box .box ↔ c.operator = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.operator
```

*15.3.* 생성자 `family`로 같은 논증을 한다.

```lean
theorem family_iff : Forms c .star .box ↔ c.family = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.family
```

*15.4.* $`\square`에서 $`\square`로 가는 곱만 만들 수 있다. 이 곱은 `operator`를 `rfl`에 적용해, 곧 정리 15.2(b)의 오른쪽에서 왼쪽 방향으로 유도한다. $`\square`에서 $`\ast`로 가는 곱은 정리 15.2(a)의 왼쪽에서 오른쪽 방향이 유도를 $`\mathsf{false}=\mathsf{true}`로 바꾸고, `cases`가 이 불가능한 등식으로 목표를 닫는다. 거부를 설명하는 것은 (a)의 왼쪽에서 오른쪽 방향이다. $`\ast`에서 $`\square`로 가는 곱도 같은 식으로 (c)의 왼쪽에서 오른쪽 방향 때문에 거부된다.

```lean
theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star :=
  ⟨.operator rfl, fun h => by cases poly_iff.mp h⟩
```

*15.5.* 만들 수 있다. `simple`에는 전제가 없으므로 $`\ast`에서 $`\ast`로 가는 곱은 모든 설정에 있고, 플래그를 모두 끄면 정확히 $`\lambda{\to}`가 된다. 나머지 세 쌍은 모두 거부되며, 각각 정리 15.2에서 해당 부분의 왼쪽에서 오른쪽 방향이 $`\mathsf{false}=\mathsf{true}`를 요구하기 때문이다. [16장](chapter-16/index.html)의 의존 곱 규칙은 정의역과 공역이 어느 수준의 우주에 있어도 허용하므로, 타입 가족의 축 $`(\ast,\square)`를 포함해 나머지 세 축을 모두 켠다.

```lean
example : Forms ⟨false,false,false⟩ .star .star := .simple
example : ¬ Forms ⟨false,false,false⟩ .box .star := fun h => by cases poly_iff.mp h
example : ¬ Forms ⟨false,false,false⟩ .box .box := fun h => by cases operator_iff.mp h
example : ¬ Forms ⟨false,false,false⟩ .star .box := fun h => by cases family_iff.mp h
```

*이 장의 공개 진술.* 다음 검사는 이 장의 결과를 뒤의 장이 기댈 수 있는 형태로 적은 것이다.

```lean
example : Forms c .box .star ↔ c.poly = true := poly_iff
example : Forms c .box .box ↔ c.operator = true := operator_iff
example : Forms c .star .box ↔ c.family = true := family_iff
example : Forms ⟨true,false,false⟩ .box .star := .poly rfl
example : ¬ Forms ⟨true,false,false⟩ .star .box := by intro h; cases family_iff.mp h

end Cube
```

*더 읽을거리 · 순수 타입 체계.* 큐브는 *순수 타입 체계*(pure type system)의 한 가족이다. 순수 타입 체계는 sort의 집합, $`\ast:\square` 같은 공리의 집합, $`(\square,\ast)` 같은 규칙의 집합으로 정해진다. Nederpelt와 Geuvers는 §6.2에서 큐브를 이렇게 제시하고, §6.1에서 구성의 계산 $`\lambda C`를 제시한다. 어떤 문헌은 곱이 $`s_3`에 놓이는 세 sort짜리 규칙 $`(s_1,s_2,s_3)`를 쓰는데, 정의 15.2는 $`s_3=s_2`인 특수한 경우다.

*더 읽을거리 · Lean의 위치.* Lean의 타입 이론에는 세 축이 모두 있고 그보다 더 많은 것이 있다. 두 sort 대신 우주의 무한 계층을 쓰고 귀납 타입을 더한다. [16장](chapter-16/index.html)의 우리 코어 언어에도 우주 계층이 있으며, [18장](chapter-18/index.html)은 자기 자신을 담는 sort 하나를 피해야 하는 이유를 설명하고 계층의 어느 우주도 자기 자신을 담지 않음을 증명한다.

# 출처와 형식화
%%%
tag := "ch15-s5"
number := false
%%%

Rob Nederpelt·Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §6.1(123쪽)과 §6.2(125쪽). [도서 DOI](https://doi.org/10.1017/CBO9781139567725) · [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

Samuel Mimram, _Program = Proof_, 2026-12-03 편집본, §8.1.10(377쪽). 하나의 의존 체계에서 Π 타입의 규칙을 정의 15.2와 비교할 때 읽는다. [저자 PDF, §8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)

Benjamin C. Pierce, _Types and Programming Languages_ (MIT Press, 2002), System F는 §23.3(341쪽), System $`F_\omega`는 §30.1(449쪽). [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 15.2.* 출처: Nederpelt–Geuvers §6.2. 두 sort짜리 규칙은 그들의 제시를 따른다.
* *정의 15.3.* 규칙 선택의 모형으로 이 책에서 진술했다.
* *예 15.1.* Lean으로 검사됨.
* *정리 15.2.* 자체 진술. Lean으로 검사됨 (`poly_iff`, `operator_iff`, `family_iff`).
* *연습문제 15.4–15.5.* Lean으로 검사됨 (`operatorOnly`와 15.5 해답의 예).
