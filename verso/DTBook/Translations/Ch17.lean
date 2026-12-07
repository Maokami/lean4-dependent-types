-- English SHA-256: 2721bbbc09691207373a413e498d2f29b3b504ef8f79627c5f381777d30579f7
-- Terminology SHA-256: bf8c03f6ae1dd6d70281229a7045b638f1d6be216446158a04eb9a054c6b1a24
import DTBook.Disclosure
import DTBook.Translations.Ch16
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "변환: 타입 안의 계산" =>
%%%
tag := "ch17"
file := "chapter-17"
%%%

[16장](chapter-16/index.html)의 타입 판단에는 매개변수 $`R`가 있고, 지금까지는 여기에 구문적 등식을 넣었다. 그러면 변환 규칙은 타입을 그 자신으로만 바꿀 수 있다. 문맥 $`x{:}c_0`을 생각하자. $`c_0`은 정의가 $`\mathsf{U}_0`인 등록된 이름이다. 변수 $`x`의 타입은 $`c_0`이다. $`\mathsf{U}_0`의 원소를 기대하는 자리에 이 변수를 쓸 수 있을까? 트리 $`c_0`과 $`\mathsf{U}_0`은 서로 다르므로, $`R`가 구문적 등식이면 답은 '아니요'다. 정의상 $`c_0`은 $`\mathsf{U}_0`의 다른 이름일 뿐인데도 그렇다.

이름이 없어도 같은 문제가 생긴다. 적용식 $`(\lambda.\,\#0)\,c_0`은 $`c_0`으로, 다시 $`\mathsf{U}_0`으로 계산되지만, 이것은 또 다른 세 번째 트리다. 의존 타입 체계에서는 이런 타입이 저절로 생겨난다. 규칙 `app`은 $`f\,a`에 타입 $`B[a]`를 주는데, 인스턴스화한 공역에는 아직 계산하지 않은 적용과 이름이 들어 있을 수 있다. 타입을 트리로만 비교하는 타입 검사기는 받아들여야 할 많은 항을 거부할 것이다.

그래서 의존 타입 이론은 타입을 계산을 고려해 비교한다. 계산으로 두 타입을 공통의 꼴로 가져갈 수 있으면 두 타입은 *정의상 같다*(definitionally equal), 또는 *변환 가능하다*(convertible)고 한다. 이 장에서는 코어 언어의 한 걸음 축약을 정의한다. 람다 추상화를 인자에 적용하는 β 축약과 이름 $`c_0`을 펼치는 δ 축약이다. 이런 걸음들의 경로를 매개변수 $`R`로 쓴다. 또 혼동하기 쉬운 세 개념, 곧 객체언어의 변환, 동일성 타입이 있는 객체언어의 명제적 등식, Lean의 구문 트리 등식을 구별한다.

이 장을 마치면 $`(\lambda.\,\#0)\,c_0`이 $`\mathsf{U}_0`으로 축약됨, 등록되지 않은 이름은 축약되지 않음, 타입이 $`c_0`인 항은 모두 타입 $`\mathsf{U}_0`도 가짐, 그러면서도 $`c_0`과 $`\mathsf{U}_0`은 서로 다른 구문 트리임을 증명할 수 있다.

# 약한 머리 축약
%%%
tag := "ch17-s1"
%%%

*정의 17.1 (한 걸음 축약).* 관계 $`t\to u`는 다음 세 규칙으로 정의한다.

$$`\dfrac{}{(\lambda.\,b)\,a\to b[a]}\;\beta\qquad\dfrac{}{c_0\to\mathsf{U}_0}\;\delta\qquad\dfrac{f\to g}{f\,a\to g\,a}\;\textsf{fn}`

```lean
namespace Core

inductive Red : E → E → Prop where
  | beta : Red (.app (.lam b) a) (instantiate b a)
  | delta : Red (.name 0) (.univ 0)
  | fn : Red f g → Red (.app f a) (.app g a)
```

합동 규칙은 적용의 함수 자리를 줄이는 `fn` 하나뿐이다. 람다 추상화의 몸 안, 곱의 두 부분 안, 적용의 인자 자리를 줄이는 규칙은 없다. 따라서 한 걸음은 언제나 식의 *머리*, 곧 적용 사슬의 가장 왼쪽에 있는 람다 추상화나 이름에서 일어난다. 이런 전략을 *약한 머리 축약*(weak head reduction)이라고 한다. $`k\ge 1`인 이름 $`c_k`는 등록되지 않았고 δ 규칙이 없다. 이런 이름은 *불투명*(opaque)하다.

*정의 17.2 (축약 경로).* $`t`에서 $`v`로 가는 경로 $`t\to^* v`는 걸음들의 유한한 나열이다. $`t=v`인 빈 경로이거나, 첫 걸음 $`t\to u` 뒤에 $`u`에서 $`v`로 가는 경로가 이어진 것이다.

```lean
inductive Path : E → E → Prop where
  | refl : Path t t
  | cons : Red t u → Path u v → Path t v
```

*예 17.1.* 항 $`(\lambda.\,\#0)\,c_0`에서 $`\mathsf{U}_0`으로 가는 두 걸음 경로가 있다. 첫 걸음은 β다. 몸 $`\#0`을 $`c_0`으로 인스턴스화하면 $`c_0`이다. 둘째 걸음은 δ다. 항 $`\mathsf{U}_0`에서는 아무 걸음도 나갈 수 없다. 왼쪽에 우주가 오는 규칙이 없기 때문이다. 연습문제 17.1에서 이 경로를 Lean으로 쓴다.

# 변환
%%%
tag := "ch17-s2"
%%%

*정의 17.3 (변환 가능성).* 경로로 합류하면, 곧 어떤 $`w`에 대해 $`A\to^* w`이고 $`B\to^* w`이면 타입 $`A`와 $`B`는 *변환 가능하다*. Lean에서는 16장의 관계 `Join`의 사례인 `Join Path A B`로 쓴다. 이제부터 타입 판단은 `Has Path`이며, 그 변환 규칙은 다음과 같다.

$$`\dfrac{\Gamma\vdash t:A\qquad A\to^* w\qquad B\to^* w}{\Gamma\vdash t:B}\;\textsf{conv}`

*예 17.2.* 문맥 $`[c_0]`에서 변수 $`\#0`은 `var`로 타입 $`c_0`을 갖는다. 저장된 타입 $`c_0`은 닫힌 식이어서 올려도 바뀌지 않기 때문이다. 타입 $`c_0`과 $`\mathsf{U}_0`은 $`\mathsf{U}_0`에서 합류한다. 왼쪽은 δ 한 걸음으로, 오른쪽은 빈 경로로 도달한다. 따라서 `conv`로 $`[c_0]\vdash\#0:\mathsf{U}_0`을 얻는다.

```lean
example : Has Path [.name 0] (.var 0) (.univ 0) :=
  .conv (.var rfl) ⟨_, .cons .delta .refl, .refl⟩
```

항 $`\#0` 자체는 바뀌지 않았다. 규칙 `conv`는 유도의 결론에 있는 타입을 바꾸고 항은 그대로 둔다. 정의상 같음은 이런 뜻이다. 그것은 유도의 성질이지 새 항이 아니다.

약한 머리 축약은 문헌에 나오는 변환의 일부일 뿐이다. Mimram의 정의상 같음(§8.1.4, §8.1.7)은 합동 관계다. 정의역이 변환 가능한 두 곱, 인자가 변환 가능한 두 적용도 서로 관계 짓는다. 우리의 관계에서는 $`\Pi\,c_0.\,\mathsf{U}_0`과 $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0`이 합류하지 않는다. 곱 안으로 들어가는 걸음이 없기 때문이다. 이 과정에는 이 좁은 관계로 충분하다. 19장에서는 정해진 수의 머리 걸음으로 이 관계를 판정한다.

# 세 가지 등식
%%%
tag := "ch17-s3"
%%%

이제 $`c_0`이 $`\mathsf{U}_0`과 '같다'는 서로 다른 진술이 세 층위에 하나씩 있다.

1. *구문 트리의 등식.* `E.name 0 = E.univ 0`은 메타언어의 명제다. Lean 타입 `E`의 두 원소를 비교하며, 두 트리의 생성자가 다르므로 거짓이다.
2. *변환.* `Join Path (.name 0) (.univ 0)`도 메타언어의 명제이지만, 객체 이론을 기술한다. 객체 수준의 변환 규칙이 두 타입을 맞바꿀 수 있다는 뜻이다. 그 증거는 축약 경로 한 쌍이며, 객체언어의 항을 만들어 내지 않는다.
3. *명제적 등식.* Mimram §6.6의 Agda 등식 타입이나 Lean 자신의 `Eq`처럼 동일성 타입이 있는 이론에서는, 등식 $`x=y`가 그 자체로 타입이고 그 증명은 다른 항이 사용할 수 있는 항 $`p:\mathrm{Id}_A\,x\,y`이다. 이 과정의 코어 언어에는 동일성 타입이 없으므로 세 번째 등식은 존재하지 않는다.

연습문제 17.3과 17.4는 앞의 두 등식을 나란히 놓는다.

# 연습문제
%%%
tag := "ch17-s4"
number := false
%%%

연습문제는 아래 Lean 편집기에서 풀거나 이 장의 코드를 로컬에 복사해 푼다. `sorry`마다 완성할 증명이 하나씩 있다.

*17.1.* 예 17.1의 축약 경로를 써라.

```lean -keep
theorem aliasBeta : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := by
  sorry
```

:::disclosure
힌트

두 걸음을 `Path.cons`로 잇고 `Path.refl`로 끝낸다. 각 걸음을 정당화하는 `Red`의 규칙은 무엇인가?
:::

*17.2.* 등록되지 않은 이름 $`c_1`에서는 축약 걸음이 나가지 않음을 보여라.

```lean -keep
theorem opaqueName {u} : ¬ Red (.name 1) u := by
  sorry
```

:::disclosure
힌트

왼쪽이 `.name 1`일 수 있는 `Red`의 생성자를 찾아보라. 없다면 가정한 걸음에 대한 경우 분석으로 목표가 닫힌다.
:::

*17.3.* 타입이 $`c_0`인 항은 모두 타입 $`\mathsf{U}_0`도 가짐을 보여라. 항 $`t` 자체에도 δ 걸음이 필요한가?

```lean -keep
theorem changeType (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) := by
  sorry
```

:::disclosure
힌트

`conv`의 합류 전제가 비교하는 것은 $`t` 자체가 아니라 규칙 앞뒤의 $`t`의 타입이다. 공통 도착점을 명시하라.
:::

*17.4.* $`c_0`과 $`\mathsf{U}_0`이 서로 다른 구문 트리임을 보여라.

```lean -keep
theorem syntaxDiffers : E.name 0 ≠ E.univ 0 := by
  sorry
```

:::disclosure
힌트

`E` 위의 Lean 등식과 객체 이론의 변환 판단을 구별하라. 타입 `E`는 `DecidableEq`를 유도해 두었다.
:::

*17.5.* $`(\lambda.\,\#0)\,c_0`과 $`\mathsf{U}_0`이 합류함을 보여라. 오른쪽에도 축약이 필요한가?

```lean -keep
theorem betaJoin : Join Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := by
  sorry
```

:::disclosure
힌트

공통 도착점으로 $`\mathsf{U}_0`을 고르고 연습문제 17.1을 다시 쓴다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch17-s5"
number := false
%%%

*17.1.* β 걸음 다음에 δ 걸음이 온다.

```lean
theorem aliasBeta : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) :=
  .cons .beta (.cons .delta .refl)
```

*17.2.* 왼쪽이 `.name 1` 꼴인 `Red`의 생성자가 없으므로, 걸음에 `cases`를 쓰면 남는 경우가 없다.

```lean
theorem opaqueName {u} : ¬ Red (.name 1) u := by intro h; cases h
```

*17.3.* 필요 없다. 항 $`t`는 그대로이고 결론의 타입만 바뀐다. 공통 도착점은 $`\mathsf{U}_0`이며, $`c_0`에서는 δ 한 걸음으로, $`\mathsf{U}_0`에서는 빈 경로로 도달한다.

```lean
theorem changeType (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) :=
  .conv h ⟨_, .cons .delta .refl, .refl⟩
```

*17.4.* 두 트리의 생성자가 다르고, `decide`가 `E`의 결정 가능한 등식을 계산한다.

```lean
theorem syntaxDiffers : E.name 0 ≠ E.univ 0 := by decide
```

*17.5.* 필요 없다. 공통 도착점을 $`\mathsf{U}_0`으로 잡는다. 왼쪽은 β 다음 δ로 도달하고, 오른쪽은 이미 그 자리에 있다.

```lean
theorem betaJoin : Join Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) :=
  ⟨_, aliasBeta, .refl⟩
```

연습문제 17.3과 17.4를 함께 보면 변환은 구문의 등식이 아니다. $`c_0`과 $`\mathsf{U}_0`은 타입으로서는 맞바꿀 수 있지만 트리로서는 다르다. 둘 다 객체 수준 등식의 증명 항이 아니다. 코어 언어에는 그런 항을 만드는 생성자가 없고, `Path`는 Lean에서 기술한 축약에 관한 증거다. [18장](chapter-18/index.html)에서는 서로 다른 두 우주가 합류할 수 있는지 묻는다.

*이 장의 공개 진술.*

```lean
example : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := aliasBeta
example : ¬ Red (.name 1) u := opaqueName
example (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) := changeType h
example : E.name 0 ≠ E.univ 0 := syntaxDiffers

end Core
```

*더 읽을거리 · 정의와 δ 변환.* Nederpelt와 Geuvers는 9장에서 $`\lambda C`에 정의를 더한다. 정의는 항에 이름을 붙이고, δ 변환은 그 이름을 펼친다(§9.5–9.6). 그러면 변환 규칙은 β 변환과 δ 변환을 함께 쓴다(§9.7). 등록된 이름 $`c_0` 하나는 이 장치의 가장 작은 사례다.

*더 읽을거리 · 규칙 집합이 중요한 이유.* 변환은 타입 판단의 일부이므로 타입 검사기는 변환을 판정해야 한다. 완전한 βδ 변환을 판정하려면 타입이 있는 항의 정규화가 필요하다. 이것은 깊은 정리이며 이 과정에서는 증명하지 않는다. [19장](chapter-19/index.html)처럼 걸음 수에 상한을 둔 약한 머리 축약은 이 문제를 피하는 대신 '연료 소진'이라는 답을 낼 수 있다.

# 출처와 형식화
%%%
tag := "ch17-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, 2026-12-03 편집본. 정의상 같음은 §8.1.4(374쪽), 등식 규칙은 §8.1.7(375쪽), Agda의 명제적 등식은 §6.6(316쪽). [§8.1.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) · [§8.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375) · [§6.6](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316)

Rob Nederpelt·Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014). 정의 펼치기와 δ 변환은 §9.5(197쪽), 예는 §9.6(200쪽), 변환 규칙은 §9.7(202쪽). [도서 DOI](https://doi.org/10.1017/CBO9781139567725) · [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *정의 17.1–17.3.* 자체 진술. Mimram의 정의상 같음과 Nederpelt–Geuvers의 βδ 변환은 합동 관계이므로 여기서 정의한 관계보다 넓다.
* *예 17.2.* Lean으로 검사됨.
* *연습문제 17.1–17.5.* Lean으로 검사됨 (`aliasBeta`, `opaqueName`, `changeType`, `syntaxDiffers`, `betaJoin`).
