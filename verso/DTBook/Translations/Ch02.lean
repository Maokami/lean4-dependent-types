-- English SHA-256: 0a0445de6173f0b4e73b1ade68b86a48b46e9e210382f759ce2fe8aa2216ce41
-- Terminology SHA-256: d56e9161bd0627c5020be1d8b782316057d0bff652cea7dd0ff6c8ac6385f9d4
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "도입과 제거" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

[1장](chapter-01/index.html#ch01)의 명제는 모두 함의만으로 만들었다. `A → B`의 증명은 함수다. `fun`으로 만들고 적용해서 쓴다. 화살표만으로는 규칙을 이어 붙일 수는 있어도, 두 사실이 함께 성립한다거나 두 사실 중 적어도 하나가 성립한다고 말할 수는 없다.

두 상황 모두 흔하다. 어떤 가정은 `A`가 성립하고, 그와 함께 `B`나 `C`가 성립한다고 알려 주면서도 둘 중 어느 쪽인지는 알려 주지 않는다. 여기에 `B`를 `C`로 바꾸는 규칙도 안다고 하자. 그러면 실제로 어느 쪽이었든 `A`와 `C`가 둘 다 성립해야 한다. 이런 가정을 쓰려면 분해해야 한다. 첫 성분은 그대로 두고, 두 경우는 따로 다룬다. `C`가 이미 성립하는 경우에는 그 규칙이 전혀 필요 없다.

이 책의 논리 연결사에는 모두 두 종류의 규칙이 따른다. *도입* 규칙은 그 연결사로 만든 명제의 증명을 어떻게 만드는지 정한다. *제거* 규칙은 그런 증명을 어떻게 쓰는지 정한다. 함의에서는 추상화와 적용이 각각 그 역할을 했다. 논리곱에서는 두 증명을 짝지어 증명을 만들고, 성분 하나를 꺼내 증명을 쓴다. 논리합의 증명은 한쪽 경우를 기록하고, 그 증명을 쓰려면 _각_ 경우에 대한 논증을 준비해야 한다.

이 장에서는 논리곱과 논리합을 그 도입·제거 규칙과 함께 소개하고, 항과 전술 `obtain`, `cases`로 각각 다룬다. 이 장을 마치면 `A ∧ (B ∨ C)`와 `B → C`로부터 `A ∧ C`를 증명하고, 경우 하나가 빠졌을 때 Lean이 보고하는 오류를 읽을 수 있다.

# 논리곱
%%%
tag := "ch02-s1"
%%%

*정의 2.1 (논리곱).* 명제 `A`와 `B`에 대해 `A ∧ B`도 명제다. `A ∧ B`의 증명은 `A`의 증명과 `B`의 증명의 쌍이다. 도입 규칙이 하나, 제거 규칙이 둘 있다.

$$`\frac{\Gamma \vdash a : A \quad \Gamma \vdash b : B}{\Gamma \vdash \langle a, b\rangle : A \land B}\qquad\frac{\Gamma \vdash h : A \land B}{\Gamma \vdash h.1 : A}\qquad\frac{\Gamma \vdash h : A \land B}{\Gamma \vdash h.2 : B}`

Lean에서는 쌍을 `⟨a, b⟩`로 쓰고 사영을 `h.1`과 `h.2`로 쓴다. 편집기에서는 `\and`를 입력하면 `∧`가, `\<`는 `⟨`가, `\>`는 `⟩`가 된다.

*예 2.1 (논리곱 뒤집기).* 두 성분을 꺼내 반대 순서로 짝짓는다.

```lean
namespace Ch02

example {A B : Prop} (h : A ∧ B) : B ∧ A := ⟨h.2, h.1⟩
```

전술 모드에서 `obtain ⟨a, b⟩ := h`는 논리곱을 한 번 제거하고 두 성분에 이름을 붙인다. 밑줄은 쓰지 않을 성분을 표시한다.

*예 2.2 (성분에 이름 붙이기).* 같은 사영을 전술 증명으로 쓴다.

```lean
example {A B : Prop} (pair : A ∧ B) : A := by
  obtain ⟨first, _⟩ := pair
  exact first
```

# 논리합
%%%
tag := "ch02-s2"
%%%

*정의 2.2 (논리합).* 명제 `A`와 `B`에 대해 `A ∨ B`도 명제다. `A ∨ B`의 증명은 `a : A`로 만든 `Or.inl a`이거나 `b : B`로 만든 `Or.inr b`다. 두 생성자가 도입 규칙이다. 제거 규칙은 경우 나누기다. `h : A ∨ B`로부터 `C`를 이끌어 내려면 `A`를 가정해서 한 번, `B`를 가정해서 한 번 `C`를 이끌어 낸다.

$$`\frac{\Gamma \vdash a : A}{\Gamma \vdash \mathsf{inl}\,a : A \lor B}\qquad\frac{\Gamma \vdash b : B}{\Gamma \vdash \mathsf{inr}\,b : A \lor B}\qquad\frac{\Gamma \vdash h : A \lor B \quad \Gamma,\ a : A \vdash c_1 : C \quad \Gamma,\ b : B \vdash c_2 : C}{\Gamma \vdash \mathsf{cases}\ h\ (a.\,c_1)\ (b.\,c_2) : C}`

`A ∨ B`의 증명은 한쪽만 성립한다고 주장하지 않는다. `A`와 `B`가 둘 다 참일 수도 있다. 증명은 증거를 가진 _한_ 쪽을 기록할 뿐이고, 증명을 받은 쪽은 그것이 어느 쪽인지 미리 알 수 없다. 그래서 제거 규칙은 양쪽 각각에 대한 논증을 요구하고, 각 논증은 자기 쪽의 가정만 쓸 수 있다.

전술 모드에서는 `cases h with` 아래에 생성자마다 경우를 하나씩 써서 제거를 수행한다. 한 경우에서 도입한 이름은 그 경우 안에서만 쓸 수 있다.

*예 2.3.* `A ∨ A`의 증명은 어느 쪽으로 만들었든 `A`의 증명을 담고 있다.

```lean
example {A : Prop} (h : A ∨ A) : A := by
  cases h with
  | inl left => exact left
  | inr right => exact right
```

*예 2.4 (빠진 경우).* 두 번째 경우를 지우면 Lean은 증명을 거절한다. 오류는 빠진 생성자의 이름을 알려 준다.

```lean -keep +error
example {A : Prop} (h : A ∨ A) : A := by
  cases h with
  | inl left => exact left
```

Lean은 경우 `inr`가 제공되지 않았다고 보고한다. 이 증명은 `Or.inl`로 만든 증거는 다루지만, `Or.inr`로 만든 증명에 대해서는 논증이 없다.

# 규칙 조합하기
%%%
tag := "ch02-s3"
%%%

증명 하나에서 한 연결사를 제거하고 다른 연결사를 도입하거나, 여러 연결사를 차례로 제거하는 일이 많다. 어떤 이름을 쓸 수 있는지는 그 순서에 달려 있다. 가정 `h : A ∧ (B ∨ C)`를 생각하자. 논리곱을 먼저 제거하면 `a : A`와 `hbc : B ∨ C`를 얻는다. 이어서 논리합을 제거하면 `b : B`가 있는 경우와 `c : C`가 있는 경우로 나뉜다. 두 경우 모두 `a`를 쓸 수 있다. `a`는 경우를 나누기 전에 얻었기 때문이다.

*예 2.5 (먼저 나누기).* 논리합이 바깥에 있으면 먼저 경우를 나눈다. 그러면 각 경우에 사영할 논리곱이 따로 생긴다.

```lean
example {A B C : Prop} (h : (A ∧ B) ∨ (A ∧ C)) : A := by
  cases h with
  | inl ab => exact ab.1
  | inr ac => exact ac.1
```

증명을 한 줄씩 읽어 보자. `cases` 줄이 `∨`를 제거한다. 각 경우에서 사영 `.1`이 `∧`를 제거한다. 목표 `A`가 원자 명제이므로 도입하는 규칙은 없다.

# 연습문제
%%%
tag := "ch02-s4"
number := false
%%%

아래 Lean 편집기나 이 장의 코드를 내려받은 로컬 사본에서 연습문제를 풀어 보자.

*2.1.* `A ∧ (B ∨ C)`와 규칙 `B → C`가 함께 `A ∧ C`를 준다는 것을 증명하라. 전술을 쓰기 전에 `h`의 각 성분의 타입을 적고, 논리합을 `Or.inl`로 만든 경우와 `Or.inr`로 만든 경우를 그려 보자. `f`가 필요 없는 경우는 어느 쪽인가?

```lean -keep
theorem collapseOr {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  sorry
```

:::disclosure
힌트

`obtain ⟨a, hbc⟩ := h`로 성분에 이름을 붙인다. `cases hbc with` 아래에서 `| inl b => ...`와 `| inr c => ...`가 각각 어떤 명제를 가정하는지 적어 본다. 두 경우 모두 같은 모양의 쌍을 만들고, 오른쪽 성분을 얻는 방법만 다르다.
:::

*2.2.* 연습문제 2.1의 증명이 통과하면 두 경우 중 하나를 지우고 오류를 읽어 보라. 오류는 어느 생성자를 지목하는가? 지운 경우를 되살린다. 그다음 `∧`를 도입하는 줄, `∨`를 제거하는 줄, 그리고 결과의 왼쪽 성분을 대는 가정을 가리켜 보라.

*2.3.* 논리합이 오른쪽으로 증명되어 `c : C`를 곧바로 쓸 수 있다고 하자. 그러면 목표 `C`는 `c` 하나로 성립한다. 대신 `⟨a, Or.inr c⟩`를 `collapseOr`에 넘기고 결과의 한 성분을 골라 증명하라. 어느 성분을 고르는가? 논리합을 `Or.inl`로 만들었다면 증명에 무엇이 필요했겠는가?

```lean -keep
theorem collapseOrRight {A B C : Prop}
    (a : A) (c : C) (f : B → C) : C := by
  sorry
```

:::disclosure
힌트

`collapseOr`의 결과는 첫 성분이 `A`를, 두 번째 성분이 `C`를 증명하는 쌍이다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch02-s5"
number := false
%%%

*2.1.* `h`에서 `a`와 `hbc`를 꺼낸다. `hbc`를 `b : B`로 만들었다면 `f b`가 `C`를 증명한다. `c : C`로 만들었다면 `c`를 그대로 쓴다. 두 경우 모두 왼쪽 성분으로 `a`를 유지한다.

```lean
theorem collapseOr {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  obtain ⟨a, hbc⟩ := h
  cases hbc with
  | inl b => exact ⟨a, f b⟩
  | inr c => exact ⟨a, c⟩
```

*2.2.* `inl` 경우만 남기면 Lean은 경우 `inr`가 제공되지 않았다고 보고한다. 빠진 경우의 목표도 여전히 증명해야 하고, 그 경우에는 `f`에 넘길 `b : B`가 없다. `obtain` 줄이 `∧`를 제거하고, `cases` 줄이 `∨`를 제거하며, 쌍 `⟨a, f b⟩`와 `⟨a, c⟩`가 `∧`를 도입한다. 결과의 왼쪽 성분은 `h`의 첫 성분에서 꺼낸 `a`다.

```lean -keep +error
example {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  obtain ⟨a, hbc⟩ := h
  cases hbc with
  | inl b => exact ⟨a, f b⟩
```

*2.3.* 결과의 두 번째 성분이 `C`를 증명하므로 `.2`를 고른다. 증명 `⟨a, Or.inr c⟩`는 `collapseOr`의 `inr` 경우를 지나고, 그 경우에서는 `f`를 전혀 쓰지 않는다. 논리합을 `Or.inl`로 만들었다면 증명 `b : B`가 필요했을 것이고, 두 번째 성분은 `f b`였을 것이다.

```lean
theorem collapseOrRight {A B C : Prop}
    (a : A) (c : C) (f : B → C) : C :=
  (collapseOr ⟨a, Or.inr c⟩ f).2
```

다음 검사는 `collapseOr`가 임의의 명제에 대해 진술한 타입을 가짐을 확인한다.

```lean
example {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C :=
  collapseOr h f

end Ch02
```

*더 읽을거리 · 자연 연역.* Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 편집본에서 [§§2.2.3–2.2.5, 47쪽부터](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47)를 읽는다. §2.2.4의 논리곱·논리합 규칙에 집중하고, 각 규칙을 이 장의 Lean 문법과 비교해 보자.

*더 읽을거리 · 종이 위의 규칙.* Simon Thompson, [_Type Theory and Functional Programming_](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/) (Addison-Wesley, 1991). 4장은 인쇄본 72쪽에서 논리곱 제거를, [인쇄본 76쪽](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/ttfp.pdf#page=89)에서 두 분기를 가진 논리합 제거를 진술한다. 문맥·도입·제거 판단을 종이에 쓸 때는 책 끝의 규칙표가 유용하다. 저자는 절판된 원판을 무료 PDF로 배포한다.

# 출처와 형식화
%%%
tag := "ch02-s6"
number := false
%%%

논리곱과 논리합의 규칙은 Mimram [§2.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47)를 따른다. Thompson의 4장은 같은 규칙을 문맥을 드러내어 제시한다. 연습문제와 Lean 증명은 이 책을 위해 새로 작성했다.

* *정의 2.1.* Mimram §2.2.4(논리곱)에 대응한다. Thompson 인쇄본 72쪽.
* *정의 2.2.* Mimram §2.2.4(논리합)에 대응한다. Thompson 인쇄본 76쪽.
* *연습문제 2.1, 2.3.* 자체 진술. Lean으로 검사됨 (`collapseOr`, `collapseOrRight`).
