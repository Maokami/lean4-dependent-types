-- English SHA-256: b1533c307a63cbbfcb32f1bc076427cf522e8482ed05d87a57eb77675f99bf32
-- Terminology SHA-256: 4b1206787b928030533748b218c3e8d594ae1043054b2b9c0dad1c67539cd425
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "검사를 거친 조회" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

[5장](chapter-05/index.html#ch05)의 함수 `getAt`은 길이가 `n`인 벡터를 타입 `Fin n`의 위치에서 읽었다. 이 함수를 호출하는 쪽이 증명 `i < n`을 대야 한다. `⟨2, by decide⟩`처럼 프로그램에 적힌 위치라면 프로그램을 검사할 때 증명을 찾는다. 하지만 위치는 프로그램 바깥에서 들어오는 경우가 많다. 사용자가 입력하거나, 파일에서 읽거나, 실행 중에 계산한다. 그런 위치는 평범한 자연수이고, 그에 대한 증명은 미리 존재하지 않는다.

`Nat`에서 `Fin n`으로 건너가는 다리가 필요하다. 수를 한 번 검사하는 타입 `Nat → Option (Fin n)`의 함수다. 검사가 성공하면 `some p`를 돌려주고, 위치 `p`는 증명을 지니고 있으므로 안전하게 읽는 데 쓸 수 있다. 검사가 실패하면 `none`을 돌려주고, 호출한 쪽은 요청이 범위를 벗어났음을 알게 된다. 길이가 `3`일 때 입력 `2`는 `2 < 3`의 증명과 함께 위치 `2`를 주어야 한다. 입력 `3`은 `3 < 3`이 거짓이므로 `none`을 주어야 한다.

이런 함수의 타입이 곧 명세는 아니다. 입력을 무시하고 언제나 위치 `0`을 돌려주는 함수도 (`n > 0`이기만 하면) 타입이 맞고, 그 결과에서 읽는 것도 완벽하게 안전하다. 단지 엉뚱한 원소를 읽을 뿐이다. 그래서 올바른 검사가 하는 일을 정리로 진술한다. 요청한 번호를 보존하고, 번호가 범위 안이면 언제나 성공하며, 번호가 범위 밖일 때 그리고 그때에만 실패한다. 그다음 검사와 읽기를 합성하고, 조회가 검사를 통과한 바로 그 위치를 읽는다는 것을 증명한다.

이 증명들은 `checkIndex n i = some p`처럼 계산 결과에 대한 가정에서 출발해 그 계산이 무엇을 했는지 되짚어야 한다. 이 장에서는 그런 추론에 쓰는 전술을 소개하고, 검사와 조회를 정의하며, 그 성질들을 진술한다. 이 장을 마치면 그 성질을 모두 증명하고, 잘못된 구현이 가장 먼저 어긋나는 성질이 무엇인지 설명할 수 있다.

# 계산 결과에서 거꾸로 추론하기
%%%
tag := "ch06-s1"
%%%

가정 `h`가 함수의 결과에 대한 등식을 진술하면, `h` 안에서 함수를 펼치고 계산의 경우를 나눌 수 있다. 각 경우는 계산이 알아낸 사실을 더해 주고, 어떤 경우에는 `h`가 성립할 수 없게 된다. 다음 전술이 이 일을 한다.

* `unfold f at h`는 가정 `h` 안에서 `f`의 정의를 펼친다.
* `split at h`는 `h` 안의 `if`나 `match`로 경우를 나눈다. 각 경우는 자기 분기의 조건을 새 가정으로 받는다.
* `assumption`은 타입이 목표와 같은 가정으로 목표를 닫는다.
* `contradiction`은 가정들이 서로 모순일 때 목표를 닫는다. 예를 들어 어떤 가정이 `none`과 `some p`처럼 서로 다른 생성자나 서로 다른 두 수를 같다고 할 때다.
* `h : some k = some 8`에 대한 `cases h`는 생성자가 단사라는 사실을 써서 `k`를 `8`과 동일시하고 대입한다.
* `constructor`는 목표 `P ↔ Q`를 두 방향 `P → Q`와 `Q → P`로 나눈다.
* `by_cases hp : P`는 증명을 `hp : P`인 경우와 `hp : ¬P`인 경우로 나눈다.
* `simp [hp] at h`는 `hp`를 써서 가정 `h`를 정리한다. `h`가 `False`가 되면 목표가 닫힌다.

*예 6.1.* 함수 `mark`는 `true`이면 `8`을, `false`이면 `0`을 적는다. 결과가 `8`이라는 것을 알면 입력을 되찾을 수 있다. `split at h` 뒤 첫 경우의 가정에는 조건 `b = true`가 있고, `assumption`이 이를 쓴다. 둘째 경우에서 `h`는 `0 = 8`을 진술하고, `contradiction`이 이를 기각한다.

```lean
namespace Ch06

def mark (b : Bool) : Nat := if b then 8 else 0

example (b : Bool) (h : mark b = 8) : b = true := by
  unfold mark at h
  split at h
  · assumption
  · contradiction
```

*예 6.2.* 두 `some` 값은 내용이 같을 때만 같다.

```lean
example (k : Nat) (h : some k = some 8) : k = 8 := by
  cases h
  rfl
```

*예 6.3.* 판정 가능한 명제 `P`에 대해, 명제 자체와 그것을 검사하는 `if`는 일치한다. 역방향에서는 `¬P`인 경우가 가정 `flag`를 `False`로 바꾼다.

```lean
example (P : Prop) [Decidable P] :
    P ↔ (if P then True else False) := by
  constructor
  · intro hp
    simp [hp]
  · intro flag
    by_cases hp : P
    · exact hp
    · simp [hp] at flag
```

# 위치 검사
%%%
tag := "ch06-s2"
%%%

*정의 6.1 (위치 검사).* 함수 `checkIndex n i`는 `i < n`이면 `Fin n`의 위치 `i`를, 아니면 `none`을 돌려준다.

```lean
def checkIndex (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none
```

*의존 if* `if h : c then t else e`는 조건의 증명에 이름을 붙인다. 분기 `t`에서는 `h : c`를, 분기 `e`에서는 `h : ¬c`를 쓸 수 있다. 여기서 `h : i < n`은 `Fin n`이 요구하는 증명 필드 그 자체이므로, 참 분기에서 위치 `⟨i, h⟩`를 만들 수 있다.

*예 6.4.* 길이가 `3`일 때 입력 `2`는 검사를 통과하고 입력 `3`은 통과하지 못한다.

```lean
example : checkIndex 3 2 = some ⟨2, by decide⟩ := rfl
example : checkIndex 3 3 = none := rfl
```

*정의 6.2 (올바른 검사).* 함수 $`c : \mathbb{N} \to \mathrm{Option}\,(\mathrm{Fin}\ n)`가 모든 $`i`와 $`p`에 대해 다음 세 성질을 만족하면 길이 $`n`에 대한 *올바른 검사*라고 한다.

1. 값 보존: $`c(i) = \mathrm{some}\ p`이면 $`p`의 번호는 $`i`다.
2. 범위 안의 성공: $`i < n`이면 어떤 $`p`에 대해 $`c(i) = \mathrm{some}\ p`다.
3. 정확한 실패: $`c(i) = \mathrm{none}`일 필요충분조건은 $`n \le i`다.

각 성질은 잘못된 구현 하나씩을 걸러 낸다. 값 보존은 언제나 위치 `0`을 돌려주는 검사를 걸러 낸다. 성공은 언제나 `none`을 돌려주는, 안전하지만 쓸모없는 검사를 걸러 낸다. 정확한 실패는 경계를 고정한다. 예를 들어 마지막 위치까지 거절하는 검사를 걸러 낸다.

# 검사를 거친 조회
%%%
tag := "ch06-s3"
%%%

*정의 6.3 (검사를 거친 조회).* 함수 `getChecked xs i`는 `i`를 `xs`의 길이와 대조해 검사하고, 그 결과로 얻은 위치에서 `xs`를 읽는다.

```lean
def getChecked {α : Type} {n : Nat} (xs : Vector α n)
    (i : Nat) : Option α :=
  (checkIndex n i).map xs.get
```

`Option.map f`는 `some`의 내용에 `f`를 적용하고 `none`은 그대로 둔다. 그래서 `xs.get`은 검사를 통과한 위치에서만 실행되고, 실패한 검사는 그대로 호출한 쪽에 전달된다. 조회는 호출한 쪽에 증명을 요구하지 않는다. 증명은 검사에서 나온다.

`getChecked`의 명세는 이 함수를 `checkIndex`와 연결한다. `i`의 검사가 위치 `p`로 성공하면 조회는 정확히 `xs.get p`를 돌려준다. 조회를 다르게 구현하더라도 같은 계약을 만족해야 하므로, 호출하는 쪽이 기대는 것은 구현이 아니라 계약이다.

# 연습문제
%%%
tag := "ch06-s4"
number := false
%%%

아래 Lean 편집기나 이 장의 코드를 내려받은 로컬 사본에서 연습문제를 풀어 보자.

*6.1.* 값 보존을 증명하라. 검사가 `p`로 성공하면 `p`의 번호는 `i`다. 참 분기에서는 두 `some` 값이 같다는 가정을 쓴다. 거짓 분기에서 `none`이 `some p`와 같을 수 있는가?

```lean -keep
theorem checkIndex_val {n i : Nat} {p : Fin n}
    (h : checkIndex n i = some p) : p.val = i := by
  sorry
```

:::disclosure
힌트

`unfold checkIndex at h` 다음에 `split at h`를 시도한다. 참인 경우에는 `cases h`로 결과 위치를 동일시하고, 거짓인 경우에는 가정 자체가 모순이다.
:::

*6.2.* 범위 안의 성공을 증명하라. `h : i < n`이 주어졌을 때 성공한 결과를 _실제로_ 만들어 제시한다. 존재 명제 `∃ p, ...`에는 증인 `p`와 그 증인에 대한 등식의 증명이 모두 필요하다.

```lean -keep
theorem checkIndex_exists {n i : Nat} (h : i < n) :
    ∃ p, checkIndex n i = some p := by
  sorry
```

:::disclosure
힌트

증인의 타입은 `Fin n`이다. 번호와 상한의 증명을 명시적으로 짝지어 넣고, `simp [checkIndex, h]`로 등식을 확인한다.
:::

*6.3.* 정확한 실패를 증명하라. `↔`에는 두 방향이 필요하다. `i < n`인 경우와 그 밖의 경우에 양변이 각각 어떤 진릿값을 갖는지 표로 써 보자. 실패 조건 `n ≤ i`를 `n < i`로 바꾸면 진술이 깨지는 가장 작은 입력은 무엇인가?

```lean -keep
theorem checkIndex_none (n i : Nat) :
    checkIndex n i = none ↔ n ≤ i := by
  sorry
```

:::disclosure
힌트

`by_cases h : i < n`으로 나눈다. 쓰기 전에 `#check`로 `Nat.not_le_of_lt`와 `Nat.le_of_not_lt`의 타입을 먼저 보자.
:::

*6.4.* 다음 세 조회의 결과를 예측하라. 범위 안의 위치, 끝 바로 다음 위치, 빈 벡터에서의 조회다. 그다음 평가해 보라.

```lean
#eval getChecked #v[11, 23, 47] 2
#eval getChecked #v[11, 23, 47] 3
#eval getChecked (#v[] : Vector Nat 0) 0
```

*6.5.* 검사를 거친 위치에서의 조회가 바로 그 위치를 읽는다는 것을 증명하라. 임의의 `xs`, `i`, `p`를 다룬다.

```lean -keep
theorem getChecked_some {α : Type} {n i : Nat}
    (xs : Vector α n) {p : Fin n}
    (h : checkIndex n i = some p) :
    getChecked xs i = some (xs.get p) := by
  sorry
```

:::disclosure
힌트

`xs`와 `p`는 그대로 둔다. `getChecked`를 펼친 뒤 검사 결과가 나타난 자리를 `h`로 `some p`로 바꾼다. 그러면 `Option.map`은 어느 생성자에서 계산되는가?
:::

*6.6.* `checkIndex`의 참 분기가 `⟨i, h⟩` 대신 위치 `0`을 돌려준다고 하자. `0 ≤ i < n`이므로 이 위치도 범위 안에 있다. 길이 `3`과 입력 `2`로, 위 정리 중 어느 것이 이 구현을 가장 먼저 거부해야 하는지 설명하라.

*6.7.* 실패한 검사는 실패한 조회를 준다는 것을 증명하라. 쓰는 가정을 연습문제 6.5의 가정과 비교해 보자.

```lean -keep
theorem getChecked_none {α : Type} {n i : Nat}
    (xs : Vector α n) (h : checkIndex n i = none) :
    getChecked xs i = none := by
  sorry
```

*6.8.* 길이가 `0`에서 `1`이 되면 위치 `0`의 조회 결과는 어떻게 달라지는가? 두 결과를 함께 증명하라.

```lean -keep
theorem getChecked_zero :
    (getChecked (#v[] : Vector String 0) 0,
      getChecked #v["x"] 0) = (none, some "x") := by
  sorry
```

:::disclosure
힌트

검사는 위치를 길이와 비교한다. `0 < 0`과 `0 < 1` 중 어느 것이 성립하는가?
:::

# 해답과 더 읽을거리
%%%
tag := "ch06-s5"
number := false
%%%

*6.1.* 참 분기는 `some ⟨i, h⟩`를 돌려주고, 이 값은 번호 `i`를 그대로 담는다. 이것이 `some p`와 같다는 가정에서 `cases h`가 두 위치를 동일시하면 등식은 `rfl`로 닫힌다. 거짓 분기에서 가정은 서로 다른 생성자 `none`과 `some p`를 같다고 하므로 모순이다.

```lean
theorem checkIndex_val {n i : Nat} {p : Fin n}
    (h : checkIndex n i = some p) : p.val = i := by
  unfold checkIndex at h
  split at h
  · cases h
    rfl
  · contradiction
```

*6.2.* 위치 `⟨i, h⟩`가 증인이고, `h`를 쥔 채 `checkIndex n i`를 계산하면 `some ⟨i, h⟩`가 된다.

```lean
theorem checkIndex_exists {n i : Nat} (h : i < n) :
    ∃ p, checkIndex n i = some p := by
  exact ⟨⟨i, h⟩, by simp [checkIndex, h]⟩
```

*6.3.* `i < n`이면 검사는 `some`을 돌려주므로 좌변은 거짓이고, `n ≤ i`도 거짓이다. 그렇지 않으면 검사는 `none`을 돌려주므로 좌변은 참이고, `n ≤ i`가 성립한다. 두 경우 모두 양변이 일치한다. 엄격한 조건 `n < i`로 바꾸면 입력 `n = i = 0`에서 진술이 깨진다. 검사는 `none`을 돌려주지만 `0 < 0`은 거짓이다.

```lean
theorem checkIndex_none (n i : Nat) :
    checkIndex n i = none ↔ n ≤ i := by
  by_cases h : i < n
  · simp [checkIndex, h, Nat.not_le_of_lt h]
  · simp [checkIndex, h, Nat.le_of_not_lt h]

example : checkIndex 0 0 = none ∧ ¬ (0 < 0) :=
  ⟨rfl, by decide⟩
```

*6.4.* 세 결과는 `some 47`, `none`, `none`이다. 함수 `getChecked`는 검사를 통과한 위치에서만 `get`을 실행한다.

```lean
example : getChecked #v[11, 23, 47] 2 = some 47 := rfl
example : getChecked #v[11, 23, 47] 3 = none := rfl
example : getChecked (#v[] : Vector Nat 0) 0 = none := rfl
```

*6.5.* `getChecked`를 펼치고 `h`로 검사 결과를 `some p`로 바꾼다. 그러면 `Option.map`이 `p`에 `xs.get`을 적용해 `some (xs.get p)`가 되므로 `simp [getChecked, h]`가 목표를 닫는다.

```lean
theorem getChecked_some {α : Type} {n i : Nat}
    (xs : Vector α n) {p : Fin n}
    (h : checkIndex n i = some p) :
    getChecked xs i = some (xs.get p) := by
  simp [getChecked, h]
```

*6.6.* 길이 `3`과 입력 `2`에서 잘못된 검사는 번호가 `0`인 위치를 돌려준다. 값 보존(연습문제 6.1)은 번호 `2`를 요구하므로 가장 먼저 실패하는 정리는 `checkIndex_val`이다. 나머지 성질은 여전히 성립한다. 잘못된 검사는 올바른 검사와 정확히 같은 입력에서 성공하고 실패한다. 잘못된 검사와 그 결과는 다음과 같다.

```lean
def checkZero (n i : Nat) : Option (Fin n) :=
  if h : i < n then
    some ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) h⟩
  else none

example : (checkZero 3 2).map Fin.val = some 0 := rfl
```

*6.7.* 같은 펼치기가 통하고, 이번에는 `h`가 검사 결과를 `none`으로 바꾸며 `Option.map`은 `none`을 그대로 둔다. 연습문제 6.5에는 성공한 위치 `p`가 필요했다. 이 증명에는 실패했다는 사실만 필요하고 위치는 전혀 나타나지 않는다.

```lean
theorem getChecked_none {α : Type} {n i : Nat}
    (xs : Vector α n) (h : checkIndex n i = none) :
    getChecked xs i = none := by
  simp [getChecked, h]
```

*6.8.* 검사는 위치가 길이보다 작은지 묻는다. `0 < 0`은 거짓이고 `0 < 1`은 참이므로 같은 위치라도 두 벡터에서 결과가 갈린다. 양변이 닫힌 항이므로 `rfl`이 계산으로 확인한다.

```lean
theorem getChecked_zero :
    (getChecked (#v[] : Vector String 0) 0,
      getChecked #v["x"] 0) = (none, some "x") :=
  rfl
```

다음 검사는 네 일반 정리의 타입과 구체적인 조회 세 개를 확인한다.

```lean
example {n i : Nat} {p : Fin n}
    (h : checkIndex n i = some p) : p.val = i :=
  checkIndex_val h
example {n i : Nat} (h : i < n) :
    ∃ p, checkIndex n i = some p :=
  checkIndex_exists h
example (n i : Nat) : checkIndex n i = none ↔ n ≤ i :=
  checkIndex_none n i
example {α : Type} {n i : Nat} (xs : Vector α n)
    {p : Fin n} (h : checkIndex n i = some p) :
    getChecked xs i = some (xs.get p) :=
  getChecked_some xs h
example : getChecked #v["a", "b"] 1 = some "b" := rfl
example : getChecked #v["a", "b"] 2 = none := rfl
example : getChecked (#v[] : Vector Bool 0) 0 = none :=
  rfl

end Ch06
```

[7장](chapter-07/index.html#ch07)부터 이 책의 둘째 부분이 시작된다. Lean 함수의 성질을 증명하는 대신, 고유한 항과 평가 규칙을 가진 작은 언어를 직접 정의하고 그 언어의 성질을 증명한다.

*더 읽을거리 · 선택값, 벡터, 유한 집합.* Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 편집본에서 Agda의 선택값·벡터·유한 집합을 다루는 [§§6.4.6–6.4.8, 303–305쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303)과 의존 함수를 다루는 [§8.1.10, 377쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)을 읽는다. 이 장의 프로그램은 이 재료들을 결합해 새로 만든 것이며 책에서 가져온 것이 아니다.

*더 읽을거리 · 수 안의 안전.* Daniel P. Friedman·David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018)의 14장(294쪽)은 받아들이는 위치를 제한해 실패할 수 없는 조회를 만든다. 이 장의 두 부분과 비교해 보자. 5장의 `getAt`은 유효한 위치만 받고, `checkIndex`는 검사하지 않은 수에서 그런 위치를 만들어 낸다. [출판사 목차](https://mitpress.ublish.com/book/the-little-typer)

# 출처와 형식화
%%%
tag := "ch06-s6"
number := false
%%%

재료는 Mimram [§§6.4.6–6.4.8](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303)과 [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)을 따른다. 검사, 조회, 그 명세, 연습문제와 Lean 증명은 이 책을 위해 새로 작성했다.

* *정의 6.1–6.3.* 자체 진술.
* *연습문제 6.1–6.3.* 자체 진술. Lean으로 검사됨 (`checkIndex_val`, `checkIndex_exists`, `checkIndex_none`).
* *연습문제 6.5, 6.7, 6.8.* 자체 진술. Lean으로 검사됨 (`getChecked_some`, `getChecked_none`, `getChecked_zero`).
