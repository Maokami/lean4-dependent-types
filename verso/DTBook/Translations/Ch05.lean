-- English SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
-- Terminology SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "길이와 위치" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

[4장](chapter-04/index.html#ch04)의 함수 `len`은 목록을 다 만든 뒤에 그 길이를 계산했다. 타입 `List Nat` 자체는 길이에 대해 아무것도 말하지 않는다. `[11, 23, 47]`과 `[]`는 같은 타입을 가진다. 목록에 원소가 몇 개인지 알려면 `len`을 실행해야 한다.

위치로 원소를 읽기 시작하면 이것이 곧 문제가 된다. 원소가 셋인 목록의 위치는 `0`, `1`, `2`다. 위치 `3`을 요청하면 답이 없다. 위치가 평범한 자연수라면 타입 어디에도 위치와 목록의 관계가 드러나지 않는다. 그래서 모든 읽기가 실패에 대비해야 하고, 코드를 읽는 사람은 어느 읽기가 안전한지 타입만 보고는 알 수 없다.

의존 타입은 길이를 타입 안에 넣는다. 타입이 `Vector Nat 3`인 값은 원소를 정확히 세 개 가진다. 타입이 `Fin 3`인 값은 수 하나와 그 수가 `3`보다 작다는 증명의 쌍이다. _같은_ `n`에 대해 `Vector Nat n`과 `Fin n`을 받는 함수는 언제나 원소를 돌려줄 수 있다. 대가는 위치를 만들 때 치른다. 위치마다 부등식의 증명이 따라붙고, 벡터가 자라면 새 타입을 얻으므로 이전 길이에 맞춘 위치는 다시 만들어야 한다.

이 장에서는 `Vector`와 `Fin`을 소개하고 그 경계를 실험한다. 이 장을 마치면 범위 안의 위치를 만들고, 어떤 부등식이 위치를 거절할지 예측하며, 원소의 타입이 같은데도 `Vector Nat 3`과 `Vector Nat 4`가 왜 다른 타입인지, 빈 벡터에는 왜 위치가 하나도 없는지 설명할 수 있다.

# 길이에 의존하는 타입
%%%
tag := "ch05-s1"
%%%

*정의 5.1 (벡터).* 타입 `α`와 자연수 `n`에 대해 `Vector α n`은 타입 `α`의 원소를 정확히 `n`개 가진 열들의 타입이다. 길이 `n`은 타입의 일부다. 이처럼 값에 따라 달라지는 타입을 *의존 타입*이라고 한다. 예를 들어 `#v[5, 8]`의 타입은 `Vector Nat 2`다.

Mimram(§§6.4.7–6.4.8)은 Agda에서 빈 벡터와 머리 붙이기라는 두 생성자로 벡터 타입을 정의한다. 그래서 생성자를 하나 쓸 때마다 길이가 1씩 늘어난다. _The Little Typer_는 `8` 하나를 담은 벡터를 `(the (Vec Nat 1) (vec:: 8 vecnil))`로 쓴다. Lean에서 같은 값은 `(#v[8] : Vector Nat 1)`이다. 두 식 모두 원소 타입 `Nat`과 길이 `1`을 밝힌다. Lean은 리터럴만 보고도 길이를 알아낼 수 있다.

*예 5.1.* Lean은 원소 하나짜리 벡터를 길이 `1`에서 받아들인다. 기대 길이만 `2`로 바꾸면 거절된다.

```lean
namespace Ch05

#check (#v[8] : Vector Nat 1)
```

```lean -keep +error
#check (#v[8] : Vector Nat 2)
```

Lean은 타입 불일치를 보고한다. `#v[8]`의 타입은 `Vector Nat 1`인데 기대하는 타입은 `Vector Nat 2`라는 것이다. 원소 타입은 일치한다. 길이 `1`과 `2`가 서로 다른 수이므로 두 타입이 다르다.

Lean의 `Vector`는 Agda나 Pie와 다르게 구현되어 있다. 배열 하나와, 그 배열의 크기가 `n`이라는 증명의 묶음이다. 이 장의 실험, 곧 증명 필드를 가진 `Fin`과 `push`는 이 Lean 구조를 쓴다. 세 체계 모두에서 생각은 같다. 길이는 타입 안에 나타나는 값이다.

# 상한보다 작은 위치
%%%
tag := "ch05-s2"
%%%

*정의 5.2 (유한한 위치).* 자연수 `n`에 대해 `Fin n`은 `i : Nat`과 `h : i < n`의 쌍 `⟨i, h⟩`들의 타입이다. 첫 성분은 위치 번호이고 둘째 성분은 그 번호가 범위 안에 있다는 증명이다. 따라서 `Fin n`의 원소는 번호가 `0`, …, `n - 1`인 정확히 `n`개다. 특히 `Fin 0`에는 원소가 없다.

*예 5.2.* 벡터 `#v[5, 8]`의 위치는 `0`과 `1`이다. 위치 `1`은 `(⟨1, by decide⟩ : Fin 2)`로 쓴다. 여기서 `by decide`는 두 수에 `<`의 판정 절차를 실행해 닫힌 비교 `1 < 2`를 증명한다. 이 위치를 읽으면 두 번째 원소 `8`을 얻는다.

```lean
example : #v[5, 8].get ⟨1, by decide⟩ = 8 := rfl
```

*정의 5.3 (위치 읽기).* 벡터 `row3`는 원소 세 개를 가지고, `getAt`은 그중 하나를 읽는다.

```lean
def row3 := #v[11, 23, 47]

def getAt {n : Nat} (row : Vector Nat n) (pos : Fin n) :
    Nat :=
  row.get pos
```

인자 `{n : Nat}`은 암묵적이다. Lean은 호출할 때마다 `row`의 타입에서 이 값을 정한다. `row`가 `n`을 정하고 나면 `pos`의 타입도 같은 `n`을 써야 한다. Mimram §8.1.10은 이런 함수를 의존 곱, 곧 뒤쪽 인자의 타입에 앞쪽 인자가 나타나는 Π 타입으로 읽는다.

$$`\mathrm{getAt} : \Pi\,(n : \mathbb{N}).\ \mathrm{Vector}\ \mathbb{N}\ n \to \mathrm{Fin}\ n \to \mathbb{N}.`

`Nat`을 임의의 타입 `α`로 바꾸면 `Vector α n`에도 같은 관계가 성립한다. `getAt`에 _없는_ 것에 주목하자. 범위를 벗어난 위치를 처리하는 경우가 없다. 타입이 `Fin n`인 값은 모두 범위 안에 있으므로 이 함수에는 언제나 돌려줄 원소가 있다. `i < n`을 증명할 의무는 함수에서 위치를 만드는 쪽으로 옮겨 갔다.

# 벡터 늘리기
%%%
tag := "ch05-s3"
%%%

함수 `push`는 벡터 끝에 원소 하나를 붙인다. 그 타입 `Vector α n → α → Vector α (n + 1)`은 길이가 1 늘어난다는 사실을 기록한다.

```lean
def row4 := row3.push 59
```

`row4`의 타입은 `Vector Nat (3 + 1)`이고, 계산하면 `Vector Nat 4`다. 기존 원소는 위치를 그대로 유지하고 `59`가 새 위치 `3`을 차지한다.

위치는 한 길이에서 다음 길이로 넘어가지 않는다. 타입이 `Fin 3`인 값은 타입이 `Fin 4`인 값이 아니다. `row4`의 위치 `2`를 읽으려면 이번에는 `2 < 4`의 증명과 함께 `⟨2, _⟩`를 다시 만든다. 번호는 같지만 증명할 의무가 다르다. 같은 이유로 `Vector Nat 3`과 `Vector Nat 4`는 서로 다른 타입이므로, 길이 `3`인 벡터를 약속한 선언에 `row4`를 줄 수 없다.

# 연습문제
%%%
tag := "ch05-s4"
number := false
%%%

아래 Lean 편집기나 이 장의 코드를 내려받은 로컬 사본에서 연습문제를 풀어 보자.

*5.1.* `row3`의 마지막 위치 번호와 그 자리에 든 원소를 종이에 적어라. 그다음 `sorry`를 알맞은 `i`에 대한 `⟨i, by decide⟩`로 바꿔 `last3`을 정의하고 `getAt row3 last3`을 평가하라. `#check row3`과 `#check last3`도 추가하라. 두 타입 중 어느 쪽에 길이가, 어느 쪽에 상한이 나타나는가?

```lean -keep
def last3 : Fin 3 := sorry
```

:::disclosure
힌트

칸 세 개를 그리고 왼쪽부터 `0`으로 시작해 번호를 쓴다. 마지막 칸의 번호와 칸의 개수를 구별하자.
:::

*5.2.* `last3`은 그대로 두고, 새 이름으로 번호가 `last3`보다 1 큰 `Fin 3`을 만들어 보라. Lean이 증명하지 못한 부등식은 무엇인가? 확인한 뒤에는 실패한 정의를 주석 처리한다.

*5.3.* `row4`의 새 마지막 원소의 위치 `last4`를 정의하고 `getAt row4 last4`를 평가하라. 타입의 상한은 직접 써넣는다.

```lean -keep
def last4 : Fin 4 := sorry
```

:::disclosure
힌트

`push` 뒤에 칸을 하나 더 그린다. 연습문제 5.2에서 실패한 엄격한 부등식을 새 상한으로 다시 써 보자.
:::

*5.4.* `def stale : Vector Nat 3 := row4`를 추가하라. Lean이 추론한 길이와 선언이 요구한 길이를 기록한 뒤 선언을 고쳐라. 원소의 타입이 같은데도 `row3`과 `row4`를 같은 타입의 인자에 넘길 수 없는 이유를 한 문장으로 써 보자.

*5.5.* 빈 벡터를 시험해 보자. `def blank : Vector Nat 0 := #v[]`와 `def firstOfBlank : Fin 0 := ⟨0, by decide⟩`를 차례로 추가하라. 두 정의 중 어느 것이 거절되며, 어떤 부등식이 실패하는가?

*5.6.* 길이가 `4`가 된 뒤 `row4`의 위치 `2`에는 무엇이 들어 있는가? 증명하라.

```lean -keep
theorem oldLast : getAt row4 ⟨2, by decide⟩ = 47 := by
  sorry
```

:::disclosure
힌트

`push`는 새 원소를 위치 `3`에 쓴다. 위치 `2`의 원소는 어떻게 되는가? 양변은 모두 닫힌 항이다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch05-s5"
number := false
%%%

*5.1.* 위치는 `0`, `1`, `2`이므로 마지막 위치의 증명은 `2 < 3`을 보여야 한다. 그 위치의 원소는 `47`이다. `row3`의 타입 `Vector Nat 3`에는 길이가, `last3`의 타입 `Fin 3`에는 상한이 나타난다.

```lean
def last3 : Fin 3 := ⟨2, by decide⟩

#eval getAt row3 last3
#check row3
#check last3
```

*5.2.* `⟨3, by decide⟩`를 `Fin 3`으로 만들려면 `3 < 3`이 필요한데 이는 거짓이다. 벡터를 읽기도 전에, 위치를 만드는 단계에서 정의가 실패한다.

```lean -keep +error
def afterLast3 : Fin 3 := ⟨3, by decide⟩
```

*5.3.* `push` 뒤의 타입은 `Vector Nat (3 + 1)`이고 계산하면 `Vector Nat 4`다. 이제 `3 < 4`가 성립하므로 같은 번호 `3`으로 `Fin 4`를 만들 수 있고, 읽으면 새 원소 `59`를 얻는다.

```lean
def last4 : Fin 4 := ⟨3, by decide⟩

#eval getAt row4 last4
```

*5.4.* 우변의 타입은 `Vector Nat (3 + 1)`인데 선언은 `Vector Nat 3`을 요구한다. 선언은 `Vector Nat 4`여야 한다. 원소 타입 `Nat`은 일치하지만 길이 인덱스 `3`과 `4`는 서로 다른 수이고, 길이는 타입의 일부다.

```lean -keep +error
def stale : Vector Nat 3 := row4
```

```lean
example : Vector Nat 4 := row4
```

*5.5.* 빈 벡터는 받아들여진다. 위치는 거절된다. `Fin 0`을 만들려면 `0 < 0`의 증명이 필요하기 때문이다. 빈 벡터에는 위치가 없으므로 그 위에서 `getAt`을 호출할 일도 결코 없다.

```lean
example : Vector Nat 0 := #v[]
```

```lean -keep +error
def firstOfBlank : Fin 0 := ⟨0, by decide⟩
```

*5.6.* `push`는 위치 `2`의 기존 원소를 그대로 두고 위치 `3`에 `59`를 쓰므로, `row4`의 위치 `2`에는 여전히 `47`이 들어 있다. 번호는 `row3`에서와 같지만 `row4`에 필요한 증명은 `2 < 4`다. 양변은 모두 `47`로 계산된다.

```lean
theorem oldLast : getAt row4 ⟨2, by decide⟩ = 47 :=
  rfl
```

다음 검사는 위치와 그 위치에서 읽은 값을 확인한다.

```lean
example : last3.val = 2 := rfl
example : last4.val = 3 := rfl
example : getAt row3 last3 = 47 := rfl
example : getAt row4 last4 = 59 := rfl

end Ch05
```

*더 읽을거리 · Agda의 벡터와 유한 집합.* Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 편집본에서 Agda가 길이로 인덱스를 붙인 벡터와 그 위치 역할을 하는 유한 집합을 정의하는 [§§6.4.6–6.4.8, 303–305쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303)을 읽는다. 이어서 [§8.1.10, 377쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)을 읽고, Π 타입에서 앞 인자가 뒤 인자의 타입 어디에 나타나는지 찾아보자.

*더 읽을거리 · Pie의 목록과 벡터.* Daniel P. Friedman·David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). 5장(108쪽)에서 목록의 타입은 원소 타입을 정하지만 길이는 정하지 않는다. 6장(128쪽)의 `Vec`는 둘 다 정하며, 이 장은 길이가 왜 타입에 들어가야 하는지 설명한다. 14장(294쪽)은 유효한 위치만 받는 함수라는 생각을 전개한다. Lean의 `List Nat`과 `Vector Nat n`을 같은 순서로 비교해 보자. [출판사 목차](https://mitpress.ublish.com/book/the-little-typer) · [같은 판본의 목차 (ETH 도서관)](https://toc.library.ethz.ch/objects/pdf03/e01_978-0-262-53643-1_01.pdf#page=2)

*더 읽을거리 · 값에 의존하는 타입.* Rob Nederpelt·Herman Geuvers, [_Type Theory and Formal Proof: An Introduction_](https://doi.org/10.1017/CBO9781139567725) (Cambridge University Press, 2014), §5.2(105쪽)는 항에 의존하는 타입을 다룬다. [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

# 출처와 형식화
%%%
tag := "ch05-s6"
number := false
%%%

벡터와 유한한 위치는 Mimram [§§6.4.7–6.4.8](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303)을, `getAt`을 Π 타입으로 읽는 방식은 [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)을 따른다. 배열 기반 `Vector`, `Fin`의 증명 필드, `push` 실험은 Lean에 고유한 부분이다. 연습문제와 Lean 코드는 이 책을 위해 새로 작성했다.

* *정의 5.1.* Mimram §§6.4.7–6.4.8에 대응한다. _The Little Typer_ 6장.
* *정의 5.2.* Mimram §§6.4.7–6.4.8에 대응한다. _The Little Typer_ 14장.
* *정의 5.3.* 자체 진술. Π 타입으로 읽는 방식은 Mimram §8.1.10에 대응한다.
* *연습문제 5.1–5.6.* 자체 진술. Lean으로 검사됨 (`last3`, `last4`, `oldLast`).
