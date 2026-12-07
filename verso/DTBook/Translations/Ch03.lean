-- English SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
-- Terminology SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "계산과 동등성" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

[1장](chapter-01/index.html#ch01)과 [2장](chapter-02/index.html#ch02)에서 가장 작은 명제는 임의의 명제였다. `A`, `B`, `C`는 무엇이든 될 수 있었고 우리는 그 안을 들여다보지 않았다. 증명은 증거를 이리저리 옮기기만 했다. 이제부터는 명제가 자료에 대해서도 말한다. 그런 명제 중 가장 단순한 것은 등식이다. 함수 `addOne n = n + 1`에 대한 `addOne 2 = 3`이 그 예다.

`addOne 2 = 3`은 왜 참인가? 정의를 펼치면 `2 + 1`이 되고, 계산하면 `3`이 된다. Lean은 이 계산을 스스로 수행하므로 증명은 항 `rfl` 하나다. 이번에는 두 변수 `m`과 `n`을 두고 `addOne m = addOne n`인지 묻자. 계산은 양변을 `m + 1`과 `n + 1`로 펼친 뒤 멈춘다. 이 항들 어디에도 `m`과 `n`이 같은 수라는 정보는 없다. 일반적으로 두 수는 다르고, 이 등식은 거짓이다.

`h : m = n`이 _주어지면_ 이 등식을 증명할 수 있다. 하지만 `h`는 증거이지 계산 규칙이 아니며, Lean은 계산할 때 가정을 참고하지 않는다. `h`를 쓰려면 어디에 쓸지 말해야 한다. 목표에서 `m`을 `n`으로 다시 쓰면 양변이 같은 항이 된다.

그러니 등식이 성립하는 이유는 두 가지일 수 있다. 양변이 같은 항으로 계산되어 성립할 수도 있고, 명시적으로 써야 하는 증거 덕분에 성립할 수도 있다. 이 장은 둘을 구별한다. 이 장을 마치면 `rfl`이 등식을 닫을지 예측하고, 가정으로 목표를 양방향으로 다시 쓰며, `addOne`이 같은 입력을 같은 출력으로 보낸다는 것을 증명할 수 있다.

# 등식과 계산
%%%
tag := "ch03-s1"
%%%

*정의 3.1 (등식).* 타입 `α`와 항 `a b : α`에 대해 `a = b`는 명제다. 도입 규칙은 모든 항이 자기 자신과 같다고 말한다.

$$`\frac{}{\Gamma \vdash \mathsf{rfl} : a = a}`

*정의 3.2 (정의적 동등성).* 두 항이 정의를 펼치고 계산을 수행한 뒤 같은 항이 되면 두 항은 *정의적으로 같다*. Lean의 검사기는 정의적으로 같은 타입을 구별하지 않는다. 특히 `a`와 `b`가 정의적으로 같으면 `a = b`와 `a = a`가 계산을 고려할 때 같은 타입이므로, `rfl`은 언제나 `a = b`의 증명으로 받아들여진다.

*예 3.1.* 함수 `addOne`은 인자에 1을 더한다. `addOne 2`를 펼치면 `2 + 1`이고 계산하면 `3`이므로 `rfl`이 등식을 증명한다.

```lean
namespace Ch03

def addOne (n : Nat) := n + 1

example : addOne 2 = 3 := rfl
```

*예 3.2.* 변수의 값을 알 필요가 없는 한 계산은 변수 위에서도 진행된다. `addOne m`을 펼치면 `m + 1`이 되고, 이것이 바로 우변이다.

```lean
example (m : Nat) : addOne m = m + 1 := rfl
```

# 계산이 멈추는 곳
%%%
tag := "ch03-s2"
%%%

자연수의 덧셈은 둘째 인자에 대한 재귀로 정의된다. `k + 0`은 `k`로, `k + (j + 1)`은 `(k + j) + 1`로 계산된다. 둘째 인자가 변수이면 두 등식 중 어느 것도 적용되지 않아 계산이 멈춘다. 첫째 인자가 변수이면 계산은 진행되지만 변수는 그대로 남는다.

가정 `h : m = n`이 있어도 이 사정은 달라지지 않는다. 이 가정은 문맥에 있는 타입 `m = n`의 항이고, 검사기는 두 항을 비교할 때 문맥을 보지 않는다. 따라서 `h`를 쓸 수 있는 상황이라도 `m`과 `n`으로 계산되는 두 항은 서로 다른 항이다.

*예 3.3.* 좌변 `m + 0`은 `m`으로 계산되지만 `m`과 `n`은 서로 다른 변수이므로 `rfl`은 거절된다.

```lean -keep +error
example (m n : Nat) (h : m = n) : m + 0 = n := rfl
```

Lean은 타입이 `?a = ?a` 꼴인 `rfl`과 목표 `m + 0 = n` 사이의 타입 불일치를 보고한다. 어떤 항 하나도 양변에서 `?a` 역할을 동시에 할 수 없다.

# 등식으로 다시 쓰기
%%%
tag := "ch03-s3"
%%%

등식의 제거 규칙은 같은 것을 같은 것으로 바꿔 쓰게 해 준다. Mimram(§§6.6.1–6.6.2)은 등식을 반사성 하나만을 생성자로 가진 귀납 타입으로 정의한다. 그래서 `a = b`의 증명을 제거하는 일은 `b`가 `a`인 경우를 다루는 일과 같다.

*정리 3.1 (수송).* `h : a = b`이고 술어 `P`에 대해 `P a`가 성립하면 `P b`도 성립한다.

```lean
theorem transport {α : Type} (P : α → Prop) {a b : α}
    (h : a = b) (pa : P a) : P b := by
  cases h
  exact pa
```

*증명.* 전술 `cases h`가 등식을 제거한다. `a = b`의 증명을 만드는 방법은 `rfl`뿐이고, 그러면 `b`는 `a`일 수밖에 없다. 제거한 뒤의 목표는 `P a`이고 `pa`가 이를 증명한다. $`\square`

*정의 3.3 (다시 쓰기).* `h : a = b`에 대해 전술 `rw [h]`는 목표에 나타나는 `a`를 모두 `b`로 바꾼다. 이 단계의 근거는 정리 3.1이다. 그런 다음 `rw`는 `rfl`로 목표를 닫아 보지만, 이 확인은 덧셈 같은 일반 정의를 펼치지 않으므로 양변이 이미 같은 항일 때만 성공한다. 변형 `rw [← h]`는 반대 방향으로 다시 써서 `b`를 `a`로 바꾼다. 편집기에서 `\l`을 입력하면 `←`가 된다.

*예 3.4.* `h`로 다시 쓰면 예 3.3의 목표가 `n + 0 = n`으로 바뀐다. 양변이 같은 항은 아니므로 `rw`는 목표를 열어 둔다. 이제 계산이 증명을 마무리한다. `n + 0`은 `n`으로 계산되므로 `rfl`이 성공한다.

```lean
example (m n : Nat) (h : m = n) : m + 0 = n := by
  rw [h]
  rfl
```

이 증명의 두 단계는 두 종류의 등식을 쓴다. 다시 쓰는 단계는 증거를 쓰고, 마지막 `rfl`은 계산을 쓴다.

# 연습문제
%%%
tag := "ch03-s4"
number := false
%%%

아래 Lean 편집기나 이 장의 코드를 내려받은 로컬 사본에서 연습문제를 풀어 보자.

*3.1.* 먼저 아래 정리의 증명으로 `rfl`을 시도해 보라. 실패를 예 3.1과 비교하라. Lean이 같다고 보지 못한 두 항은 무엇인가? 그다음 `h`를 써서 정리를 증명하라.

```lean -keep
theorem addOne_congr (m n : Nat) (h : m = n) :
    addOne m = addOne n := by
  sorry
```

:::disclosure
힌트

목표를 종이에 쓰고 `m`이 나타나는 곳을 표시한다. `h`의 좌변과 일치하는 곳을 `h`의 우변으로 바꾼다. 그러고 나면 양변에서 함수 이름과 인자가 어떻게 보이는가?
:::

*3.2.* 이번에는 가정의 방향이 반대다. `rw [← h]`로 정리를 증명하라. 실행하기 전에 다시 쓴 뒤 목표에 두 이름 중 어느 것이 남을지 예측하라.

```lean -keep
theorem addOne_congr_symm (m n : Nat) (h : n = m) :
    addOne m = addOne n := by
  sorry
```

*3.3.* 두 변수에 `addOne`을 두 번씩 적용해 보자. 계산만으로 두 결과가 같아지는가? `addOne_congr`를 써서 등식을 증명하라.

```lean -keep
theorem addOne_twice_congr (i j : Nat) (h : i = j) :
    addOne (addOne i) = addOne (addOne j) := by
  sorry
```

:::disclosure
힌트

먼저 안쪽 적용에 대한 등식을 얻는다. 그 등식이 바로 바깥쪽 적용에 필요한 가정이다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch03-s5"
number := false
%%%

*3.1.* 수 `2`에 대해서는 펼치고 계산하면 `addOne 2`가 `3`이 된다. 변수에 대해서는 양변이 `m + 1`과 `n + 1`로 계산된 뒤, 문맥에 `h`가 있어도 거기서 계산이 멈춘다.

```lean -keep +error
example (m n : Nat) (h : m = n) :
    addOne m = addOne n := rfl
```

`rw [h]` 뒤에는 양변이 모두 `addOne n`이 되고, `rw`가 `rfl`로 목표를 닫는다.

```lean
theorem addOne_congr (m n : Nat) (h : m = n) :
    addOne m = addOne n := by
  rw [h]
```

*3.2.* 가정 `h : n = m`의 우변이 `m`이므로 `rw [← h]`는 `m`을 `n`으로 바꾼다. 이름 `n`이 남고 목표는 `addOne n = addOne n`이 된다.

```lean
theorem addOne_congr_symm (m n : Nat) (h : n = m) :
    addOne m = addOne n := by
  rw [← h]
```

*3.3.* 같아지지 않는다. 양변은 `i + 1 + 1`과 `j + 1 + 1`로 계산되고, `i`와 `j`를 잇는 것은 `h`뿐이다. 안쪽의 `addOne_congr`가 `addOne i = addOne j`를 증명하고, 그 증명이 바깥쪽 적용의 가정이 된다.

```lean
theorem addOne_twice_congr (i j : Nat) (h : i = j) :
    addOne (addOne i) = addOne (addOne j) :=
  addOne_congr _ _ (addOne_congr _ _ h)
```

다음 검사는 `addOne_congr`의 타입과 닫힌 계산 하나를 더 확인한다.

```lean
example (i j : Nat) (h : i = j) : addOne i = addOne j :=
  addOne_congr i j h
example : addOne 30 = 31 := rfl

end Ch03
```

닫힌 식의 타입과 값을 예측하는 연습을 더 하고 싶다면 [21장](chapter-21/index.html#ch21)의 보충 장을 보자.

*더 읽을거리 · 두 종류의 등식.* Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 편집본에서 귀납 타입으로서의 등식과 그 증명의 사용을 다루는 [§§6.6.1–6.6.2, 316쪽부터](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316)를, 정의적 동등성을 다루는 [§8.1.4, 374쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374)과 함께 읽는다. 두 곳이 설명하는 두 활동, 곧 등식의 증명을 _쓰는_ 일과 같은 결과로 계산되는 두 항을 같은 것으로 취급하는 일을 구별하자. 그런 다음 이 장의 연습문제에서 두 변수를 잇는 가정을 찾아보자.

*더 읽을거리 · Pie의 같음.* Daniel P. Friedman·David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). 8장은 등식을 타입으로 소개하고 16장에서 다시 다룬다. [출판사 목차](https://mitpress.ublish.com/book/the-little-typer)

# 출처와 형식화
%%%
tag := "ch03-s6"
number := false
%%%

귀납 타입으로서의 등식과 그 제거는 Mimram [§§6.6.1–6.6.2](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316)를, 정의적 동등성은 [§8.1.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374)를 따른다. 연습문제와 Lean 증명은 이 책을 위해 새로 작성했다.

* *정의 3.1.* Mimram §6.6.1에 대응한다.
* *정의 3.2.* Mimram §8.1.4에 대응한다.
* *정리 3.1.* Mimram §6.6.2에 대응한다. Lean으로 검사됨 (`transport`).
* *연습문제 3.1–3.3.* 자체 진술. Lean으로 검사됨 (`addOne_congr`, `addOne_congr_symm`, `addOne_twice_congr`).
