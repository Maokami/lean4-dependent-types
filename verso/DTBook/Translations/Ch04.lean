-- English SHA-256: 7ca9708e935617ddd47770ac37c8e94560774bb3606495be2229ac65d44e0ce2
-- Terminology SHA-256: 36b162ff2a021aa011b7f2a119335d834a840d9a8934f6746d6524257d75d36c
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "귀납과 재귀" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

[3장](chapter-03/index.html#ch03)에서 등식이 성립하는 이유는 둘 중 하나였다. 양변이 같은 항으로 계산되거나, 가정이 빠진 고리를 채워 주어 그 가정으로 다시 썼다. 계산은 정의를 펼칠 수 있을 만큼 구체적인 입력을 필요로 했고, 다시 쓰기는 누군가 건네준 가정을 필요로 했다.

이제 수의 목록에서 원소의 개수를 세는 함수 `len`을 생각하고, 이어 붙인 목록의 개수가 두 개수의 합이라는 주장 `len (xs ++ ys) = len xs + len ys`가 _모든_ 목록 `xs`와 `ys`에 대해 성립하는지 묻자. 주어진 가정은 없다. 계산은 곧바로 멈춘다. `len`과 `++`는 모두 먼저 `xs`가 비었는지 머리가 있는지 묻는데, 변수 `xs`에는 답이 없기 때문이다. 그런데도 `[80, 80, 0]` 같은 특정한 목록마다 이 등식은 계산으로 확인할 수 있다.

모든 목록은 유한한 단계로 만들어진다. 빈 목록에서 출발해 머리를 하나씩 붙인다. 같은 구성을 따라가는 증명은 모든 목록을 다룬다. 빈 목록에 대해 주장을 증명한다. 그다음 목록 `tail`에 대해 주장이 성립한다고 가정하고 `x :: tail`에 대해 증명한다. 이것이 *구조적 귀납법*이고, `len`을 정의한 방식인 *구조적 재귀*와 짝을 이룬다. `tail`에 대한 재귀 호출이 `tail`에 대한 가정에 대응한다.

이 장에서는 목록 위의 함수를 구조적 재귀로 정의하고, 그 함수에 대한 등식을 구조적 귀납법으로 증명한다. 이 장을 마치면 `len (xs ++ ys) = len xs + len ys`를 증명하고, 증명의 어느 단계가 귀납가정을 쓰는지 설명하며, 귀납가정이 적용되도록 목표를 정리할 수 있다.

# 목록과 구조적 재귀
%%%
tag := "ch04-s1"
%%%

*정의 4.1 (목록).* 타입이 `List Nat`인 자연수 목록은 빈 목록 `[]`이거나, *머리* `x : Nat` 뒤에 *꼬리* `xs : List Nat`가 붙은 `x :: xs`다. 이 둘이 `List Nat`의 두 생성자다. 표기 `[80, 80, 0]`은 `80 :: 80 :: 0 :: []`를 줄인 것이다.

*정의 4.2 (길이).* 함수 `len`은 생성자마다 등식 하나로 정의한다. 빈 목록의 길이는 0이다. 머리가 있는 목록은 머리의 값과 상관없이 꼬리보다 원소가 하나 많다.

```lean
namespace Ch04

def len : List Nat → Nat
  | [] => 0
  | _ :: tail => (len tail).succ
```

여기서 `k.succ`는 다음 수 `k + 1`이고, 밑줄은 머리의 값을 쓰지 않는다는 뜻이다. 같은 값도 따로따로 센다. 이 정의는 *구조적 재귀*다. 재귀 호출은 입력의 직접적인 부분인 `tail`에 대해서만 일어난다. 그래서 호출할 때마다 더 짧은 목록을 다루고, 계산은 끝난다.

*예 4.1.* `[80, 80, 0]`을 세면 세 단계를 내려가 `0`을 돌려주는 빈 꼬리에 닿고, 돌아오면서 다음 수를 세 번 취한다.

$$`\mathrm{len}\,[80,80,0] = (\mathrm{len}\,[80,0])+1 = ((\mathrm{len}\,[0])+1)+1 = (((\mathrm{len}\,[\,])+1)+1)+1 = 3.`

```lean
#eval len [80, 80, 0]
```

이어 붙이기 `xs ++ ys`도 왼쪽 인자에 대한 재귀로 정의된다. 그 두 등식은 보조정리 `List.nil_append`와 `List.cons_append`로 쓸 수 있다.

$$`[\,] \mathbin{+\!\!+} ys = ys \qquad (x :: xs) \mathbin{+\!\!+} ys = x :: (xs \mathbin{+\!\!+} ys).`

`len`과 `++`가 모두 왼쪽 목록을 따라 재귀하므로, 왼쪽 목록을 두 경우로 나누면 둘 다 계산이 진행된다.

# 구조적 귀납법
%%%
tag := "ch04-s2"
%%%

*정의 4.3 (목록에 대한 구조적 귀납법).* $`P`를 목록의 성질이라 하자. 모든 목록 $`xs`에 대해 $`P(xs)`를 증명하려면 $`P([\,])`를 증명하고, 모든 머리 $`x`와 꼬리 $`t`에 대해 $`P(t)`를 가정하고 $`P(x :: t)`를 증명하면 충분하다. 가정 $`P(t)`를 *귀납가정*이라고 한다.

$$`\frac{P([\,]) \qquad \forall x\,t,\ P(t) \Rightarrow P(x :: t)}{\forall xs,\ P(xs)}`

구조적 귀납법은 구조적 재귀의 증명 쪽 짝이다. 재귀 함수는 꼬리에 대해 자신을 호출하고, 귀납적 증명은 꼬리에 대한 귀납가정을 쓴다. Mimram §6.4.3은 둘이 왜 같은 더 작은 입력을 가리키는지 설명한다. Lean에서 `induction xs with`는 두 경우 `| nil => ...`과 `| cons x tail ih => ...`를 열고, 여기서 `ih`가 귀납가정이다.

*정리 4.1.* 모든 목록 `xs`에 대해 `len xs`는 Lean 라이브러리 함수가 계산한 길이 `xs.length`와 같다.

```lean
theorem len_eq_length (xs : List Nat) :
    len xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [len, ih]
```

*증명.* `xs`에 대한 구조적 귀납법을 쓴다. 빈 목록에서는 양변이 `0`으로 계산되므로 `rfl`이 목표를 닫는다. `x :: tail`에서 목표는 `len (x :: tail) = (x :: tail).length`다. `len`을 한 번 펼치면 좌변이 `(len tail).succ`가 되고, 귀납가정 `ih : len tail = tail.length`가 이를 `tail.length.succ`로 바꾼다. 우변은 `tail.length + 1`이고 같은 수다. $`\square`

귀납법 없이는 `rfl`로 이 정리를 증명할 수 없다. 변수 `xs`에는 `len`의 어느 등식도 적용되지 않는다. Lean은 `xs`가 어느 생성자로 만들어졌는지 알 수 없기 때문이다. `induction` 전술은 경우마다 생성자 하나씩, 바로 그 정보를 제공한다.

# 보조정리로 다시 쓰기
%%%
tag := "ch04-s3"
%%%

귀납 단계의 목표가 귀납가정과 정확히 같은 모양인 경우는 드물다. 먼저 관련된 정의의 등식으로, 때로는 덧셈에 관한 사실로 목표를 다시 써서 `ih`의 좌변이 나타나게 한다. 전술 `simp only [r₁, r₂]`는 나열한 등식만으로 목표를 다시 쓰고, 양변이 같아지면 목표를 닫는다. 목록에 `len` 같은 정의 이름을 넣으면 그 정의의 등식들을 뜻한다.

아래에서는 덧셈에 관한 사실 두 개를 쓴다. `Nat.zero_add`는 `0 + n = n`을 진술한다. 덧셈은 _둘째_ 인자를 따라 재귀하므로 변수 `n`에 대해 `0 + n`은 계산되지 않고, 그래서 증명이 필요하다. `Nat.succ_add`는 `n.succ + m = (n + m).succ`를 진술하며, 왼쪽 피가수의 다음 수 연산을 바깥으로 옮긴다.

*예 4.2.* `Nat.succ_add`로 한 번 다시 쓰면 양변이 같아진다.

```lean
example (a b : Nat) : a.succ + b = (a + b).succ := by
  simp only [Nat.succ_add]
```

# 연습문제
%%%
tag := "ch04-s4"
number := false
%%%

아래 Lean 편집기나 이 장의 코드를 내려받은 로컬 사본에서 연습문제를 풀어 보자.

*4.1.* 연습문제 4.2의 정리를 `rfl` 하나로 증명해 보라. Lean은 `len`의 어느 등식을 펼쳐야 하며, 왜 그 등식을 고를 수 없는가?

*4.2.* 이어 붙인 목록의 길이가 두 길이의 합임을 증명하라. 왼쪽 목록으로 경우를 나누고 `ys`는 끝까지 그대로 둔다.

```lean -keep
theorem len_append (xs ys : List Nat) :
    len (xs ++ ys) = len xs + len ys := by
  sorry
```

:::disclosure
힌트

`induction xs with`의 경우 이름은 `nil`과 `cons x tail ih`다. 빈 경우에는 `simp [len]`으로 시작한다. 다른 경우에는 `List.cons_append`로 좌변을 펼친 뒤 `len`의 등식과 `ih`를 적용한다. 왼쪽 피가수에서 다음 수 연산을 바깥으로 꺼내는 보조정리는 `Nat.succ_add`다.
:::

:::disclosure
힌트 2

증명의 목표를 단계별로 적으면 다음과 같다.

* `nil` 직후: 목표는 `len ([] ++ ys) = len [] + len ys`다. 왼쪽이 빈 목록인 이어 붙이기와 `len`을 펼치면 `len ys = 0 + len ys`가 된다. 변수 왼쪽의 0은 `Nat.zero_add`로 없앤다.
* `cons` 직후: 목표는 `len ((x :: tail) ++ ys) = len (x :: tail) + len ys`다. 아직 `ih`의 좌변이 보이지 않는다. `List.cons_append`와 `len`의 둘째 등식으로 펼친다.
* 펼친 뒤: 목표는 `(len (tail ++ ys)).succ = (len tail).succ + len ys`다. 이제 `ih`가 `tail ++ ys`의 길이를 합으로 다시 쓴다.
* `ih` 적용 뒤: 목표는 `(len tail + len ys).succ = (len tail).succ + len ys`다. 우변에 `Nat.succ_add`를 적용하면 양변이 같은 모양이 된다.
:::

*4.3.* `len`이 머리를 세지 않도록 정의되었다고 하자. 즉 둘째 등식이 꼬리의 길이를 그대로 돌려준다. 연습문제 4.2에 해당하는 등식은 여전히 참인가? `len [9, 9, 0] = 3`처럼 비어 있지 않은 표본을 검사하면 잘못된 정의가 걸러지지만 이어 붙이기 정리로는 걸러지지 않는 이유를 설명하라.

*4.4.* 목록 끝에 원소 하나를 붙이면 길이가 1 늘어난다. 새 원소의 값이 영향을 주는가? `len_append`를 써서 등식을 증명하라.

```lean -keep
theorem len_snoc (xs : List Nat) (n : Nat) :
    len (xs ++ [n]) = len xs + 1 := by
  sorry
```

:::disclosure
힌트

`n`이 무엇이든 `len [n]`은 어떻게 계산되는가?
:::

# 해답과 더 읽을거리
%%%
tag := "ch04-s5"
number := false
%%%

*4.1.* 좌변 `len (xs ++ ys)`는 `xs ++ ys`의 첫 생성자를 알아야 하고, 그러려면 `xs`의 첫 생성자를 알아야 한다. 변수 `xs`에는 들여다볼 생성자가 없으므로 계산이 멈추고 양변은 다른 항으로 남는다.

```lean -keep +error
example (xs ys : List Nat) :
    len (xs ++ ys) = len xs + len ys := rfl
```

*4.2.* 빈 목록을 앞에 붙이면 `ys`가 되고, `0 + len ys`는 `len ys`와 같다. `cons` 경우에는 좌변이 `(len (tail ++ ys)).succ`가 된다. 꼬리에 대한 귀납가정으로 안쪽 길이를 `len tail + len ys`로 바꾸면 `Nat.succ_add`로 정리한 우변과 일치한다.

```lean
theorem len_append (xs ys : List Nat) :
    len (xs ++ ys) = len xs + len ys := by
  induction xs with
  | nil => simp [len]
  | cons x tail ih =>
    simp only [List.cons_append, len, ih, Nat.succ_add]
```

`len`의 둘째 등식을 `len tail + 1`로 썼다면 펼친 직후의 목표는 `len (tail ++ ys) + 1 = (len tail + 1) + len ys`이고, `ih`로 다시 쓰면 좌변은 `(len tail + len ys) + 1`이 된다. 자연수에서 `k + 1`은 `k.succ`로 계산되므로 같은 보조정리 `Nat.succ_add`로 증명을 마칠 수 있다.

*4.3.* 참이다. 잘못된 정의는 모든 목록에 `0`을 돌려주고, `0 = 0 + 0`은 성립한다. 이 함수에 대해서도 이어 붙이기 정리가 참이므로, 그 정리의 증명은 원소를 세기는 하는지에 대해 아무것도 말해 주지 않는다. 길이를 아는 표본 하나가 이 정의를 걸러 낸다. 명세가 보통 일반 법칙과 몇 개의 구체적인 값을 함께 담는 이유가 여기에 있다.

```lean
def zeroLen : List Nat → Nat
  | [] => 0
  | _ :: tail => zeroLen tail

example (xs ys : List Nat) :
    zeroLen (xs ++ ys) = zeroLen xs + zeroLen ys := by
  induction xs with
  | nil => simp [zeroLen]
  | cons x tail ih => simp [zeroLen, ih]

example : zeroLen [9, 9, 0] ≠ 3 := by decide
```

*4.4.* 영향을 주지 않는다. 원소 하나짜리 목록의 길이는 원소가 무엇이든 `1`이므로 `len [n]`은 `1`로 계산된다. 두 번째 목록을 `[n]`으로 두고 `len_append`를 적용한다.

```lean
theorem len_snoc (xs : List Nat) (n : Nat) :
    len (xs ++ [n]) = len xs + 1 :=
  len_append xs [n]
```

다음 검사는 구체적인 값 두 개와 `len_append`의 타입을 확인한다.

```lean
example : len [9, 9, 0] = 3 := rfl
example : len [] = 0 := rfl
example (a b : List Nat) :
    len (a ++ b) = len a + len b :=
  len_append a b

end Ch04
```

*더 읽을거리 · Agda의 귀납법.* Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 편집본에서 Agda의 귀납 원리를 다루는 [§6.4.3, 300쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=300)을 읽는다. 더 작은 인자에 대한 결과로 목표를 다시 쓰는 자리를 찾아보자. 이어서 두 생성자로 목록을 정의하는 [§6.4.5, 303쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303)을 읽는다.

*더 읽을거리 · Pie의 목록과 귀납.* Daniel P. Friedman·David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). 5장(108쪽)은 목록을 소개하고, 7장은 귀납의 각 단계에서 목표의 모양이 어떻게 바뀌는지 설명한다. [출판사 목차](https://mitpress.ublish.com/book/the-little-typer)

# 출처와 형식화
%%%
tag := "ch04-s6"
number := false
%%%

목록, 구조적 재귀, 구조적 귀납법은 Mimram [§6.4.3](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=300)과 [§6.4.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303)를 따른다. 연습문제와 Lean 증명은 이 책을 위해 새로 작성했다.

* *정의 4.1.* Mimram §6.4.5에 대응한다.
* *정의 4.3.* Mimram §6.4.3에 대응한다.
* *정리 4.1.* 자체 진술. Lean으로 검사됨 (`len_eq_length`).
* *연습문제 4.2–4.4.* 자체 진술. Lean으로 검사됨 (`len_append`, `len_snoc`).
