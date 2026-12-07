-- English SHA-256: d40b4b3ccecd77bf795dac17252b428dd7028df160f2f9be80f03766eb7e182d
-- Terminology SHA-256: f7b321942a64dee972aeb40ca17ba0364fe7c8dfc7f7069575776eea0e411e2e
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "보충: 값과 타입" =>
%%%
tag := "ch21"
file := "chapter-21"
%%%

이 보충 장은 책의 첫 부분으로 돌아가며, [3장](chapter-03/index.html#ch03) 이후 어느 때든 읽을 수 있다. 앞 장들에서 선언은 모두 `name : type := term` 꼴이었고, Lean은 항을 타입에 대조해 검사했다. 3장에서는 닫힌 항으로 계산도 했다. `addOne 2`는 `3`으로 계산된다. 여기서는 그런 닫힌 항에서 습관 하나를 연습한다. 무엇이든 실행하기 전에 식의 타입을, 이어서 그 값을 예측하고, 타입 오류를 식이 가진 타입과 그 자리가 요구하는 타입 사이의 불일치로 읽는 습관이다.

칸이 여덟 개인 용기가 있고 그중 `k`칸을 이미 쓰고 있다고 하자. 물건 두 개를 더 넣으려 한다. 질문이 두 가지 생긴다. 넣은 뒤 쓰는 칸은 몇 개인가? 두 물건이 들어가는가? 첫 답은 수이고 둘째 답은 예 또는 아니요다. 둘째 답은 첫 답으로부터 계산하지만, 두 답의 타입은 `Nat`과 `Bool`로 서로 다르다. 둘 다 같은 계산에서 나왔더라도, 수를 약속한 선언에 예·아니요 답을 줄 수는 없다.

이 보충 장을 마치면 식에 대해 `#check`과 `#eval`이 무엇을 보고할지 예측하고, 타입 불일치에 나오는 두 타입이 각각 어디에서 왔는지 말하며, 선언을 고칠 수 있다.

# 타입을 먼저 선언하기
%%%
tag := "ch21-s1"
%%%

_The Little Typer_의 언어 Pie에서 `claim`은 이름과 그 기대 타입을 먼저 알리고, 이어서 `define`이 그 이름에 항을 붙인다. Lean은 둘을 한 선언에 적는다. `def plusTwo (k : Nat) : Nat := k + 2`에서 타입은 `:=` 앞에, 항은 그 뒤에 쓰며, Lean은 항을 결과 타입에 대조해 검사한다.

Pie 식 `(the Nat (add1 4))`과 Lean 식 `(Nat.succ 4 : Nat)`은 모두 타입이 `Nat`인 수 `5`를 가리킨다. Pie의 `the`와 Lean의 타입 표기 `(e : T)`는 읽는 사람이 기대하는 타입을 적는 자리다. Lean에서는 이 표기를 지워도 된다. `Nat.succ`의 입력 타입과 결과 타입이 이미 정해져 있기 때문이다.

*예 21.1.* `#check`은 식을 평가하지 않고 그 타입을 보고한다. 기대하는 결과 타입만 `Bool`로 바꾸면 거절된다.

```lean
namespace Ch21

#check Nat.succ 4
```

```lean -keep +error
#check (Nat.succ 4 : Bool)
```

Lean은 `Nat.succ 4`의 타입이 `Nat`인데 기대하는 타입은 `Bool`이라고 보고한다. 앞의 타입은 식에서, 뒤의 타입은 타입 표기에서 온다.

# 수와 판정
%%%
tag := "ch21-s2"
%%%

*정의 21.1.* 함수 `plusTwo`는 물건 두 개를 넣은 뒤 쓰는 칸의 수를 세고, `fitsTwoMore`는 그 수가 용량 여덟 이내인지 판정한다.

```lean
def plusTwo (k : Nat) : Nat := k + 2

def fitsTwoMore (k : Nat) : Bool :=
  decide (plusTwo k ≤ 8)
```

`plusTwo`에서 첫 번째 `Nat`은 입력의 타입이고 두 번째는 결과의 타입이다. 타입 `Nat`에는 자연수 `0`, `1`, `2`, …가 들어간다. `k`에 `4`를 대입하면 본문은 `4 + 2`가 되고 그 값은 `6`이다. 이 계산을 따라가는 동안 모든 식의 타입은 같은 `Nat`이다.

`fitsTwoMore`의 본문은 `decide (plusTwo k ≤ 8)`이다. 괄호 안의 식은 참이나 거짓일 수 있는 진술, 곧 명제다. 자연수의 크기 비교에는 판정 절차가 있고, `decide`는 그 절차를 실행해 Boolean 값 `true`나 `false`를 돌려준다. 입력 `4`에 대해 계산을 끝까지 따라가면 `6 ≤ 8`에 이르고, 이것이 성립하므로 결과는 `true`다.

*예 21.2.* 두 함수 모두 닫힌 입력에서 계산되므로 `rfl`이 값을 확인한다.

```lean
example : plusTwo 4 = 6 := rfl
example : fitsTwoMore 4 = true := rfl
```

# 연습문제
%%%
tag := "ch21-s3"
number := false
%%%

아래 Lean 편집기나 이 장의 코드를 내려받은 로컬 사본에서 연습문제를 풀어 보자.

*21.1.* 이미 일곱 칸을 쓰고 있다고 하자. 실행하기 전에 `plusTwo 7`과 `fitsTwoMore 7` 각각의 타입과 값을 적어라. 그다음 두 식 각각에 대해 `#check`과 `#eval`을 추가하고 네 결과를 예측과 비교하라. 각 식 옆에 그 값을 출력하는 데 어떤 계산이 필요했는지 적는다.

:::disclosure
힌트

종이를 쓰는 칸 수와 들어가는지 여부의 두 열로 나누어 보자. 첫 열에서는 덧셈이 끝나면 멈춘다. 둘째 열에서는 그 덧셈 결과를 다시 `8`과 비교해야 한다.
:::

*21.2.* `def tally : Nat := fitsTwoMore 7`을 추가하고 실행하라. 오류에서 Lean이 찾은 타입과 선언이 요구하는 타입을 순서대로 찾아라. 그다음 호출하는 함수를 바꿔 `tally`가 쓰는 칸 수를 기록하도록 그 줄을 고쳐라.

:::disclosure
힌트

오류 메시지에서 “has type” 다음의 타입은 `:=` 오른쪽 식에서 찾은 것이고, “expected to have type” 다음의 타입은 왼쪽 선언에서 온 것이다.
:::

*21.3.* 이번에는 이미 여섯 칸을 쓰고 있다고 하자. 두 물건이 더 들어갈지 예측한 뒤 실행해 보라. 일곱 칸일 때와 다른 값을 얻는다면 타입도 바뀌는가?

# 해답과 더 읽을거리
%%%
tag := "ch21-s4"
number := false
%%%

*21.1.* `7 + 2`는 `9`이므로 `plusTwo 7`의 타입은 `Nat`이고 값은 `9`다. `9 ≤ 8`이 성립하지 않으므로 `fitsTwoMore 7`의 타입은 `Bool`이고 값은 `false`다. 첫 값을 출력하는 데는 덧셈만 필요하고, 둘째 값에는 덧셈에 이어 비교가 필요하다.

```lean
#check plusTwo 7
#eval plusTwo 7
#check fitsTwoMore 7
#eval fitsTwoMore 7
```

*21.2.* 오른쪽에 `fitsTwoMore 7`이 있으면 식의 타입은 `Bool`이고, 선언한 타입 `Nat`이 기대되는 자리에 쓸 수 없으므로 Lean은 타입 불일치를 보고한다. 쓰는 칸 수를 기록하려면 오른쪽이 `plusTwo 7`이어야 한다.

```lean -keep +error
def tally : Nat := fitsTwoMore 7
```

```lean
def tally : Nat := plusTwo 7
```

*21.3.* 입력이 `6`이면 비교는 `8 ≤ 8`이고 이것이 성립하므로 `fitsTwoMore 6`은 `true`다. 일곱 칸일 때와 값은 다르지만 함수의 결과 타입은 여전히 `Bool`이다. 타입은 입력을 알기 전에 선언이 정한다.

```lean
example : fitsTwoMore 6 = true := rfl
```

다음 검사는 연습문제 21.1의 두 값을 확인한다.

```lean
example : plusTwo 7 = 9 := rfl
example : fitsTwoMore 7 = false := rfl

end Ch21
```

[5장](chapter-05/index.html#ch05)에서는 수가 한 걸음 더 나아간다. 벡터의 길이가 벡터 타입의 일부가 된다.

*더 읽을거리 · Pie의 판단과 자연수.* Daniel P. Friedman·David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). 식과 타입을 잇는 판단을 다루는 1장(2쪽)과 자연수 계산을 다루는 2장(32쪽)을 읽는다. [출판사 목차](https://mitpress.ublish.com/book/the-little-typer)

# 출처와 형식화
%%%
tag := "ch21-s5"
number := false
%%%

`claim`/`define`과 Lean 선언의 비교, `the`와 타입 표기의 비교는 _The Little Typer_ 1–2장을 따른다. 용기 예제, Boolean 판정, 연습문제는 그 생각을 연습하기 위해 이 책에서 새로 작성한 Lean 실험이다.

* *정의 21.1.* 자체 진술.
* *연습문제 21.1–21.3.* 자체 진술. Lean으로 검사됨 (`plusTwo`, `fitsTwoMore`, `tally`).
