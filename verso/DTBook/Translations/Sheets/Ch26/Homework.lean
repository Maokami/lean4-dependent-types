import DTBook.Translations.Ch26

/-!
# 5장 · 과제 시트

판독기를 확장하는 문제다. 각 `sorry`를 정의나 증명으로 바꾼다.
-/

namespace Dep

/-! ## 과제 5.4 (모드를 뒤집은 판독기)

두 번째 장치는 반대 규약을 쓴다. `true`는 함수를, `false`는 즉시 응답을 요청한다. 이
장치의 가족은 `R(b) = if b then (Bool → Bool) else Bool`, 곧
`unless b then Bool else (Bool → Bool)`이다.

`R`의 계산 규칙 두 개와 형성 규칙을 증명한다. 이어서 모드를 뒤집은 판독기
`readRev = λb. case b return z.R(z) of true ⇒ flip | false ⇒ true`를 정의하고, 5.6절처럼
`have` 연쇄로 그 타입 `Πb:Bool. R(b)`를 유도한다. 호출 `readRev true false`에 불 값
타입을 붙이고 실행한다. -/

def R (b : E) : E := .ite b (arr .bool .bool) .bool

theorem R_true : Conv (R (.lit true)) (arr .bool .bool) := sorry

theorem R_false : Conv (R (.lit false)) .bool := sorry

theorem R_typed (h : Has Γ b .bool) : Has Γ (R b) (.univ 0) := sorry

def readRev : E := sorry

theorem readRev_typed : Has Γ readRev (.pi .bool (R (.var 0))) := sorry

theorem readRev_call : Has [] (.app (.app readRev (.lit true)) (.lit false)) .bool := sorry

theorem readRev_runs : Steps (.app (.app readRev (.lit true)) (.lit false)) (.lit true) :=
  sorry

/-! ## 과제 5.5 (후처리기의 가족)

후처리기는 모드 `b`를 받아, 모드 `b`의 응답에서 같은 모드의 응답으로 가는 함수를
돌려준다. 이 가족은 `z ↦ T(z) → T(z)`이다. 이 가족을 `arr`를 써서 언어의 식
`postFamily`로 적는다.

4장의 인덱스 이동에 주의한다. 화살표의 공역은 화살표 자신의 바인더(응답) 아래에 있으므로,
그 안에서 모드 `z`는 `#0`이 아니라 `#1`이다. `arr`가 이 이동을 대신 해 준다. 이 가족이
`true`와 임의의 항 `q`를 넣었을 때 올바른 타입이 나옴을 증명한다. 또 가장 새로운 가정이
모드인 문맥 `.bool :: Γ`에서 이 가족이 타입임을 증명한다. 그런 다음 단순한 트리
`.pi (T (.var 0)) (T (.var 0))`에서 무엇이 잘못되는지 보인다. `true`를 넣어도 잘못 쓴
공역의 `#0`은 모드가 아니라 응답을 가리킨다. -/

def postFamily : E := sorry

theorem postFamily_true :
    inst postFamily (.lit true) = arr (T (.lit true)) (T (.lit true)) := sorry

theorem postFamily_at (q : E) : inst postFamily q = arr (T q) (T q) := sorry

theorem postFamily_typed : Has (.bool :: Γ) postFamily (.univ 0) := sorry

theorem wrongFamily_true :
    inst (.pi (T (.var 0)) (T (.var 0))) (.lit true) = .pi (T (.lit true)) (T (.var 0)) :=
  sorry

/-! ## 과제 5.6 (후처리기)

`post : Πb:Bool. T(b) → T(b)`를 다음과 같이 정의한다.
`post = λb. case b return z.(T(z) → T(z)) of true ⇒ flip | false ⇒ λg. λx. flip (g x)`.
즉시 모드에서는 불 값 응답을 뒤집고, 질의 모드에서는 돌려받은 함수를 `flip`과 합성한다.

`post`의 타입을 유도한다. 거짓 가지에서 `λg. λx. flip (g x)`의 기대 타입은
`T(false) → T(false)`이다. 안쪽 추상화는 `T(false)`에 대해 검사해야 하는데, 이것은 곱이
아니라 조건식이다. 먼저 `Bool → Bool`로 타입을 붙이고 변환한다. 이어서 열린 모드 `b`(문맥
`[.bool]`)에서 `post b`의 타입을 유도하고, 호출 `post false flip true`에 불 값 타입을 붙이고
실행한다. -/

def post : E := sorry

theorem post_typed : Has Γ post (.pi .bool postFamily) := sorry

theorem post_open : Has [.bool] (.app post (.var 0)) (arr (T (.var 0)) (T (.var 0))) := sorry

theorem post_call :
    Has [] (.app (.app (.app post (.lit false)) flipBit) (.lit true)) .bool := sorry

theorem post_runs :
    Steps (.app (.app (.app post (.lit false)) flipBit) (.lit true)) (.lit true) := sorry

end Dep
