import DTBook.Translations.Ch29

/-!
# 8장 · 과제 시트

합성의 진입점에 새 식 `send b`를 추가한다. 이 식이 나타내는 항은
`⟨b, read b⟩`다. 새 규칙은 모드를 `.bool`에서 검사하고 성공하면 `Packet`을
돌려준다. 타입 주석을 붙인 판독기를 쓰면 Π-Elim으로 둘째 성분의 타입
`T b`를 얻을 수 있다. 이로써 Σ-Intro의 전제가 어떻게 마련되는지 설명하고,
맨 쌍에는 합성 규칙을 추가하지 않은 채 이 규칙을 구현하자. 여기서는 바깥에
`send` 모양 하나만 추가한다. 모드와 기존 항은 계속 `E`의 식이다.
-/

namespace Dep.Check

inductive SendSyntax where
  | ordinary (t : E)
  | send (mode : E)

/-! ## 과제 8.4 (전송의 합성 규칙)

기존 구문은 `infer`에 넘긴다. `send mode`에서는 `check`로 문맥과 모드를
확인한다. `mismatch`와 `exhausted`는 받는 대로 돌려준다. 모드가 리터럴인
경우, 열린 모드인 경우, 불이 아닌 경우, 예산이 0인 경우를 확인하자. -/

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := sorry

end Dep.Check
