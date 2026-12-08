import DTBook.Translations.Ch08

/-!
# 8장 · 과제 시트

합성의 진입점에 새 식 `send b`를 추가한다. 이 식이 나타내는 항은
`⟨b, read b⟩`다. 판독기에 주석을 붙여 쌍을 만들고 `Packet`에서 검사한다.
성공하면 `Packet`을 돌려준다. 주석이 붙은 판독기에 Π-Elim을 적용하면
둘째 성분의 타입 `T b`를 얻는다. 이로써 Σ-Intro의 전제가 어떻게 마련되는지 설명하고,
맨 쌍에는 합성 규칙을 추가하지 않은 채 이 규칙을 구현하자. 여기서는 바깥에
`send` 모양 하나만 추가한다. 모드와 기존 항은 계속 `E`의 식이다.
-/

namespace Dep.Check

def sendSheetReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

inductive SendSyntax where
  | ordinary (t : E)
  | send (mode : E)

/-! ## 과제 8.4 (전송의 합성 규칙)

기존 구문은 `infer`에 넘긴다. `send mode`에서는 판독기에 주석을 붙여
만든 쌍을 `check`로 검사한다. 판독기는 `sendSheetReader`를,
주석에는 `readerSignature`를 쓴다. `mismatch`와 `exhausted`는 그대로
돌려준다. 리터럴, 열린 모드, 불이 아닌 인자, 연료 0을 확인하자. -/

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := sorry

end Dep.Check
