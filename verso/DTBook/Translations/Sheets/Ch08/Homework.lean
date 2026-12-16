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

`send mode`를 펼친 항은 주어진 `sendTerm`이다. 기존 항은 같은 예산과 문맥으로
`infer`에 넘긴다. 전송에서는 같은 예산과 문맥에서 펼친 항을 `Packet`으로
`check`한다. 성공하면 `.ok Packet`을 주고 `.mismatch`와 `.exhausted`는
각각 그대로 돌려준다.

일반 명세 두 개와 구체적인 결과 등식을 모두 증명한다. 문맥에서 불 타입 항목을
빼거나 리터럴 전송의 예산을 13에서 14로 바꾸면 무엇이 달라질지 먼저 예측한다.
몇 번의 실행만으로 모든 예산·문맥·모드에서 규칙이 맞음을 보일 수 없는 이유를 설명한다. -/

def sendTerm (mode : E) : E :=
  .pair mode (.app (.ann sendSheetReader readerSignature) mode)

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := sorry

theorem inferWithSend_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithSend fuel Γ (.ordinary term) = infer fuel Γ term := sorry

theorem inferWithSend_answers :
    ∀ fuel Γ mode,
      (check fuel Γ (sendTerm mode) Packet = .ok () →
        inferWithSend fuel Γ (.send mode) = .ok Packet) ∧
      (check fuel Γ (sendTerm mode) Packet = .mismatch →
        inferWithSend fuel Γ (.send mode) = .mismatch) ∧
      (check fuel Γ (sendTerm mode) Packet = .exhausted →
        inferWithSend fuel Γ (.send mode) = .exhausted) := sorry

theorem sendLiteral_synth :
    inferWithSend 32 [] (.send (.lit false)) = .ok Packet := sorry

theorem sendOpen_synth :
    inferWithSend 32 [.bool] (.send (.var 0)) = .ok Packet := sorry

theorem sendFunction_mismatch :
    inferWithSend 32 [] (.send flipBit) = .mismatch := sorry

theorem sendZero_exhausted :
    inferWithSend 0 [] (.send (.lit true)) = .exhausted := sorry

theorem sendType_mismatch :
    inferWithSend 32 [] (.send .bool) = .mismatch := sorry

theorem sendUnbound_mismatch :
    inferWithSend 32 [] (.send (.var 0)) = .mismatch := sorry

theorem sendBelowBoundary_exhausted :
    inferWithSend 13 [] (.send (.lit false)) = .exhausted := sorry

theorem sendAtBoundary_synth :
    inferWithSend 14 [] (.send (.lit false)) = .ok Packet := sorry

/-! ## 과제 8.5 (불 부정의 규칙)

같은 명세를 `not operand`에 적용한다. 펼친 항은
`if operand then false else true`다. 펼친 항을 `Bool`로 검사해 성공하면
`Bool`을 합성하고 두 실패 응답은 그대로 돌려준다. 기존 항은 그대로 넘긴다.
두 갈래에 같은 타입을 줄 수 있는 이유를 말하고, 일반 명세와 실행 예를 증명한다. -/

inductive NotSyntax where
  | ordinary (term : E)
  | negate (operand : E)

def notTerm (operand : E) : E :=
  .ite operand (.lit false) (.lit true)

def inferWithNot (fuel : Nat) (Γ : List E) (t : NotSyntax) : Result E := sorry

theorem inferWithNot_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithNot fuel Γ (.ordinary term) = infer fuel Γ term := sorry

theorem inferWithNot_answers :
    ∀ fuel Γ operand,
      (check fuel Γ (notTerm operand) .bool = .ok () →
        inferWithNot fuel Γ (.negate operand) = .ok .bool) ∧
      (check fuel Γ (notTerm operand) .bool = .mismatch →
        inferWithNot fuel Γ (.negate operand) = .mismatch) ∧
      (check fuel Γ (notTerm operand) .bool = .exhausted →
        inferWithNot fuel Γ (.negate operand) = .exhausted) := sorry

theorem negateLiteral_synth :
    inferWithNot 32 [] (.negate (.lit false)) = .ok .bool := sorry

theorem negateOpen_synth :
    inferWithNot 32 [.bool] (.negate (.var 0)) = .ok .bool := sorry

theorem negateType_mismatch :
    inferWithNot 32 [] (.negate .bool) = .mismatch := sorry

theorem negateUnbound_mismatch :
    inferWithNot 32 [] (.negate (.var 0)) = .mismatch := sorry

theorem negateZero_exhausted :
    inferWithNot 0 [] (.negate (.lit true)) = .exhausted := sorry

end Dep.Check
