import DTBook.Translations.Ch08

/-!
# 8장 · 해답

8.1에서 안쪽 적용은 `T(false)`를 돌려주고 바깥 적용은 `Bool → Bool`을
드러낸다. 모드가 `true`면 `Bool`을 드러내고 멈춘다. 8.2에서는 정의역의
걸음을 Cong-Π로 들어 올리고 공역에는 Refl을 쓴다. 트리가 처음부터 다르고 아직
걸음이 하나 남았으므로 비교 연료가 0이면 예산을 소진한다. 8.3에서는 왼쪽 끝점이
곧바로 맞고 오른쪽 끝점에서는 If-False를 한 번 쓴다. 오른쪽 끝점이 리터럴
`false`라면 서로 다른 트리에서 멈춘다.
-/

namespace Dep.Check

def sheetReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

def sheetReaderType : E := .pi .bool (T (.var 0))

theorem readerFalse_derivation :
    Has [] (.app (.app (.ann sheetReader sheetReaderType) (.lit false)) (.lit true)) .bool := by
  have signature : Has [] sheetReaderType (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  have family : Has [.bool, .bool] (T (.var 0)) (.univ 0) := T_typed (.var .here)
  have onBranch : Has [.bool] (.lit true) (inst (T (.var 0)) (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have offBranch : Has [.bool] flipBit (inst (T (.var 0)) (.lit false)) :=
    .conv flipBit_typed (.symm T_false) (T_typed .lit)
  have reader : Has [] sheetReader sheetReaderType :=
    .lam signature (Has.elim (i := 0) family (.var .here) onBranch offBranch)
  have inner : Has [] (.app (.ann sheetReader sheetReaderType) (.lit false)) (T (.lit false)) :=
    Has.app (A := .bool) (B := T (.var 0)) (.ann signature reader) .lit
  have deferred : Has [] (.app (.ann sheetReader sheetReaderType) (.lit false)) (.pi .bool .bool) :=
    .conv inner T_false arr_bool_typed
  exact Has.app (A := .bool) (B := .bool) deferred .lit

theorem readerFalse_synth :
    infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
      (.lit false)) (.lit true)) = .ok .bool := rfl

theorem nestedProduct_compares :
    (match compare 1 (.pi (T (.lit true)) .bool) (.pi .bool .bool) with
     | .ok _ => true
     | _ => false) = true := rfl

theorem openReflexivity_checks :
    check 32 [.bool] (.refl (.var 0))
      (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0))) =
      .ok () := rfl

/-! ### 연습 8.2(b)

Cong-If로 안쪽 If-False를 들어 올리고, 바깥에서 If-True를 쓴다. 열린 조건은
첫 걸음을 내딛지 못하므로 예산 0에서도 원래 트리에서 멈춘다. -/

theorem readerFamily_headFuel :
    ((whnf 1 (T m)).bind (fun head => .ok head.val)) = .exhausted ∧
    ((whnf 2 (T m)).bind (fun head => .ok head.val)) = .ok .bool ∧
    ((whnf 0 (T (.var 0))).bind (fun head => .ok head.val)) =
      .ok (T (.var 0)) :=
  ⟨rfl, rfl, rfl⟩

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

-- 첫째 성분은 Bool에서 검사를 통과한다. 주석 붙은 판독기는 그 모드에서
-- 가족을 인스턴스화한 타입을 반환해 Σ-Intro의 둘째 성분 전제를 채운다.
def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := match t with
  | .ordinary term => infer fuel Γ term
  | .send mode => (check fuel Γ (sendTerm mode) Packet).bind (fun () => .ok Packet)

theorem inferWithSend_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithSend fuel Γ (.ordinary term) = infer fuel Γ term := rfl

theorem inferWithSend_answers :
    ∀ fuel Γ mode,
      (check fuel Γ (sendTerm mode) Packet = .ok () →
        inferWithSend fuel Γ (.send mode) = .ok Packet) ∧
      (check fuel Γ (sendTerm mode) Packet = .mismatch →
        inferWithSend fuel Γ (.send mode) = .mismatch) ∧
      (check fuel Γ (sendTerm mode) Packet = .exhausted →
        inferWithSend fuel Γ (.send mode) = .exhausted) := by
  intro fuel Γ mode
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [inferWithSend, h] <;> rfl

theorem sendLiteral_synth :
    inferWithSend 32 [] (.send (.lit false)) = .ok Packet := rfl

theorem sendOpen_synth :
    inferWithSend 32 [.bool] (.send (.var 0)) = .ok Packet := rfl

theorem sendFunction_mismatch :
    inferWithSend 32 [] (.send flipBit) = .mismatch := rfl

theorem sendZero_exhausted :
    inferWithSend 0 [] (.send (.lit true)) = .exhausted := rfl

theorem sendType_mismatch :
    inferWithSend 32 [] (.send .bool) = .mismatch := rfl

theorem sendUnbound_mismatch :
    inferWithSend 32 [] (.send (.var 0)) = .mismatch := rfl

theorem sendBelowBoundary_exhausted :
    inferWithSend 13 [] (.send (.lit false)) = .exhausted := rfl

theorem sendAtBoundary_synth :
    inferWithSend 14 [] (.send (.lit false)) = .ok Packet := rfl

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

def inferWithNot (fuel : Nat) (Γ : List E) (t : NotSyntax) : Result E := match t with
  | .ordinary term => infer fuel Γ term
  | .negate operand => (check fuel Γ (notTerm operand) .bool).bind (fun () => .ok .bool)

theorem inferWithNot_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithNot fuel Γ (.ordinary term) = infer fuel Γ term := rfl

theorem inferWithNot_answers :
    ∀ fuel Γ operand,
      (check fuel Γ (notTerm operand) .bool = .ok () →
        inferWithNot fuel Γ (.negate operand) = .ok .bool) ∧
      (check fuel Γ (notTerm operand) .bool = .mismatch →
        inferWithNot fuel Γ (.negate operand) = .mismatch) ∧
      (check fuel Γ (notTerm operand) .bool = .exhausted →
        inferWithNot fuel Γ (.negate operand) = .exhausted) := by
  intro fuel Γ operand
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [inferWithNot, h] <;> rfl

theorem negateLiteral_synth :
    inferWithNot 32 [] (.negate (.lit false)) = .ok .bool := rfl

theorem negateOpen_synth :
    inferWithNot 32 [.bool] (.negate (.var 0)) = .ok .bool := rfl

theorem negateType_mismatch :
    inferWithNot 32 [] (.negate .bool) = .mismatch := rfl

theorem negateUnbound_mismatch :
    inferWithNot 32 [] (.negate (.var 0)) = .mismatch := rfl

theorem negateZero_exhausted :
    inferWithNot 0 [] (.negate (.lit true)) = .exhausted := rfl

end Dep.Check
