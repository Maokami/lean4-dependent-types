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

/-! ## 과제 8.4

모드 검사에서 얻는 전제는 판독기의 Π-Elim과 쌍의 첫째 성분에 함께 쓴다.
판독기가 합성한 인스턴스는 Σ-Intro가 둘째 성분에 요구하는 타입과 일치한다. -/

inductive SendSyntax where
  | ordinary (t : E)
  | send (mode : E)

def sendSheetReader : E := sheetReader

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E :=
  match t with
  | .ordinary t => infer fuel Γ t
  | .send mode =>
      (check fuel Γ
        (.pair mode (.app (.ann sendSheetReader readerSignature) mode))
        Packet).bind (fun () => .ok Packet)

theorem sendLiteral_synth : inferWithSend 32 [] (.send (.lit false)) = .ok Packet :=
  rfl

theorem sendOpen_synth : inferWithSend 32 [.bool] (.send (.var 0)) = .ok Packet :=
  rfl

theorem sendFunction_mismatch : inferWithSend 32 [] (.send flipBit) = .mismatch :=
  rfl

theorem sendZero_exhausted : inferWithSend 0 [] (.send (.lit true)) = .exhausted :=
  rfl

end Dep.Check
