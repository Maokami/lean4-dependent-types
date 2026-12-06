import Checker
namespace Core

theorem inferSound (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := by
  skip

theorem checkSound (h : checkCore d k Γ t A = .ok ()) :
    WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := by
  skip

private theorem missing (h : Has Path Γ t A) (empty : Γ = []) (eq : t = .var 0) : False := by
  induction h with
  | var look => cases eq; cases empty; cases look
  | conv _ _ ih => exact ih empty eq
  | _ => cases eq

theorem badContext : ¬ WF Path [.var 0] := by
  skip

theorem rejectContext : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := by
  skip

theorem wrongSubstitution : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠
    .pi (.univ 0) (.var 2) := by
  skip

def familyCtx : List E := [.univ 0, .pi (.univ 0) (.pi (.univ 0) (.var 1))]
def familyUse := E.app (.var 1) (.var 0)

theorem freeResult : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := by
  skip

theorem rejectCapture : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) =
    .error .mismatch := by
  skip

theorem rejectUniverse : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := by
  skip

theorem badConversion : ¬ Join Path (.name 0) (.univ 1) := by
  skip

theorem rejectConversion : checkCore 16 2 [.name 0] (.var 0) (.univ 1) =
    .error .mismatch := by
  skip

-- 확인 문제 · checkSound의 결론에서 문맥의 적합성과 기대 타입의 분류 증거를 지나면 무엇이 남는가?
theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A := by
  skip

end Core
