import Checker
namespace Core

theorem inferSound (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := by
  cases hw : context d k Γ with
  | error e => simp [inferCore, hw, Bind.bind, Except.bind] at h
  | ok wf =>
    cases ht : synth d k Γ t with
    | error e => simp [inferCore, hw, ht, Bind.bind, Except.bind] at h
    | ok typed =>
      change (do let _ ← context d k Γ; let a ← synth d k Γ t; pure a.val) = _ at h
      rw [hw] at h
      change (do let a ← synth d k Γ t; pure a.val) = _ at h
      rw [ht] at h
      cases h
      exact ⟨wf.down, typed.property⟩

theorem checkSound (h : checkCore d k Γ t A = .ok ()) :
    WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := by
  cases hw : context d k Γ with
  | error e => simp [checkCore, hw, Bind.bind, Except.bind] at h
  | ok wf =>
    cases hc : classify d k Γ A with
    | error e => simp [checkCore, hw, hc, Bind.bind, Except.bind] at h
    | ok sort =>
      cases ht : checks d k Γ t A with
      | error e => simp [checkCore, hw, hc, ht, Bind.bind, Except.bind] at h
      | ok typed => exact ⟨wf.down, ⟨_,sort.property⟩, typed.down⟩

private theorem missing (h : Has Path Γ t A) (empty : Γ = []) (eq : t = .var 0) : False := by
  induction h with
  | var look => cases eq; cases empty; cases look
  | conv _ _ ih => exact ih empty eq
  | _ => cases eq

theorem badContext : ¬ WF Path [.var 0] := by
  intro h
  cases h with
  | cons _ ht => exact missing ht rfl rfl

theorem rejectContext : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rfl

theorem wrongSubstitution : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠
    .pi (.univ 0) (.var 2) := by decide

def familyCtx : List E := [.univ 0, .pi (.univ 0) (.pi (.univ 0) (.var 1))]
def familyUse := E.app (.var 1) (.var 0)

theorem freeResult : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := rfl

theorem rejectCapture : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) =
    .error .mismatch := rfl

theorem rejectUniverse : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := rfl

theorem badConversion : ¬ Join Path (.name 0) (.univ 1) := by
  rintro ⟨w,l,r⟩
  cases univNormal r
  cases l with
  | cons s rest =>
    cases s
    have impossible := univNormal rest
    cases impossible

theorem rejectConversion : checkCore 16 2 [.name 0] (.var 0) (.univ 1) =
    .error .mismatch := rfl

theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A :=
  (checkSound h).2.2

end Core
