import Typing
namespace Workbook

def infer (Γ : Ctx) : Tm → Option Ty
  | .var i => Γ[i]?
  | .lit _ => some .bit
  | .lam A b => (infer (A :: Γ) b).map (.arr A)
  | .app f a => do
    let .arr A B ← infer Γ f | none
    if (← infer Γ a) = A then some B else none
  | .gate c y n => do
    let .bit ← infer Γ c | none
    let A ← infer Γ y
    if (← infer Γ n) = A then some A else none

theorem infer_complete (h : HasType Γ e A) : infer Γ e = some A := by
  induction h <;> simp_all [infer]

theorem infer_sound (e : Tm) {Γ A} (h : infer Γ e = some A) : HasType Γ e A := by
  induction e generalizing Γ A with
  | var => exact .var h
  | lit => simp [infer] at h; subst_vars; exact .lit
  | lam T b ih =>
    cases hb : infer (T :: Γ) b <;> simp [infer, hb] at h
    subst_vars; exact .lam (ih hb)
  | app f a ic ia =>
    cases hf : infer Γ f with
    | none => simp [infer, hf] at h
    | some F =>
      cases F with
      | bit => simp [infer, hf] at h
      | arr D C =>
        cases ha : infer Γ a <;> simp [infer, hf, ha] at h
        rcases h with ⟨rfl, rfl⟩
        exact .app (ic hf) (ia ha)
  | gate c y n ic iy ine =>
    cases hc : infer Γ c with
    | none => simp [infer, hc] at h
    | some C =>
      cases C with
      | arr => simp [infer, hc] at h
      | bit =>
        cases hy : infer Γ y <;> simp [infer, hc, hy] at h
        cases hn : infer Γ n <;> simp [hn] at h
        rcases h with ⟨rfl, rfl⟩
        exact .gate (ic hc) (iy hy) (ine hn)

theorem infer_iff : infer Γ e = some A ↔ HasType Γ e A :=
  ⟨infer_sound e, infer_complete⟩

theorem mixedBranches : infer [] (.gate (.lit false) (.lam .bit (.var 0)) (.lit true)) = none :=
  rfl

end Workbook
