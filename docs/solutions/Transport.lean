import Typing
namespace Workbook

abbrev RenOK (Γ Δ : Ctx) (ρ : Nat → Nat) :=
  ∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A

theorem liftRenOK (h : RenOK Γ Δ ρ) : RenOK (B :: Γ) (B :: Δ) (liftRen ρ) := by
  intro i A look
  cases i with
  | zero => exact look
  | succ i => exact h look

theorem renames (t : HasType Γ e A) (h : RenOK Γ Δ ρ) : HasType Δ (rename ρ e) A := by
  induction t generalizing Δ ρ with
  | var g => exact .var (h g)
  | lit => exact .lit
  | gate _ _ _ ic iy ineg => exact .gate (ic h) (iy h) (ineg h)
  | lam _ ih => exact .lam (ih (liftRenOK h))
  | app _ _ ih ik => exact .app (ih h) (ik h)

theorem weaken (t : HasType Γ e A) : HasType (B :: Γ) (rename Nat.succ e) A :=
  renames t (by intro i T look; exact look)

abbrev SubOK (Γ Δ : Ctx) (σ : Nat → Tm) :=
  ∀ {i A}, Γ[i]? = some A → HasType Δ (σ i) A

theorem liftSubOK (h : SubOK Γ Δ σ) : SubOK (B :: Γ) (B :: Δ) (liftSub σ) := by
  intro i A look
  cases i with
  | zero => exact .var look
  | succ i => exact weaken (h look)

theorem substitutes (t : HasType Γ e A) (h : SubOK Γ Δ σ) : HasType Δ (subst σ e) A := by
  induction t generalizing Δ σ with
  | var g => exact h g
  | lit => exact .lit
  | gate _ _ _ ic iy ineg => exact .gate (ic h) (iy h) (ineg h)
  | lam _ ih => exact .lam (ih (liftSubOK h))
  | app _ _ ih ik => exact .app (ih h) (ik h)

theorem betaType (body : HasType (A :: Γ) b B) (arg : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := by
  apply substitutes body
  intro i T look
  cases i with
  | zero => simp at look; cases look; exact arg
  | succ i => exact .var look

theorem weakenBit : HasType [.arr .bit .bit, .bit] (.var 1) .bit :=
  weaken (HasType.var (i := 0) (by rfl))

end Workbook
