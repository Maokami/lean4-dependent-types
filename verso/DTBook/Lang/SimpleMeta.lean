/-
Metatheory of the Part 1 running language (new edition). Owned by the lead author.

Renaming (weakening) and Theorem 2.3, the simultaneous substitution that preserves types.
Chapter 2 states the theorem and proves it by cases in prose; this file is the companion
proof. Chapter 3 uses `HasType.inst` in the β case of preservation. Simple types contain no
variables, so, unlike `DepMeta`, no law about types under renaming is needed.
-/
import DTBook.Lang.Simple

namespace Simple

/-! ## Renaming and weakening -/

/-- A renaming that sends every assumption of `Γ` to an assumption of `Δ` with the same type. -/
def RenOK (Δ : List Ty) (ρ : Nat → Nat) (Γ : List Ty) : Prop :=
  ∀ {i A}, Lookup Γ i A → Lookup Δ (ρ i) A

theorem RenOK.up (h : RenOK Δ ρ Γ) : RenOK (A :: Δ) (Simple.up ρ) (A :: Γ) := by
  intro i B hl
  cases hl with
  | here => exact .here
  | there hl => exact .there (h hl)

theorem HasType.rename (h : HasType Γ t A) (hρ : RenOK Δ ρ Γ) : HasType Δ (ren ρ t) A := by
  induction h generalizing Δ ρ with
  | lit => exact .lit
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hρ) (iht hρ) (ihe hρ)
  | var hl => exact .var (hρ hl)
  | lam _ ih => exact .lam (ih hρ.up)
  | app _ _ ihf iha => exact .app (ihf hρ) (iha hρ)

/-- Weakening: a judgment stays valid under one more assumption, with its free indices shifted. -/
theorem HasType.weaken (h : HasType Γ t A) : HasType (B :: Γ) (ren Nat.succ t) A :=
  h.rename fun hl => .there hl

/-! ## Substitution -/

/-- A substitution that sends every assumption `#i : A` of `Γ` to a term of type `A` in `Δ`. -/
def SubOK (Δ : List Ty) (σ : Nat → Tm) (Γ : List Ty) : Prop :=
  ∀ {i A}, Lookup Γ i A → HasType Δ (σ i) A

theorem SubOK.lift (h : SubOK Δ σ Γ) : SubOK (A :: Δ) (Simple.lift σ) (A :: Γ) := by
  intro i B hl
  cases hl with
  | here => exact .var .here
  | there hl => exact (h hl).weaken

/-- Theorem 2.3 (substitution preserves types): if `Γ ⊢ t : A` and every assumption `x : S` of
`Γ` is sent to a term of type `S` in `Δ`, then `Δ ⊢ t[σ] : A`. -/
theorem HasType.subst (h : HasType Γ t A) (hσ : SubOK Δ σ Γ) : HasType Δ (sub σ t) A := by
  induction h generalizing Δ σ with
  | lit => exact .lit
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hσ) (iht hσ) (ihe hσ)
  | var hl => exact hσ hl
  | lam _ ih => exact .lam (ih hσ.lift)
  | app _ _ ihf iha => exact .app (ihf hσ) (iha hσ)

/-- The single substitution of β: if `x : A ⊢ b : B` and `a : A`, then `b[a/x] : B`. -/
theorem HasType.inst (ha : HasType Γ a A) (h : HasType (A :: Γ) b B) :
    HasType Γ (Simple.inst b a) B := by
  apply h.subst
  intro i C hl
  cases hl with
  | here => exact ha
  | there hl => exact .var hl

end Simple
