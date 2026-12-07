/-
Companion to Chapter 4 (tooling slot 25), Section 4.7. Owned by the chapter.

Theorem 4.4 (embedding): the translation `⌜·⌝` sends every derivation of Part 1's simple typing
judgment to a derivation of the Part 2 judgment. The chapter states the theorem and proves it by
cases in prose; this file is the Lean proof. It is the one place that imports both running
languages, `Simple` (Part 1) and `Dep` (Parts 2–3), which do not import each other.
-/
import DTBook.Lang.SimpleMeta
import DTBook.Lang.DepMeta

namespace Dep

/-- `⌜A⌝`: a simple type as an expression. The arrow is the non-dependent product `arr`. -/
def embedTy : Simple.Ty → E
  | Simple.Ty.bool => E.bool
  | Simple.Ty.arr A B => arr (embedTy A) (embedTy B)

/-- `⌜t⌝`: a Part 1 term as an expression. The indices are kept as they are. -/
def embed : Simple.Tm → E
  | Simple.Tm.lit b => E.lit b
  | Simple.Tm.ite c t e => E.ite (embed c) (embed t) (embed e)
  | Simple.Tm.var i => E.var i
  | Simple.Tm.lam b => E.lam (embed b)
  | Simple.Tm.app f a => E.app (embed f) (embed a)

/-- `⌜Γ⌝`: every assumption translated, newest first as before. -/
def embedCtx (Γ : List Simple.Ty) : List E := Γ.map embedTy

/-- A translated type has no free index, so no renaming changes it. -/
theorem embedTy_ren (ρ : Nat → Nat) (A : Simple.Ty) : ren ρ (embedTy A) = embedTy A := by
  induction A generalizing ρ with
  | bool => rfl
  | arr A B ihA ihB => simp [embedTy, arr, ren, ihA, ihB]

/-- So the translated arrow is a product whose codomain needs no shift. -/
theorem embedTy_arr (A B : Simple.Ty) :
    embedTy (Simple.Ty.arr A B) = E.pi (embedTy A) (embedTy B) := by
  simp [embedTy, arr, embedTy_ren]

/-- A translated type is a type of the lowest universe, in every context. -/
theorem embedTy_typed (A : Simple.Ty) : Has Δ (embedTy A) (E.univ 0) := by
  induction A generalizing Δ with
  | bool => exact Has.bool
  | arr A B ihA ihB =>
    rw [embedTy_arr]
    exact Has.pi ihA ihB

/-- Every translated context is well formed. -/
theorem embedCtx_wf (Γ : List Simple.Ty) : WF (embedCtx Γ) := by
  induction Γ with
  | nil => exact WF.nil
  | cons A Γ ih => exact WF.cons ih (embedTy_typed A)

/-- CASE VAR: a lookup in `Γ` is a lookup at the same position in `⌜Γ⌝`. The variable rule of
Part 2 raises the stored type by one per binder it passes, which leaves a closed type alone, so
the goal is first restated with the raised type that `Lookup.here` and `Lookup.there` produce. -/
theorem embed_lookup (h : Simple.Lookup Γ i A) : Lookup (embedCtx Γ) i (embedTy A) := by
  induction h with
  | @here A Γ =>
    rw [← embedTy_ren Nat.succ A]
    exact Lookup.here
  | @there Γ i A B _ ih =>
    rw [← embedTy_ren Nat.succ A]
    exact Lookup.there ih

/-- Theorem 4.4 (embedding): if `Γ ⊢ t : A` in Part 1, then `⌜Γ⌝ ⊢ ⌜t⌝ : ⌜A⌝` in Part 2. -/
theorem embed_typed (h : Simple.HasType Γ t A) :
    Has (embedCtx Γ) (embed t) (embedTy A) := by
  induction h with
  | lit => exact Has.lit
  | ite _ _ _ ihc iht ihe => exact Has.ite ihc iht ihe
  | var hl => exact Has.var (embed_lookup hl)
  | lam _ ih =>
    -- CASE LAM: the formation premise of the product comes from the closed type itself.
    rw [embedTy_arr]
    exact Has.lam (Has.pi (embedTy_typed _) (embedTy_typed _)) ih
  | app _ _ ihf iha =>
    -- CASE APP: the codomain is closed, so instantiating it with the argument changes nothing.
    rw [← inst_ren_succ (embedTy _) (embed _)]
    exact Has.app ihf iha

end Dep
