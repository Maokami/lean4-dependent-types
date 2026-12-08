import DTBook.Ch25

/-!
# Chapter 4 · Solutions

Every declaration of the exercise sheet and the homework sheet, with the same header, proved.
-/

namespace Dep

/-! ## Exercise 4.1 -/

def unlessTy (b A B : E) : E := E.ite b B A

-- `unless b then A else B` is the conditional with its branches swapped, so formation is the
-- If rule at the universe `U_i` with the premises in the other order.
theorem unlessTy_typed (hb : Has Γ b E.bool) (hA : Has Γ A (E.univ i))
    (hB : Has Γ B (E.univ i)) : Has Γ (unlessTy b A B) (E.univ i) :=
  Has.ite hb hB hA

-- For the literal `true` the conditional selects its then branch, which is `B`: If-True.
theorem unlessTy_true : Conv (unlessTy (E.lit true) A B) B := Conv.iteTrue

-- For `false` it selects its else branch, `A`: If-False.
theorem unlessTy_false : Conv (unlessTy (E.lit false) A B) A := Conv.iteFalse

-- `unless false then Bool else (Bool → Bool)` computes to `Bool`. Conv needs the equation
-- from `Bool` to the type, so the computation is read backwards.
theorem true_unless :
    Has [] (E.lit true) (unlessTy (E.lit false) E.bool (arr E.bool E.bool)) :=
  Has.conv Has.lit (Conv.symm unlessTy_false)
    (unlessTy_typed Has.lit Has.bool (Has.pi Has.bool Has.bool))

/-! ## Exercise 4.2 -/

-- T(flip false) ≡ T(if false then false else true)   β, in the condition
--               ≡ T(true)                            If-False, in the condition
--               ≡ Bool                               If-True, at the root
-- The first two equations sit in the condition position of `T`, so they are wrapped in one
-- congruence `Conv.ite _ Conv.refl Conv.refl`.
theorem T_flip_false : Conv (T (E.app flipBit (E.lit false))) E.bool :=
  Conv.trans (Conv.ite (Conv.trans Conv.beta Conv.iteFalse) Conv.refl Conv.refl)
    Conv.iteTrue

-- Premise (3) is `T(flip false) : U₀`, which needs `flip false : Bool`. Part 1 derives it, and
-- Theorem 4.4 carries the derivation over; `show` states its conclusion literally.
theorem true_at_flip_false :
    Has [] (E.lit true) (T (E.app flipBit (E.lit false))) := by
  apply Has.conv Has.lit (Conv.symm T_flip_false)
  apply T_typed
  show Has (embedCtx [])
    (embed (Simple.Tm.app Simple.flipBit (Simple.Tm.lit false))) (embedTy Simple.Ty.bool)
  exact embed_typed (Simple.HasType.app Simple.flipBit_typed Simple.HasType.lit)

/-! ## Exercise 4.3 -/

-- The condition is the first argument of the conditional `T b`; the branches stay.
theorem T_cond_congr (h : Conv b c) : Conv (T b) (T c) :=
  Conv.ite h Conv.refl Conv.refl

-- The hypothesis goes from `c` to `b`, so it is turned around before the congruence.
theorem T_cond_congr_symm (h : Conv c b) : Conv (T b) (T c) :=
  T_cond_congr (Conv.symm h)

-- Inner congruence for the condition of the flipped conditional, then (a) for `T`.
theorem T_flipCond_congr (h : Conv b c) :
    Conv (T (E.ite b (E.lit false) (E.lit true)))
      (T (E.ite c (E.lit false) (E.lit true))) :=
  T_cond_congr (Conv.ite h Conv.refl Conv.refl)

-- None of these lemmas turns `T(#0)` into `Bool`. Each keeps the outer conditional `T` and asks
-- for a conversion of the condition as a hypothesis; to reach `T(true)` from `T(#0)` that would be
-- `#0 ≡ true`, and the lemmas do not produce it. (That `#0 ≡ true` is not derivable at all is the
-- kind of negative statement that needs confluence, left out of scope in Section 4.9.)

/-! ## Exercise 4.4 -/

-- Univ at level 2; `2 + 1` computes to `3`.
theorem univ_two : Has [] (E.univ 2) (E.univ 3) := Has.univ

-- The domain `Bool` has level 0 and the codomain `U₀` level 1, so the product has level
-- `max 0 1 = 1`, a closed equation that `decide` evaluates.
theorem familyType_level : Has [] (E.pi E.bool (E.univ 0)) (E.univ 1) :=
  Has.piAtLevel Has.bool Has.univ (by decide)

-- `max i j = max j i` has variables, so `decide` cannot evaluate it; `omega` proves it.
theorem pi_level_swap (hA : Has Γ A (E.univ i)) (hB : Has (A :: Γ) B (E.univ j)) :
    Has Γ (E.pi A B) (E.univ (max j i)) :=
  Has.piAtLevel hA hB (by omega)

/-! ## Homework 4.5 -/

def revFamily (b : E) : E := E.ite b (arr E.bool E.bool) E.bool

theorem revFamily_true : Conv (revFamily (E.lit true)) (arr E.bool E.bool) := Conv.iteTrue

theorem revFamily_false : Conv (revFamily (E.lit false)) E.bool := Conv.iteFalse

theorem revFamily_typed (h : Has Γ b E.bool) : Has Γ (revFamily b) (E.univ 0) :=
  Has.ite h (Has.pi Has.bool Has.bool) Has.bool

-- `arr Bool (R false)` is `Π(Bool). ↑R(false)`, and `↑R(false)` computes to `R(false)`.
-- Cong-Π keeps the domain (`Conv.refl`) and computes in the codomain (`revFamily_false`).
theorem arr_revFamily_false : Conv (arr E.bool (revFamily (E.lit false))) (arr E.bool E.bool) :=
  Conv.pi Conv.refl revFamily_false

-- As in Example 4.1: If-False inside the condition, then If-True at the root.
theorem revFamily_m : Conv (revFamily m) (arr E.bool E.bool) :=
  Conv.trans (Conv.ite Conv.iteFalse Conv.refl Conv.refl) revFamily_true

/-! ## Homework 4.6 -/

def letExample : Simple.Tm :=
  Simple.Tm.app (Simple.Tm.lam (Simple.Tm.app Simple.flipBit (Simple.Tm.var 0))) Simple.m

-- (a) The body `flip s` is typed in the context `s : Bool`, then λ and application.
theorem letExample_simple : Simple.HasType [] letExample Simple.Ty.bool :=
  Simple.HasType.app
    (Simple.HasType.lam (Simple.HasType.app Simple.flipBit_typed
      (Simple.HasType.var Simple.Lookup.here)))
    Simple.m_typed

-- (b) The translation keeps the shape and the index.
theorem letExample_embed :
    embed letExample = E.app (E.lam (E.app flipBit (E.var 0))) m := rfl

-- (c) The λ rule needs the formation of `Bool → Bool` and the body in `s : Bool`; the
-- application rule gives the codomain `↑Bool` instantiated at `m`, which computes to `Bool`.
-- `embed_typed letExample_simple` gives the same judgment, with the formation premise taken
-- from `embedTy_typed` instead of written out.
theorem letExample_dep :
    Has [] (E.app (E.lam (E.app flipBit (E.var 0))) m) E.bool :=
  Has.app
    (Has.lam (Has.pi Has.bool Has.bool)
      (Has.app flipBit_typed (Has.var Lookup.here)))
    m_typed

-- (d) App-Arg runs `m` first, because the λ is already a value; then β substitutes `true`
-- for `s` (the closed `flip` is unchanged), and Chapter 2's two steps of `flip true` follow.
theorem letExample_runs :
    Steps (E.app (E.lam (E.app flipBit (E.var 0))) m) (E.lit false) :=
  Steps.head (Step.appArg Value.lam Step.iteFalse)
    (Steps.head (Step.beta Value.lit)
      (Steps.head (Step.beta Value.lit)
        (Steps.head Step.iteTrue Steps.refl)))

/-! ## Homework 4.7 -/

-- No constructor of `Step` has a universe on its left.
theorem univStep_none : ¬ Step (E.univ i) e := by
  intro h
  cases h

-- An execution is empty or starts with a step, and (a) excludes the step.
theorem univSteps_eq (h : Steps (E.univ i) e) : e = E.univ i := by
  cases h with
  | refl => rfl
  | head s _ => cases s

-- Both executions end at `U_i` and at `U_j` by (b), so `U_i = U_j`, and `cases` on that
-- equation of trees identifies the levels.
theorem univSteps_apart (h₁ : Steps (E.univ i) e) (h₂ : Steps (E.univ j) e) : i = j := by
  cases univSteps_eq h₁
  cases univSteps_eq h₂
  rfl

theorem univ_one_two_apart : ¬ ∃ e, Steps (E.univ 1) e ∧ Steps (E.univ 2) e := by
  intro h
  obtain ⟨e, h₁, h₂⟩ := h
  exact absurd (univSteps_apart h₁ h₂) (by decide)

-- If-True read backwards makes a universe convertible to a conditional.
theorem univ_conv_moves : ∃ e, Conv (E.univ 1) e ∧ e ≠ E.univ 1 :=
  ⟨E.ite (E.lit true) (E.univ 1) E.bool, Conv.symm Conv.iteTrue, by decide⟩

-- Why (b) fails for conversion: conversion is symmetric and is a congruence, so from a
-- universe it reaches expressions that compute back to it, such as the one above. What would
-- separate `U₁` and `U₂` is confluence: if `a ≡ b` then `a` and `b` reduce to a common
-- expression under a reduction that may compute at every position. With it, `U₁ ≡ U₂` gives a
-- common reduct of two universes, and since a universe reduces only to itself, `U₁ = U₂`,
-- which `cases` refutes. Proving confluence is the part that is beyond this book (Section 4.9).

end Dep
