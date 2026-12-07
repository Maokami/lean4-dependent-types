import DTBook.Ch25

/-!
# Chapter 4 · Homework sheet

Problems that extend the examples of Chapter 4. Replace each `sorry` by a definition or a
proof.
-/

namespace Dep

/-! ## Homework 4.5 (The family with the modes reversed)

A second device uses the opposite convention. Its family is
`R(b) = unless b then Bool else (Bool → Bool)`, that is, `if b then (Bool → Bool) else Bool`
(Exercise 4.1); in Lean it is `revFamily`. Prove the two literal computations and the formation
rule of `R`. Then derive
`Bool → R(false) ≡ Bool → Bool`. Mark the position of the computation: `arr` puts `R(false)`
in the codomain of a product, raised by one index, so the derivation is Cong-Π: its first premise
is reflexivity of the domain, and its second computes `R(false)` to `Bool` in the codomain.
(Raising changes nothing here, because `R(false)` has no free index.) Finally compute `R(m)`
in two steps, as `T(m)` was computed in Example 4.1. -/

def revFamily (b : E) : E := E.ite b (arr E.bool E.bool) E.bool

theorem revFamily_true : Conv (revFamily (E.lit true)) (arr E.bool E.bool) := sorry

theorem revFamily_false : Conv (revFamily (E.lit false)) E.bool := sorry

theorem revFamily_typed (h : Has Γ b E.bool) : Has Γ (revFamily b) (E.univ 0) := sorry

theorem arr_revFamily_false : Conv (arr E.bool (revFamily (E.lit false))) (arr E.bool E.bool) := sorry

theorem revFamily_m : Conv (revFamily m) (arr E.bool E.bool) := sorry

/-! ## Homework 4.6 (The local name of Chapter 3, in the new language)

`let s = m in flip s` abbreviates `(λs. flip s) m`. (a) Write it as a Part 1 term and give
its Part 1 derivation of type `Bool` (Definition 2.2). (b) Compute its translation.
(c) Derive the translated judgment directly with the Part 2 rules used in the proof of
Theorem 4.4: the λ rule `Has.lam`, whose first premise is the formation of the product
`Bool → Bool`, and the application rule `Has.app`, whose conclusion instantiates the
codomain. Compare with `embed_typed` applied to (a). (d) Execute the term: four steps, the
first inside the argument `m`. -/

def letExample : Simple.Tm :=
  Simple.Tm.app (Simple.Tm.lam (Simple.Tm.app Simple.flipBit (Simple.Tm.var 0))) Simple.m

theorem letExample_simple : Simple.HasType [] letExample Simple.Ty.bool := sorry

theorem letExample_embed :
    embed letExample = E.app (E.lam (E.app flipBit (E.var 0))) m := sorry

theorem letExample_dep :
    Has [] (E.app (E.lam (E.app flipBit (E.var 0))) m) E.bool := sorry

theorem letExample_runs :
    Steps (E.app (E.lam (E.app flipBit (E.var 0))) m) (E.lit false) := sorry

/-! ## Homework 4.7 (Separating universes in a narrow relation)

Section 4.9 leaves the separation of universes under conversion out of scope. For execution,
a much narrower relation, it is short. (a) No step leaves a universe. (b) Every finite
execution from a universe is empty. (c) If executions from `U_i` and from `U_j` reach the same
expression, then `i = j`. (d) Hence `U₁` and `U₂` have no common result. (e) Conversion is
different: find an expression convertible to `U₁` that is not the tree `U₁`. Then explain in
a comment why (b) fails for conversion and which property of conversion would let you prove
`¬ Conv (E.univ 1) (E.univ 2)`. -/

theorem univStep_none : ¬ Step (E.univ i) e := sorry

theorem univSteps_eq (h : Steps (E.univ i) e) : e = E.univ i := sorry

theorem univSteps_apart (h₁ : Steps (E.univ i) e) (h₂ : Steps (E.univ j) e) : i = j := sorry

theorem univ_one_two_apart : ¬ ∃ e, Steps (E.univ 1) e ∧ Steps (E.univ 2) e := sorry

theorem univ_conv_moves : ∃ e, Conv (E.univ 1) e ∧ e ≠ E.univ 1 := sorry

end Dep
