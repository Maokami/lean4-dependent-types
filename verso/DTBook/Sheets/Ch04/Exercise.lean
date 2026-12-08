import DTBook.Ch04

/-!
# Chapter 4 · Exercise sheet

Computation, derivation and level problems on the language of Chapter 4. Replace each `sorry`
by a proof. The shared language (`E`, `Has`, `WF`, `Conv`, `T`, `m`, `flipBit`, `T_typed`,
`T_true`, `T_false`), the companion file (`embed`, `embed_typed`) and the chapter's
`Has.piAtLevel` are available.
-/

namespace Dep

/-! ## Exercise 4.1 (A reversed conditional for types)

The type notation `unless b then A else B` means `if b then B else A`. Define it as an
abbreviation, like `T` in Section 4.2, and derive its rules: (a) formation, for two types of
the same level and a Boolean condition; (b) the two computation rules; (c) as a use, give
`true` the type `unless false then Bool else (Bool → Bool)`. Which computation rule of the
conditional does (b) use for the literal `true`, and why the other one for `false`? -/

def unlessTy (b A B : E) : E := E.ite b B A

theorem unlessTy_typed (hb : Has Γ b E.bool) (hA : Has Γ A (E.univ i))
    (hB : Has Γ B (E.univ i)) : Has Γ (unlessTy b A B) (E.univ i) := sorry

theorem unlessTy_true : Conv (unlessTy (E.lit true) A B) B := sorry

theorem unlessTy_false : Conv (unlessTy (E.lit false) A B) A := sorry

theorem true_unless :
    Has [] (E.lit true) (unlessTy (E.lit false) E.bool (arr E.bool E.bool)) := sorry

/-! ## Exercise 4.2 (A computation through β inside a type)

Compute `T(flip false)` by hand. The condition is an application, so the first conversion
uses β inside the condition position, then the conditional of `flip`'s body, and only then
the conditional of `T` at the root. Write the chain of three equations with the position of
each, then prove it. Next give `true` the type `T(flip false)`. Premise (3) of Conv needs
`flip false : Bool`; this chapter has no rule of its own for applications, but Theorem 4.4
translates Part 1's derivation of `flip false : Bool` (`Simple.HasType.app`). Restate the
goal with `show` so that `embed_typed` applies. -/

theorem T_flip_false : Conv (T (E.app flipBit (E.lit false))) E.bool := sorry

theorem true_at_flip_false :
    Has [] (E.lit true) (T (E.app flipBit (E.lit false))) := sorry

/-! ## Exercise 4.3 (Three uses of congruence)

Conversion is a congruence: equal conditions give equal types. (a) Prove `T_cond_congr` with one
congruence rule. (b) The hypothesis now points the other way; before writing the proof, say
where `Conv.symm` goes. (c) The condition is itself a conditional on `b`, as in the body of
`flip`; prove the statement from the inner congruence and then the outer one, using (a).
Finally, explain in a comment why none of these lemmas turns `T(#0)` into `Bool` in the
context `b : Bool`. -/

theorem T_cond_congr (h : Conv b c) : Conv (T b) (T c) := sorry

theorem T_cond_congr_symm (h : Conv c b) : Conv (T b) (T c) := sorry

theorem T_flipCond_congr (h : Conv b c) :
    Conv (T (E.ite b (E.lit false) (E.lit true)))
      (T (E.ite c (E.lit false) (E.lit true))) := sorry

/-! ## Exercise 4.4 (Levels)

Compute each level before you prove it. (a) The universe `U₂`. (b) The type `Πb:Bool. U₀` of
families of types over `Bool`, such as `z ↦ T(z)`. (c) A product whose domain has level `i`
and whose codomain has level `j`, stated at level `max j i`: which tactic proves the level
equation, `decide` or `omega`, and why? -/

theorem univ_two : Has [] (E.univ 2) (E.univ 3) := sorry

theorem familyType_level : Has [] (E.pi E.bool (E.univ 0)) (E.univ 1) := sorry

theorem pi_level_swap (hA : Has Γ A (E.univ i)) (hB : Has (A :: Γ) B (E.univ j)) :
    Has Γ (E.pi A B) (E.univ (max j i)) := sorry

end Dep
