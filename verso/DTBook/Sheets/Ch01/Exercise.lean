import DTBook.Ch01

/-!
# Chapter 1 · Exercise sheet

Backward proofs, hand computation and inversion for one step of a conditional. Replace each
`sorry` by a proof. The definitions `nestedIf`, `reducedIf` and `IfStep`, the theorems
`stepNested`, `stepReduced`, `IfStep.lit_no_step` and `ifStep_deterministic` of the chapter are available.
Use the explicit step rules and inversion from Sections 1.5–1.7.
-/

namespace Simple

/-! ## Exercise 1.1 (Two implications in a chain)

If `B` implies `C` and `A` implies `B`, then `A` implies `C`. The first statement below gives the
two rules `g` and `f` and the proof `a` as arguments. The second one states the same fact as a
chain of implications: why does each rule need its own parentheses there? Prove the first as a
term and the second with the tactics `intro`, `apply` and `exact`.

Then, in your term, replace `g (f a)` by `g a`. Before you run it, predict the type that Lean
expects and the type that it finds, and say which piece of evidence is missing. Undo the
change afterwards. -/

theorem composeTerm {A B C : Prop}
    (g : B → C) (f : A → B) (a : A) : C := sorry

theorem composeTactic {A B C : Prop} : (B → C) → (A → B) → A → C := sorry

/-! ## Exercise 1.2 (Three implications)

Suppose that a third rule `h : C → D` is available. Prove `D` from `a : A` by passing a proof
built with `composeTerm` to `h`. Which proposition does `h` require a proof of? -/

theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D := sorry

/-! ## Exercise 1.3 (A circuit with three steps)

Compute by hand the run of `if (if m then true else false) then false else true`. Write one
line for each step, name the rule that makes it, and draw the derivation of the first step.
Then prove the first two steps in Lean; the third is `stepReduced`. -/

def threeFold : Tm :=
  Tm.ite (Tm.ite m (Tm.lit true) (Tm.lit false)) (Tm.lit false) (Tm.lit true)

def threeFoldA : Tm :=
  Tm.ite (Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)) (Tm.lit false)
    (Tm.lit true)

theorem threeFold_first : IfStep threeFold threeFoldA := sorry

theorem threeFold_second : IfStep threeFoldA reducedIf := sorry

/-! ## Exercise 1.4 (Only one way)

Every step from `nestedIf` leads to `reducedIf`: which theorem of the chapter says so, and
which derivation do you need besides? Then show that the circuit of Exercise 1.3 reaches
neither `reducedIf` nor `false` in one step, by inversion: for each rule, say why it cannot
be the last one. -/

theorem onlyStep (h : IfStep nestedIf u) : u = reducedIf := sorry

theorem threeFold_no_skip : ¬ IfStep threeFold reducedIf := sorry

theorem threeFold_no_jump : ¬ IfStep threeFold (Tm.lit false) := sorry

/-! ## Exercise 1.5 (Swapped branches)

Swap the branches of `reducedIf`. What is the next term of `if true then true else false`, and
which rule ends the derivation? Prove that it takes a step to `true` and that it takes no step
to `false`. -/

def swapped : Tm := Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)

theorem swapped_step : IfStep swapped (Tm.lit true) := sorry

theorem swapped_not_false : ¬ IfStep swapped (Tm.lit false) := sorry

/-! ## Exercise 1.6 (Circuits without a rule)

A variable `Tm.var i` standing alone, not bound by any λ, is not a literal and no rule of this
chapter mentions it. Prove that it takes no step, and that a conditional whose condition is
such a variable takes no step either. Which rule would have to end each derivation, and why can it not? -/

theorem var_no_step : ¬ IfStep (Tm.var i) u := sorry

theorem var_cond_no_step : ¬ IfStep (Tm.ite (Tm.var i) t e) u := sorry

end Simple
