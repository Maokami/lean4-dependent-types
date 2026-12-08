import DTBook.Ch02

/-!
# Chapter 2 · Homework sheet

Extend the notation to two inputs. The extension uses the existing language
constructors. Replace each `sorry` with a definition or a proof.
-/

namespace Simple.FunctionsAndSubstitution.Sheet

/-! ## Homework 2.6 (Two inputs)

Use `λx y. b` for `λx. λy. b`, with `y` the nearest binder in `b`.
Define the abbreviation on a body already written using indices.
Derive the rule that concludes `A → B → C` from a body at type `C` in
`B :: A :: Γ`. Derive the rule for the left-associated call `f a b`.
Both rules should be built directly from the original constructors. -/

def lamTwo (b : Tm) : Tm := sorry

theorem lamTwo_typed (hb : HasType (B :: A :: Γ) b C) :
    HasType Γ (lamTwo b) (Ty.arr A (Ty.arr B C)) := sorry

theorem twoCalls_typed (hf : HasType Γ f (Ty.arr A (Ty.arr B C)))
    (ha : HasType Γ a A) (hb : HasType Γ b B) :
    HasType Γ (Tm.app (Tm.app f a) b) C := sorry

/-!
Keep `z` free in the surrounding context. In `λx y. λw. if y then x else z`,
first supply `true` for `x` and then the free `z` for `y`. Define
`replaceTwo a b` so it sends index zero to `b`, index one to `a`, and
index `i+2` to `#i`. Use it underneath the remaining binder `w`. Check
the result tree by comparing it with the two successive single substitutions.
The inserted `z` and the original `z` must point to the same surrounding slot.
-/

def replaceTwo (a b : Tm) : Nat → Tm := sorry

theorem replaceTwo_scope :
    sub (replaceTwo (Tm.lit true) (Tm.var 0))
      (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))) =
      Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 1)) := sorry

theorem replaceTwo_agrees :
    sub (replaceTwo (Tm.lit true) (Tm.var 0))
      (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))) =
      inst (Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 2)))
        (Tm.var 0) ∧
      inst (Tm.lam (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))))
        (Tm.lit true) =
        Tm.lam (Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 2))) :=
  sorry

/-! ## Homework 2.7 (An open first input)

In the surrounding context `z : Bool`, set `a = flip z`. Substitute `a` for
`x` in the body of `λx y. flip x`. The body still binds `y`, so the free
reference to `z` inside the inserted argument has to move. Compute the exact
tree and type it as `Bool → Bool`, using the typing specialization of
Theorem 2.3. Then substitute `false` for `y` and compute the remaining index of
`z`. These equations are substitutions on raw terms, without a value premise. -/

theorem twoInputs_open :
    inst (Tm.lam (Tm.app flipBit (Tm.var 1))) (Tm.app flipBit (Tm.var 0)) =
      Tm.lam (Tm.app flipBit (Tm.app flipBit (Tm.var 1))) := sorry

theorem twoInputs_openTyped :
    HasType [Ty.bool]
      (inst (Tm.lam (Tm.app flipBit (Tm.var 1))) (Tm.app flipBit (Tm.var 0)))
      (Ty.arr Ty.bool Ty.bool) := sorry

theorem twoInputs_openSecond :
    inst (Tm.app flipBit (Tm.app flipBit (Tm.var 1))) (Tm.lit false) =
      Tm.app flipBit (Tm.app flipBit (Tm.var 0)) := sorry

end Simple.FunctionsAndSubstitution.Sheet
