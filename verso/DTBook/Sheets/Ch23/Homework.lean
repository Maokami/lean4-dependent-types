import DTBook.Ch23

/-!
# Chapter 2 · Homework sheet

Extend the notation to two inputs. The extension uses the existing language
constructors. Replace each `sorry` with a definition or a proof.
-/

namespace Simple.FunctionsAndSubstitution.Sheet

/-! ## Homework 2.5 (Two inputs)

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

/-! ## Homework 2.6 (An open first input)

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
