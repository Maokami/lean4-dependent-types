import DTBook.Ch22

/-!
# Chapter 5 · Homework sheet

Problems that extend the reader. Replace each `sorry` by a definition or a proof.
-/

namespace Dep

/-! ## Homework 5.4 (A reader with the modes reversed)

A second device uses the opposite convention: `true` asks for a function and `false` for an
immediate answer. Its family is `R(b) = if b then (Bool → Bool) else Bool`, that is,
`unless b then Bool else (Bool → Bool)`.

Prove the two computation rules and the formation rule of `R`. Then define the
reversed-mode reader `readRev = λb. case b return z.R(z) of true ⇒ flip | false ⇒ true`,
derive its type `Πb:Bool. R(b)` with a `have` chain as in Section 5.6, type the call
`readRev true false` as a Boolean, and execute it. -/

def R (b : E) : E := .ite b (arr .bool .bool) .bool

theorem R_true : Conv (R (.lit true)) (arr .bool .bool) := sorry

theorem R_false : Conv (R (.lit false)) .bool := sorry

theorem R_typed (h : Has Γ b .bool) : Has Γ (R b) (.univ 0) := sorry

def readRev : E := sorry

theorem readRev_typed : Has Γ readRev (.pi .bool (R (.var 0))) := sorry

theorem readRev_call : Has [] (.app (.app readRev (.lit true)) (.lit false)) .bool := sorry

theorem readRev_runs : Steps (.app (.app readRev (.lit true)) (.lit false)) (.lit true) :=
  sorry

/-! ## Homework 5.5 (The family of a post-processor)

A post-processor takes a mode `b` and returns a function from answers of mode `b` to answers
of the same mode. Its family is `z ↦ T(z) → T(z)`. Write this family as an expression
`postFamily` of the language, using `arr`.

Be careful with the index shift of Chapter 4. The codomain of the arrow lies under the
arrow's own binder (the answer), so inside it the mode `z` is `#1`, not `#0`. `arr` performs
this shift for you. Prove that the family instantiates correctly at `true` and at an
arbitrary term `q`, and that it is a type in the context `.bool :: Γ`, whose newest assumption is the mode. Then show
what goes wrong with the naive tree `.pi (T (.var 0)) (T (.var 0))`: instantiated at `true`,
its codomain still mentions `#0`, which now means the answer, not the mode. -/

def postFamily : E := sorry

theorem postFamily_true :
    inst postFamily (.lit true) = arr (T (.lit true)) (T (.lit true)) := sorry

theorem postFamily_at (q : E) : inst postFamily q = arr (T q) (T q) := sorry

theorem postFamily_typed : Has (.bool :: Γ) postFamily (.univ 0) := sorry

theorem wrongFamily_true :
    inst (.pi (T (.var 0)) (T (.var 0))) (.lit true) = .pi (T (.lit true)) (T (.var 0)) :=
  sorry

/-! ## Homework 5.6 (The post-processor)

Define `post : Πb:Bool. T(b) → T(b)` by
`post = λb. case b return z.(T(z) → T(z)) of true ⇒ flip | false ⇒ λg. λx. flip (g x)`.
In immediate mode it flips the Boolean answer; in query mode it composes the returned
function with `flip`.

Derive the type of `post`. In the false branch the expected type of `λg. λx. flip (g x)` is
`T(false) → T(false)`, and the inner abstraction must be checked against `T(false)`, which is
a conditional, not a product: type it at `Bool → Bool` first and convert. Then derive the type
of `post b` for an open mode `b` (the context `[.bool]`), type the call
`post false flip true` as a Boolean, and execute it. -/

def post : E := sorry

theorem post_typed : Has Γ post (.pi .bool postFamily) := sorry

theorem post_open : Has [.bool] (.app post (.var 0)) (arr (T (.var 0)) (T (.var 0))) := sorry

theorem post_call :
    Has [] (.app (.app (.app post (.lit false)) flipBit) (.lit true)) .bool := sorry

theorem post_runs :
    Steps (.app (.app (.app post (.lit false)) flipBit) (.lit true)) (.lit true) := sorry

end Dep
