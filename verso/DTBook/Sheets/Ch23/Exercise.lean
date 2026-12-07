import DTBook.Ch23

/-!
# Chapter 2 · Exercise sheet

Compute each right side by hand before proving the equation in Lean. Replace each
`sorry` with a definition or a proof.
-/

namespace Simple.FunctionsAndSubstitution.Sheet

/-! ## Exercise 2.1 (Counting list entries)

Define length by matching on the empty list and on `_ :: xs`. Prove that it agrees
with `List.length`, and that it adds across append. For both proofs, induct on the
first list and simplify with the equations of your definition. Contrast length
with a function that always returns zero: the append equation alone also holds
for that function. -/

def listLength : List Ty → Nat := sorry

theorem listLength_agrees (Γ : List Ty) : listLength Γ = Γ.length := sorry

theorem listLength_append (Γ Δ : List Ty) :
    listLength (Γ ++ Δ) = listLength Γ + listLength Δ := sorry

theorem zeroLength_append (Γ Δ : List Ty) :
    (fun _ : List Ty => 0) (Γ ++ Δ) =
      (fun _ : List Ty => 0) Γ + (fun _ : List Ty => 0) Δ := sorry

/-! ## Exercise 2.2 (Moving references)

A body uses both a bound input and a variable from the surrounding context.
Insert a new assumption at the front of that surrounding context. Compute both
indices underneath the lambda. Next compute `up` of the identity at all inputs.
Use `funext` before the two index cases. -/

theorem raiseMixed :
    ren Nat.succ (Tm.lam (Tm.app (Tm.var 0) (Tm.var 1))) =
      Tm.lam (Tm.app (Tm.var 0) (Tm.var 2)) := sorry

theorem upIdentity : up (fun i => i) = fun i => i := sorry

/-! ## Exercise 2.3 (Two replacements at once)

Define `σ` by matching on the index, sending slot zero to `#1` and every successor slot to `false`. Trace the
substitution through the two leaves of an application. In particular, the newly
inserted `#1` is a result in the destination, so the substitution is finished
when it inserts it. -/

def exampleSubstitution : Nat → Tm := sorry

theorem replaceTogether :
    sub exampleSubstitution (Tm.app (Tm.var 0) (Tm.var 1)) =
      Tm.app (Tm.var 1) (Tm.lit false) := sorry

/-! ## Exercise 2.4 (Detecting capture by type)

Suppose the surrounding variable `z` has type `Bool → Bool` and the inner
parameter `y` has type `Bool`. Instantiate the body of `λx. λy. x` with `z`.
Prove the result has type `Bool → (Bool → Bool)`. The faulty lift of Section 2.7
would produce `λy. y`. Use inversion of Lam, Var and Here to rule out that type
for the faulty result. -/

theorem capturedBodyCorrect :
    HasType [Ty.arr Ty.bool Ty.bool] (inst (Tm.lam (Tm.var 1)) (Tm.var 0))
      (Ty.arr Ty.bool (Ty.arr Ty.bool Ty.bool)) := sorry

theorem capturedBodyImpossible
    (h : HasType [Ty.arr Ty.bool Ty.bool] (Tm.lam (Tm.var 0))
      (Ty.arr Ty.bool (Ty.arr Ty.bool Ty.bool))) : False := sorry


/-! ## Exercise 2.5 (Typing and stepping inside a call)

Build the type derivation of `flip (flip m)` and give its first step using
App-Arg twice. Now put a variable in the operator position and leave `m`
as its argument. Rule out each of the three application steps. In particular,
App-Arg would require a value proof for the variable. -/

theorem nestedFlip_typed :
    HasType [] (Tm.app flipBit (Tm.app flipBit m)) Ty.bool := sorry

theorem nestedFlip_first :
    Step (Tm.app flipBit (Tm.app flipBit m))
      (Tm.app flipBit (Tm.app flipBit (Tm.lit true))) := sorry

theorem variableCall_noStep
    (h : Step (Tm.app (Tm.var 0) m) u) : False := sorry

end Simple.FunctionsAndSubstitution.Sheet
