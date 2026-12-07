import DTBook.Ch22

/-!
# Chapter 5 · Exercise sheet

Computation and counterexample problems on the reader of Chapter 5. Replace each `sorry`
by a proof. The definitions `read`, `readerAt`, `T`, `m` and the facts of Chapter 4
(`T_typed`, `T_true`, `T_false`, `T_m`, `m_typed`) are available.
-/

namespace Dep

/-! ## Exercise 5.1 (Reading the input line)

Write down the execution of `read m` by hand, one step per line, and separately the
computation of `m` inside the type `T(m)`. The function `read` is already a value, so
App-Arg reduces the argument `m` first, and the first step of the term happens inside `m`.
The type is never executed: `T(m) ≡ Bool` is a conversion, and deriving `read m : Bool`
runs nothing. Then prove the four statements below: the
first step of the term, the whole execution, the conversion of the type, and the typing
`read m : Bool` that a caller in immediate mode needs. -/

theorem readM_first_step : Step (.app read m) (.app read (.lit true)) := sorry

theorem readM_runs : Steps (.app read m) (.lit true) := sorry

theorem T_m_bool : Conv (T m) .bool := sorry

theorem readM_bool : Has [] (.app read m) .bool := sorry

/-! ## Exercise 5.2 (Swapped branches)

Swap the two branches of the reader and keep the family `z.T(z)`:
`readSwap = λb. case b return z.T(z) of true ⇒ flip | false ⇒ true`.

(a) Compute the two instances of the family that the branches are checked against. Passing
from the derivations `flip : Bool → Bool` and `true : Bool` to those instances would need
the conversions `Bool → Bool ≡ Bool` and `Bool ≡ Bool → Bool`; say which premises of
Bool-Elim they serve.

(b) Assume that `readSwap` has the type `Πb:Bool. T(b)`, and derive from that assumption
that the call `readSwap false true` has the type `Bool`.

(c) Show that this call executes to `true true` and that `true true` is stuck: it is not a
value and takes no step. Together, (b) and (c) say that giving `readSwap` the reader's type
would let a typed program get stuck. (That no derivation of that type exists is a
separate negative statement; the argument this book describes for it uses the confluence
of conversion, left out of scope in Section 5.10.) -/

def readSwap : E := .lam (.elim (T (.var 0)) (.var 0) flipBit (.lit true))

theorem readSwap_expected :
    inst (T (.var 0)) (.lit true) = T (.lit true) ∧
      inst (T (.var 0)) (.lit false) = T (.lit false) := sorry

theorem readSwap_would_type (h : Has [] readSwap (.pi .bool (T (.var 0)))) :
    Has [] (.app (.app readSwap (.lit false)) (.lit true)) .bool := sorry

theorem readSwap_runs :
    Steps (.app (.app readSwap (.lit false)) (.lit true)) (.app (.lit true) (.lit true)) :=
  sorry

theorem readSwap_stuck (u : E) :
    ¬ Value (.app (.lit true) (.lit true)) ∧ ¬ Step (.app (.lit true) (.lit true)) u := sorry

/-! ## Exercise 5.3 (Levels of products)

Compute the universe level of each product with Π-Form before proving it: the type of the
reader, the family `λz. T(z)` as a function from Booleans to types, and the type
`ΠX:U₀. X → X` of the polymorphic identity. For the last one, recall that `arr (.var 0)
(.var 0)` raises the codomain's index, and look up the two variables in their contexts. -/

theorem readType_level : Has [] (.pi .bool (T (.var 0))) (.univ 0) := sorry

theorem family_typed : Has [] (.lam (T (.var 0))) (.pi .bool (.univ 0)) := sorry

theorem polyId_level : Has [] (.pi (.univ 0) (arr (.var 0) (.var 0))) (.univ 1) := sorry

end Dep
