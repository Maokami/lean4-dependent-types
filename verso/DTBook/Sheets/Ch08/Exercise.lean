import DTBook.Ch08

/-!
# Chapter 8 · Exercise sheet

Draw each bidirectional derivation by hand, marking where a type is returned,
where a type is supplied, and where head reduction or comparison is needed.
Compare your trace with each `#eval` and replace each `sorry` with a proof.
The local fixture is the reader of Chapter 5 written as a standalone tree.
-/

namespace Dep.Check

def sheetReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

def sheetReaderType : E := .pi .bool (T (.var 0))

/-! ## Exercise 8.1 (Using a deferred reply)

Before running either command, draw the derivation of the annotated reader
and its two applications. The inner application returns `T(false)`; use
conversion and its formation premise before applying the result to `true`.
Formalize the declarative judgment below. Then run both commands to compare
with your trace. At mode `true`, predict which test fails first. -/

theorem readerFalse_derivation :
    Has [] (.app (.app (.ann sheetReader sheetReaderType) (.lit false)) (.lit true)) .bool := sorry

#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit false)) (.lit true))
#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit true)) (.lit true))

theorem readerFalse_synth :
    infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
      (.lit false)) (.lit true)) = .ok .bool := rfl

/-! ## Exercise 8.2 (A computation inside the domain)

Predict the outcome before running the commands. The equalities below check the computation.
Draw the check of a function at a product whose domain is written differently
from the annotated function's domain only by the conversion `T(true) ≡ Bool`.
Both products already have visible heads. Which congruence gives the missing
step, and what happens if the budget for comparison is zero? -/

#eval check 32 [] (.ann (.lam (.var 0)) (.pi .bool .bool))
  (.pi (T (.lit true)) .bool)
#eval (compare 0 (.pi (T (.lit true)) .bool) (.pi .bool .bool)).bind (fun _ => .ok ())

theorem nestedProduct_compares :
    (match compare 1 (.pi (T (.lit true)) .bool) (.pi .bool .bool) with
     | .ok _ => true
     | _ => false) = true := sorry

/-! ### Exercise 8.2(b) (Fuel for head reduction)

Predict the outcome before running the commands. The equalities below check the computation.
Trace the head steps of `T(m)` and name the conversion rule for each one.
Explain why zero fuel suffices for `T(#0)`. The statement extracts the
reduced expression from a successful answer of `whnf`. -/

theorem readerFamily_headFuel :
    ((whnf 1 (T m)).bind (fun head => .ok head.val)) = .exhausted ∧
    ((whnf 2 (T m)).bind (fun head => .ok head.val)) = .ok .bool ∧
    ((whnf 0 (T (.var 0))).bind (fun head => .ok head.val)) =
      .ok (T (.var 0)) := sorry

/-! ## Exercise 8.3 (Reflexivity in an open context)

Predict the outcome before running the commands. The equalities below check the computation.
In the context `b : Bool`, check `refl b` at the identity from `b` to
`if false then false else b`. Mark the two endpoint comparisons and the
classification of the expected type. What changes if the second endpoint
is the literal `false`? -/

#eval check 32 [.bool] (.refl (.var 0))
  (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0)))
#eval check 32 [.bool] (.refl (.var 0)) (.id .bool (.var 0) (.lit false))

theorem openReflexivity_checks :
    check 32 [.bool] (.refl (.var 0))
      (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0))) =
      .ok () := sorry

end Dep.Check
