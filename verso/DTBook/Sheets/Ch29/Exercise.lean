import DTBook.Ch29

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

Draw the two applications and the annotation's premises, down to the branch
checks in the reader. Give the type before head reduction at the outer
application. Then change the mode to `true` and locate the first failed test. -/

#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit false)) (.lit true))
#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit true)) (.lit true))

theorem readerFalse_synth :
    infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
      (.lit false)) (.lit true)) = .ok .bool := sorry

/-! ## Exercise 8.2 (A computation inside the domain)

Draw the check of a function at a product whose domain is written differently
from the annotated function's domain only by the conversion `T(true) ≡ Bool`.
Both products already have visible heads. Which congruence gives the missing
step, and what happens if the budget for comparison is zero? -/

#eval check 32 [] (.ann (.lam (.var 0)) (.pi .bool .bool))
  (.pi (T (.lit true)) .bool)

theorem nestedProduct_compares :
    (match compare 1 (.pi (T (.lit true)) .bool) (.pi .bool .bool) with
     | .ok _ => true
     | _ => false) = true := sorry

/-! ### Exercise 8.2(b) (Fuel for head reduction)

Trace the head steps of `T(m)` and name the conversion rule for each one.
Explain why zero fuel suffices for `T(#0)`. The statement extracts the
reduced expression from a successful answer of `whnf`. -/

theorem readerFamily_headFuel :
    ((whnf 1 (T m)).bind (fun head => .ok head.val)) = .exhausted ∧
    ((whnf 2 (T m)).bind (fun head => .ok head.val)) = .ok .bool ∧
    ((whnf 0 (T (.var 0))).bind (fun head => .ok head.val)) =
      .ok (T (.var 0)) := sorry

/-! ## Exercise 8.3 (Reflexivity in an open context)

In the context `b : Bool`, check `refl b` at the identity from `b` to
`if false then false else b`. Mark the two endpoint comparisons and the
classification of the expected type. What changes if the second endpoint
is the literal `false`? -/

#eval check 32 [.bool] (.refl (.var 0))
  (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0)))

theorem openReflexivity_checks :
    check 32 [.bool] (.refl (.var 0))
      (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0))) =
      .ok () := sorry

end Dep.Check
