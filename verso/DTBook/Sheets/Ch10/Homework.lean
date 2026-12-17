import DTBook.Ch10

/-! # Chapter 10 · Homework

Fill in each unfinished declaration. -/

namespace Dep.Ch10Sheets
open NatExamples Check

/-! ## 10.5

Write the conversion for n + 0 with n still a variable. Explain on paper why that argument does not compute 0 + n at a variable. Rebuild its proof from the motive, the zero case and the two-variable step, then check it. -/

theorem rightZero10 (n : E) : Conv (plus n .zero) n := sorry

def leftZeroProof10 : E := sorry

theorem leftZeroChecked10 : check 17 [] leftZeroProof10 (.pi .nat motive) = .ok () := sorry

def predForCancel (t : E) : E := .natrec .nat .zero (.var 1) t

def cancelSuccType : E :=
  .pi .nat (.pi .nat (.pi (.id .nat (.succ (.var 1)) (.succ (.var 0)))
    (.id .nat (.var 2) (.var 1))))

/-! ## 10.6

Under a, b and an equality between their successors, transport a reflexivity proof through the family z ↦ Id Nat (pred (succ a)) (pred z). Supply the lambda term, check it and recover a typing derivation. Track the index of a when entering the transport family. -/

def cancelSucc10 : E := sorry

theorem cancelSuccChecked10 : check 64 [] cancelSucc10 cancelSuccType = .ok () := sorry

theorem cancelSuccTyped10 : Has [] cancelSucc10 cancelSuccType := sorry

/-! ## 10.7

Predict the results at budgets 9 and 10 before computing. Then change the closed expected type to Bool → Nat at budget 10. Explain which result means the run stopped for lack of fuel and which reports a failed check. -/

theorem doubleBudgetNine10 : check 9 [] double (arr .nat .nat) = .exhausted := sorry

theorem doubleBudgetTen10 : check 10 [] double (arr .nat .nat) = .ok () := sorry

theorem doubleWrongDomain10 : check 10 [] double (arr .bool .nat) = .mismatch := sorry

end Dep.Ch10Sheets
