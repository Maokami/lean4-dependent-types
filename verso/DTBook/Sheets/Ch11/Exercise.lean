import DTBook.Ch11

/-! # Chapter 11 · Exercise -/

namespace Dep.Ch11Sheets
open Check

def fork11 : E := .ite (.lit true) (.ann .tt .unit) .tt

def left11 : E := .ann .tt .unit

def right11 : E := .ite (.lit true) .tt .tt

/-! ## 11.1

First contract the root, then instead erase the selected annotation under the conditional. Give both steps and join them at tt by writing each path explicitly. -/

theorem forkLeft11 : Par fork11 left11 := sorry

theorem forkRight11 : Par fork11 right11 := sorry

theorem forkJoin11 : ParStar left11 .tt ∧ ParStar right11 .tt := sorry

/-! ## 11.2

Reduce each reply type. Use head separation on Bool and the product you obtained, then transfer the contradiction back along the conversions. -/

theorem replyHeads11 (h : Conv .bool (arr .bool .bool)) : False := sorry

theorem repliesDifferent11 : ¬ Conv (T (.lit true)) (T (.lit false)) := sorry

/-! ## 11.3

Fill the Bool, product and Nat rows of the canonical forms table. The type A of the value may itself require conversion. -/

theorem boolValue11 (h : Has [] t A) (v : Value t) (c : Conv A .bool) :
    ∃ b, t = .lit b := sorry

theorem functionValue11 (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    ∃ b, t = .lam b := sorry

theorem natValue11 (h : Has [] t A) (v : Value t) (c : Conv A .nat) :
    t = .zero ∨ ∃ k, t = .succ k ∧ Value k := sorry

/-! ## 11.4

Return to the unclassified target of Chapter 9. Recover the conversion it would force, then use separation to close the case. -/

theorem badTarget11 : ¬ Has [] (.lit true) (.ite (.lit true) .bool (.lit true)) := sorry

end Dep.Ch11Sheets
