import DTBook.Ch29

/-!
# Chapter 8 · Homework sheet

Extend synthesis at the entry point with a new expression, `send b`, whose
underlying term is `⟨b, read b⟩`. A successful rule checks the mode at `.bool`
and returns `Packet`. The annotated reader gives the second component type
`T b` by Π-Elim. Explain how this yields the Σ-Intro premises, then implement
the rule without making a bare pair synthesize. The extension has one outer
`send` form. Its mode and ordinary input terms are still expressions of `E`.
-/

namespace Dep.Check

inductive SendSyntax where
  | ordinary (t : E)
  | send (mode : E)

/-! ## Homework 8.4 (A synthesis rule for sending)

Delegate ordinary syntax to `infer`. For `send mode`, use `check` to validate
the context and the mode. Preserve a `mismatch` or `exhausted` response exactly.
Test a literal, an open mode, a non-Boolean argument and a zero budget. -/

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := sorry

end Dep.Check
