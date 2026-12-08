import DTBook.Ch29

/-!
# Chapter 8 · Homework sheet

Extend synthesis at the entry point with a new expression, `send b`, whose
underlying term is `⟨b, read b⟩`. The rule builds the pair using an annotated reader, checks it at `Packet`
and returns `Packet` on success. The annotated reader gives the second component type
`T b` by Π-Elim. Explain how this yields the Σ-Intro premises, then implement
the rule without making a bare pair synthesize. The extension has one outer
`send` form. Its mode and ordinary input terms are still expressions of `E`.
-/

namespace Dep.Check

def sendSheetReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

inductive SendSyntax where
  | ordinary (t : E)
  | send (mode : E)

/-! ## Homework 8.4 (A synthesis rule for sending)

Delegate ordinary syntax to `infer`. For `send mode`, use `check` on the pair
with `sendSheetReader` annotated by `readerSignature`. Preserve `mismatch` and `exhausted`.
Test a literal, an open mode, a non-Boolean argument and a zero budget. -/

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := sorry

end Dep.Check
