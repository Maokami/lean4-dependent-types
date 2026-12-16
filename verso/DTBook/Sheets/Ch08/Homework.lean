import DTBook.Ch08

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

Use the supplied `sendTerm` as the term for `send mode`. Ordinary expressions
go to `infer` with the same budget and context. For a send, run `check` on the
expanded term at `Packet` with that same budget and context. Turn success into
`.ok Packet`, and carry `.mismatch` and `.exhausted` through separately.

Prove the two general specifications as well as the concrete equalities. First
predict what changes when you remove the Boolean entry from the context, or
run the literal send at budgets 13 and 14. Explain why the concrete runs alone
cannot justify the rule for every budget, context and mode. -/

def sendTerm (mode : E) : E :=
  .pair mode (.app (.ann sendSheetReader readerSignature) mode)

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := sorry

theorem inferWithSend_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithSend fuel Γ (.ordinary term) = infer fuel Γ term := sorry

theorem inferWithSend_answers :
    ∀ fuel Γ mode,
      (check fuel Γ (sendTerm mode) Packet = .ok () →
        inferWithSend fuel Γ (.send mode) = .ok Packet) ∧
      (check fuel Γ (sendTerm mode) Packet = .mismatch →
        inferWithSend fuel Γ (.send mode) = .mismatch) ∧
      (check fuel Γ (sendTerm mode) Packet = .exhausted →
        inferWithSend fuel Γ (.send mode) = .exhausted) := sorry

theorem sendLiteral_synth :
    inferWithSend 32 [] (.send (.lit false)) = .ok Packet := sorry

theorem sendOpen_synth :
    inferWithSend 32 [.bool] (.send (.var 0)) = .ok Packet := sorry

theorem sendFunction_mismatch :
    inferWithSend 32 [] (.send flipBit) = .mismatch := sorry

theorem sendZero_exhausted :
    inferWithSend 0 [] (.send (.lit true)) = .exhausted := sorry

theorem sendType_mismatch :
    inferWithSend 32 [] (.send .bool) = .mismatch := sorry

theorem sendUnbound_mismatch :
    inferWithSend 32 [] (.send (.var 0)) = .mismatch := sorry

theorem sendBelowBoundary_exhausted :
    inferWithSend 13 [] (.send (.lit false)) = .exhausted := sorry

theorem sendAtBoundary_synth :
    inferWithSend 14 [] (.send (.lit false)) = .ok Packet := sorry

/-! ## Homework 8.5 (A rule for Boolean negation)

Reuse the same contract for `not operand`. Its expansion is
`if operand then false else true`. Use checking at `Bool` on the expanded
term to decide whether to synthesize `Bool`, retaining both failure answers.
Delegate ordinary expressions unchanged. State why the two fixed branches
fit the same type, and prove the general specifications and sample runs. -/

inductive NotSyntax where
  | ordinary (term : E)
  | negate (operand : E)

def notTerm (operand : E) : E :=
  .ite operand (.lit false) (.lit true)

def inferWithNot (fuel : Nat) (Γ : List E) (t : NotSyntax) : Result E := sorry

theorem inferWithNot_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithNot fuel Γ (.ordinary term) = infer fuel Γ term := sorry

theorem inferWithNot_answers :
    ∀ fuel Γ operand,
      (check fuel Γ (notTerm operand) .bool = .ok () →
        inferWithNot fuel Γ (.negate operand) = .ok .bool) ∧
      (check fuel Γ (notTerm operand) .bool = .mismatch →
        inferWithNot fuel Γ (.negate operand) = .mismatch) ∧
      (check fuel Γ (notTerm operand) .bool = .exhausted →
        inferWithNot fuel Γ (.negate operand) = .exhausted) := sorry

theorem negateLiteral_synth :
    inferWithNot 32 [] (.negate (.lit false)) = .ok .bool := sorry

theorem negateOpen_synth :
    inferWithNot 32 [.bool] (.negate (.var 0)) = .ok .bool := sorry

theorem negateType_mismatch :
    inferWithNot 32 [] (.negate .bool) = .mismatch := sorry

theorem negateUnbound_mismatch :
    inferWithNot 32 [] (.negate (.var 0)) = .mismatch := sorry

theorem negateZero_exhausted :
    inferWithNot 0 [] (.negate (.lit true)) = .exhausted := sorry

end Dep.Check
