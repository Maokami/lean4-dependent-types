import DTBook.Ch08

/-!
# Chapter 8 · Solutions

In 8.1 the inner application returns `T(false)`. The second application
exposes `Bool → Bool`. At mode `true` it exposes `Bool` and stops.
In 8.2 the step inside the domain uses Cong-Π with Refl in the codomain.
Zero comparison fuel exhausts the search because the two trees differ and
one step is still available. In 8.3 the left endpoint matches immediately
and the right endpoint takes one If-False step. A literal `false` in place
of the right endpoint would leave distinct stopped trees.
-/

namespace Dep.Check

def sheetReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

def sheetReaderType : E := .pi .bool (T (.var 0))

theorem readerFalse_derivation :
    Has [] (.app (.app (.ann sheetReader sheetReaderType) (.lit false)) (.lit true)) .bool := by
  have signature : Has [] sheetReaderType (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  have family : Has [.bool, .bool] (T (.var 0)) (.univ 0) := T_typed (.var .here)
  have onBranch : Has [.bool] (.lit true) (inst (T (.var 0)) (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have offBranch : Has [.bool] flipBit (inst (T (.var 0)) (.lit false)) :=
    .conv flipBit_typed (.symm T_false) (T_typed .lit)
  have reader : Has [] sheetReader sheetReaderType :=
    .lam signature (Has.elim (i := 0) family (.var .here) onBranch offBranch)
  have inner : Has [] (.app (.ann sheetReader sheetReaderType) (.lit false)) (T (.lit false)) :=
    Has.app (A := .bool) (B := T (.var 0)) (.ann signature reader) .lit
  have deferred : Has [] (.app (.ann sheetReader sheetReaderType) (.lit false)) (.pi .bool .bool) :=
    .conv inner T_false arr_bool_typed
  exact Has.app (A := .bool) (B := .bool) deferred .lit

theorem readerFalse_synth :
    infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
      (.lit false)) (.lit true)) = .ok .bool := rfl

theorem nestedProduct_compares :
    (match compare 1 (.pi (T (.lit true)) .bool) (.pi .bool .bool) with
     | .ok _ => true
     | _ => false) = true := rfl

theorem openReflexivity_checks :
    check 32 [.bool] (.refl (.var 0))
      (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0))) =
      .ok () := rfl

/-! ### Exercise 8.2(b)

Cong-If lifts the inner If-False step. The outer If-True is the second step.
The open condition has no head step, so zero fuel suffices. -/

theorem readerFamily_headFuel :
    ((whnf 1 (T m)).bind (fun head => .ok head.val)) = .exhausted ∧
    ((whnf 2 (T m)).bind (fun head => .ok head.val)) = .ok .bool ∧
    ((whnf 0 (T (.var 0))).bind (fun head => .ok head.val)) =
      .ok (T (.var 0)) :=
  ⟨rfl, rfl, rfl⟩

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

-- The first component checks at Bool. The annotated reader returns its family
-- at precisely that mode, which supplies the second Σ-Intro premise.
def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E := match t with
  | .ordinary term => infer fuel Γ term
  | .send mode => (check fuel Γ (sendTerm mode) Packet).bind (fun () => .ok Packet)

theorem inferWithSend_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithSend fuel Γ (.ordinary term) = infer fuel Γ term := rfl

theorem inferWithSend_answers :
    ∀ fuel Γ mode,
      (check fuel Γ (sendTerm mode) Packet = .ok () →
        inferWithSend fuel Γ (.send mode) = .ok Packet) ∧
      (check fuel Γ (sendTerm mode) Packet = .mismatch →
        inferWithSend fuel Γ (.send mode) = .mismatch) ∧
      (check fuel Γ (sendTerm mode) Packet = .exhausted →
        inferWithSend fuel Γ (.send mode) = .exhausted) := by
  intro fuel Γ mode
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [inferWithSend, h] <;> rfl

theorem sendLiteral_synth :
    inferWithSend 32 [] (.send (.lit false)) = .ok Packet := rfl

theorem sendOpen_synth :
    inferWithSend 32 [.bool] (.send (.var 0)) = .ok Packet := rfl

theorem sendFunction_mismatch :
    inferWithSend 32 [] (.send flipBit) = .mismatch := rfl

theorem sendZero_exhausted :
    inferWithSend 0 [] (.send (.lit true)) = .exhausted := rfl

theorem sendType_mismatch :
    inferWithSend 32 [] (.send .bool) = .mismatch := rfl

theorem sendUnbound_mismatch :
    inferWithSend 32 [] (.send (.var 0)) = .mismatch := rfl

theorem sendBelowBoundary_exhausted :
    inferWithSend 13 [] (.send (.lit false)) = .exhausted := rfl

theorem sendAtBoundary_synth :
    inferWithSend 14 [] (.send (.lit false)) = .ok Packet := rfl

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

def inferWithNot (fuel : Nat) (Γ : List E) (t : NotSyntax) : Result E := match t with
  | .ordinary term => infer fuel Γ term
  | .negate operand => (check fuel Γ (notTerm operand) .bool).bind (fun () => .ok .bool)

theorem inferWithNot_ordinary (fuel : Nat) (Γ : List E) (term : E) :
    inferWithNot fuel Γ (.ordinary term) = infer fuel Γ term := rfl

theorem inferWithNot_answers :
    ∀ fuel Γ operand,
      (check fuel Γ (notTerm operand) .bool = .ok () →
        inferWithNot fuel Γ (.negate operand) = .ok .bool) ∧
      (check fuel Γ (notTerm operand) .bool = .mismatch →
        inferWithNot fuel Γ (.negate operand) = .mismatch) ∧
      (check fuel Γ (notTerm operand) .bool = .exhausted →
        inferWithNot fuel Γ (.negate operand) = .exhausted) := by
  intro fuel Γ operand
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [inferWithNot, h] <;> rfl

theorem negateLiteral_synth :
    inferWithNot 32 [] (.negate (.lit false)) = .ok .bool := rfl

theorem negateOpen_synth :
    inferWithNot 32 [.bool] (.negate (.var 0)) = .ok .bool := rfl

theorem negateType_mismatch :
    inferWithNot 32 [] (.negate .bool) = .mismatch := rfl

theorem negateUnbound_mismatch :
    inferWithNot 32 [] (.negate (.var 0)) = .mismatch := rfl

theorem negateZero_exhausted :
    inferWithNot 0 [] (.negate (.lit true)) = .exhausted := rfl

end Dep.Check
