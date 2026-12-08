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

/-! ## Homework 8.4

The mode check supplies the premise for Π-Elim on the reader and for the
first component of the pair. The reader's synthesized instance supplies
the second component at precisely the type demanded by Σ-Intro. -/

inductive SendSyntax where
  | ordinary (t : E)
  | send (mode : E)

def sendSheetReader : E := sheetReader

def inferWithSend (fuel : Nat) (Γ : List E) (t : SendSyntax) : Result E :=
  match t with
  | .ordinary t => infer fuel Γ t
  | .send mode =>
      (check fuel Γ
        (.pair mode (.app (.ann sendSheetReader readerSignature) mode))
        Packet).bind (fun () => .ok Packet)

theorem sendLiteral_synth : inferWithSend 32 [] (.send (.lit false)) = .ok Packet :=
  rfl

theorem sendOpen_synth : inferWithSend 32 [.bool] (.send (.var 0)) = .ok Packet :=
  rfl

theorem sendFunction_mismatch : inferWithSend 32 [] (.send flipBit) = .mismatch :=
  rfl

theorem sendZero_exhausted : inferWithSend 0 [] (.send (.lit true)) = .exhausted :=
  rfl

end Dep.Check
