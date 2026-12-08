import DTBook.Ch09

/-!
# Chapter 9 · Exercise sheet

Problems on reading the checker's answers as derivations. Replace each `sorry` by a proof.
The checker of Chapter 8 and the soundness theorems `infer_sound` and `check_sound` of
Chapter 9 are available, with the lemmas `bind_eq_ok` and `pure_eq_ok` for taking a
successful `do` block apart. The reader of Chapter 5 is written below as a standalone tree.
-/

namespace Dep.Check

def soundReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

/-! ## Exercise 9.1 (Three conclusions from one success)

In the context `b : Bool`, check the literal `true` against `T(true)`. Write the run by
hand: the classification of the expected type, the synthesis for the literal and the
comparison. Then obtain from the success, by Theorem 9.2, the well-formedness of the
context, the classification of `T(true)` and the typing of `true`. Which premise of Conv
does each part of the run supply? -/

theorem literalAtFamily_sound :
    WF [.bool] ∧ (∃ i, Has [.bool] (T (.lit true)) (.univ i)) ∧
      Has [.bool] (.lit true) (T (.lit true)) := sorry

/-! ## Exercise 9.2 (The branch that never runs)

The conditional `if true then true else flip` executes to `true`, but the checker rejects
it at `Bool`. Find the failed test by hand. Then prove the rejection, the execution, and
that any derivation at `Bool` would type the branch `flip` at a type convertible to `Bool`.
Explain why the If rule of Chapter 1 and the If rule of Chapter 8 both inspect the branch
that execution never selects. -/

theorem unselectedBranch_rejected :
    check 32 [] (.ite (.lit true) (.lit true) flipBit) .bool = .mismatch := sorry

theorem unselectedBranch_runs :
    Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) := sorry

theorem unselectedBranch_needs
    (h : Has [] (.ite (.lit true) (.lit true) flipBit) .bool) :
    ∃ A, Has [] flipBit A ∧ Conv A .bool := sorry

/-! ## Exercise 9.3 (A rule for sending)

Extend synthesis with one new form, `send b`, which stands for `⟨b, read b⟩`. The new rule
checks the mode at `Bool` and returns `Packet`. First derive the type of the reader in every
context, as in Section 5.6. Then prove soundness of the extended synthesis. The new case
must be built from the old rules alone: Σ-Intro with the formation of `Packet`, the mode
and an application of the reader. -/

inductive Courier where
  | plain (t : E)
  | send (mode : E)

/-- The expression of `E` that each form stands for. -/
def Courier.meaning : Courier → E
  | .plain t => t
  | .send b => .pair b (.app soundReader b)

def inferCourier (fuel : Nat) (Γ : List E) : Courier → Result E
  | .plain t => infer fuel Γ t
  | .send b => do
      let _ ← check fuel Γ b .bool
      pure Packet

theorem soundReader_typed {Γ : List E} :
    Has Γ soundReader (.pi .bool (T (.var 0))) := sorry

theorem inferCourier_sound {fuel : Nat} {Γ : List E} {t : Courier} {A : E}
    (h : inferCourier fuel Γ t = .ok A) : WF Γ ∧ Has Γ t.meaning A := sorry

/-! ## Exercise 9.4 (A rule that always answers)

A careless implementation returns `Packet` for every `send` without looking at the mode.
Show that it answers for `send flip` while the rule of Exercise 9.3 rejects it. Then run
the meaning of `send flip` until it stops and show that the result is stuck. Where does
the proof of Exercise 9.3 break for the careless rule? -/

def inferCourierCareless (fuel : Nat) (Γ : List E) : Courier → Result E
  | .plain t => infer fuel Γ t
  | .send _ => .ok Packet

theorem careless_answers_flip :
    inferCourierCareless 32 [] (.send flipBit) = .ok Packet := sorry

theorem careful_rejects_flip :
    inferCourier 32 [] (.send flipBit) = .mismatch := sorry

theorem sendFlip_runs :
    Steps (Courier.send flipBit).meaning
      (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) := sorry

theorem sendFlip_stuck :
    ¬ Value (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) ∧
      ∀ u, ¬ Step (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) u :=
  sorry

end Dep.Check
