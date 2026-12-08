import DTBook.Ch30

/-!
# Chapter 9 · Solutions

Every declaration of the exercise sheet and the homework sheet, with the same header, proved.
-/

namespace Dep.Check

def soundReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

/-! ## Exercise 9.1

The classification of `T(true)` runs If in synthesis: `true` checks at `Bool`, `Bool`
synthesizes `U₀`, and `Bool → Bool` checks at `U₀`. It supplies the third premise of Conv.
The literal synthesizes `Bool` by Lit, the first premise. Comparison reduces `T(true)` by
If-True in conversion and certifies `Bool ≡ T(true)`, the middle premise. The context
`[Bool]` is validated by WF-Ext from the classification of `Bool` in the empty context. -/

theorem literalAtFamily_sound :
    WF [.bool] ∧ (∃ i, Has [.bool] (T (.lit true)) (.univ i)) ∧
      Has [.bool] (.lit true) (T (.lit true)) :=
  check_sound (show check 32 [.bool] (.lit true) (T (.lit true)) = .ok () from rfl)

/-! ## Exercise 9.2

The checker first classifies `Bool`, then uses the checking case of If: the condition and
the first branch pass, and the second branch `flip` is a λ checked at `Bool`. Head reduction
of `Bool` exposes no product, so the answer is `mismatch`. Execution takes one If-True step.
Both If rules ask for one type for both branches, because the condition of an open or
unevaluated program does not tell the checker which branch will run. -/

theorem unselectedBranch_rejected :
    check 32 [] (.ite (.lit true) (.lit true) flipBit) .bool = .mismatch := rfl

theorem unselectedBranch_runs :
    Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) :=
  .head .iteTrue .refl

theorem unselectedBranch_needs
    (h : Has [] (.ite (.lit true) (.lit true) flipBit) .bool) :
    ∃ A, Has [] flipBit A ∧ Conv A .bool := by
  obtain ⟨A, -, hf, hA⟩ := ite_types h
  exact ⟨A, hf, hA⟩

/-! ## Exercise 9.3

The new case uses Theorem 9.2 for the mode, which gives the context and `b : Bool`. Σ-Intro
needs `Packet : U₀`, the mode, and the reply at `T(#0)[b/#0]`, which is the type that Π-Elim
gives the application of the reader. -/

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
    Has Γ soundReader (.pi .bool (T (.var 0))) := by
  have piTyped : Has Γ (.pi .bool (T (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  have onBranch : Has (.bool :: Γ) (.lit true) (inst (T (.var 0)) (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have offBranch : Has (.bool :: Γ) flipBit (inst (T (.var 0)) (.lit false)) :=
    .conv flipBit_typed (.symm T_false) (T_typed .lit)
  exact .lam piTyped (.elim (T_typed (.var .here)) (.var .here) onBranch offBranch)

theorem inferCourier_sound {fuel : Nat} {Γ : List E} {t : Courier} {A : E}
    (h : inferCourier fuel Γ t = .ok A) : WF Γ ∧ Has Γ t.meaning A := by
  cases t with
  | plain t => exact infer_sound h
  | send b =>
    simp only [inferCourier, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨⟨⟩, hb, rfl⟩ := h
    obtain ⟨hΓ, -, hb⟩ := check_sound hb
    exact ⟨hΓ, .pair Packet_typed hb (.app soundReader_typed hb)⟩

/-! ## Exercise 9.4

The careless rule's answer does not come from a check of the mode, so the proof of
Exercise 9.3 has no derivation `b : Bool` for Σ-Intro and for Π-Elim. For `send flip` the
meaning runs one β step inside the pair and then stops: Case-Cond needs a step of `flip`,
which is a λ, and neither Case-True nor Case-False applies. -/

def inferCourierCareless (fuel : Nat) (Γ : List E) : Courier → Result E
  | .plain t => infer fuel Γ t
  | .send _ => .ok Packet

theorem careless_answers_flip :
    inferCourierCareless 32 [] (.send flipBit) = .ok Packet := rfl

theorem careful_rejects_flip :
    inferCourier 32 [] (.send flipBit) = .mismatch := rfl

theorem sendFlip_runs :
    Steps (Courier.send flipBit).meaning
      (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) :=
  .head (.pairR .lam (.beta .lam)) .refl

theorem sendFlip_stuck :
    ¬ Value (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) ∧
      ∀ u, ¬ Step (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) u := by
  constructor
  · intro h
    cases h with
    | pair _ hb => cases hb
  · intro u h
    cases h with
    | pairL h => cases h
    | pairR _ h =>
      cases h with
      | elimCond h => cases h

/-! ## Homework 9.5

Synthesis for an application synthesizes the function first, and a λ has no synthesis
rule. Declaratively, Π-Intro and Π-Elim type the term. An annotation `(λx. x : Bool → Bool)`
gives synthesis its starting type. -/

def homeworkReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

theorem identityCall_rejected :
    infer 32 [] (.app (.lam (.var 0)) (.lit true)) = .mismatch := rfl

theorem identityCall_typed :
    Has [] (.app (.lam (.var 0)) (.lit true)) .bool :=
  .app (A := .bool) (B := .bool)
    (.lam (Has.pi (i := 0) (j := 0) .bool .bool) (.var .here)) .lit

theorem identityCall_annotated :
    Has [] (.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)) .bool :=
  (infer_sound (show infer 32 []
    (.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)) = .ok .bool from rfl)).2

/-! ## Homework 9.6

The smallest budget is `10`. Theorem 9.2 says nothing about the run with budget `9`: its
premise is a success, and `exhausted` is not one. Corollary 9.3 gives the derivation. -/

theorem homeworkReader_budget :
    check 9 [] homeworkReader (.pi .bool (T (.var 0))) = .exhausted ∧
      check 10 [] homeworkReader (.pi .bool (T (.var 0))) = .ok () :=
  ⟨rfl, rfl⟩

/-! ## Homework 9.7

A derivation for `U₀` ends in Univ followed by conversions. The missing step is
`¬ Conv (.univ 1) (.univ 0)`. It needs confluence of conversion: two convertible
expressions reduce to a common one, and distinct universes have no step. The book does not
prove confluence (Section 9.8). -/

theorem selfMember_rejected : check 32 [] (.univ 0) (.univ 0) = .mismatch := rfl

theorem univ_types {Γ : List E} {l : Nat} {X : E} (h : Has Γ (.univ l) X) :
    Conv (.univ (l+1)) X := by
  generalize ht : E.univ l = t at h
  induction h with
  | univ =>
    injection ht with ht
    subst ht
    exact .refl
  | conv _ hc _ ih _ => exact .trans (ih ht) hc
  | _ => cases ht

theorem selfMember_reduces (h : Has [] (.univ 0) (.univ 0)) :
    Conv (.univ 1) (.univ 0) :=
  univ_types h

end Dep.Check
