import DTBook.Ch02

/-!
# Chapter 2 · Solutions

Definitions and proofs for the exercise sheet and the homework sheet.
-/

namespace Simple.FunctionsAndSubstitution.Sheet

/-! ## Exercise 2.1 -/

def listLength : List Ty → Nat
  | [] => 0
  | _ :: rest => 1 + listLength rest

theorem listLength_agrees (Γ : List Ty) : listLength Γ = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [listLength, ih, Nat.add_comm]

theorem listLength_append (Γ Δ : List Ty) :
    listLength (Γ ++ Δ) = listLength Γ + listLength Δ := by
  induction Γ with
  | nil => simp [listLength]
  | cons A Γ ih => simp [listLength, ih, Nat.add_left_comm, Nat.add_comm]

theorem zeroLength_append (Γ Δ : List Ty) :
    (fun _ : List Ty => 0) (Γ ++ Δ) =
      (fun _ : List Ty => 0) Γ + (fun _ : List Ty => 0) Δ := rfl

/-! ## Exercise 2.2 -/

theorem raiseMixed :
    ren Nat.succ (Tm.lam (Tm.app (Tm.var 0) (Tm.var 1))) =
      Tm.lam (Tm.app (Tm.var 0) (Tm.var 2)) := by
  simp [ren, up]

theorem upIdentity : up (fun i => i) = fun i => i := by
  apply funext
  intro i
  cases i with
  | zero => rfl
  | succ i => rfl

/-! ## Exercise 2.3 -/

def exampleSubstitution : Nat → Tm
  | 0 => Tm.var 1
  | _+1 => Tm.lit false

theorem replaceTogether :
    sub exampleSubstitution (Tm.app (Tm.var 0) (Tm.var 1)) =
      Tm.app (Tm.var 1) (Tm.lit false) := by
  simp [sub, exampleSubstitution]

/-! ## Exercise 2.4 -/

theorem capturedBodyCorrect :
    HasType [Ty.arr Ty.bool Ty.bool] (inst (Tm.lam (Tm.var 1)) (Tm.var 0))
      (Ty.arr Ty.bool (Ty.arr Ty.bool Ty.bool)) :=
  HasType.lam (HasType.var (Lookup.there Lookup.here))

theorem capturedBodyImpossible
    (h : HasType [Ty.arr Ty.bool Ty.bool] (Tm.lam (Tm.var 0))
      (Ty.arr Ty.bool (Ty.arr Ty.bool Ty.bool))) : False := by
  cases h with
  | lam hb =>
    cases hb with
    | var hl => cases hl

/-! ## Exercise 2.5 -/

theorem nestedFlip_typed :
    HasType [] (Tm.app flipBit (Tm.app flipBit m)) Ty.bool :=
  HasType.app flipBit_typed (HasType.app flipBit_typed m_typed)

theorem nestedFlip_first :
    Step (Tm.app flipBit (Tm.app flipBit m))
      (Tm.app flipBit (Tm.app flipBit (Tm.lit true))) :=
  Step.appArg Value.lam (Step.appArg Value.lam Step.iteFalse)

theorem variableCall_noStep
    (h : Step (Tm.app (Tm.var 0) m) u) : False := by
  cases h with
  | appFun hf => cases hf
  | appArg hv _ => cases hv

/-! ## Homework 2.6 -/

def lamTwo (b : Tm) : Tm := Tm.lam (Tm.lam b)

theorem lamTwo_typed (hb : HasType (B :: A :: Γ) b C) :
    HasType Γ (lamTwo b) (Ty.arr A (Ty.arr B C)) :=
  HasType.lam (HasType.lam hb)

theorem twoCalls_typed (hf : HasType Γ f (Ty.arr A (Ty.arr B C)))
    (ha : HasType Γ a A) (hb : HasType Γ b B) :
    HasType Γ (Tm.app (Tm.app f a) b) C :=
  HasType.app (HasType.app hf ha) hb


def replaceTwo (a b : Tm) : Nat → Tm
  | 0 => b
  | 1 => a
  | i+2 => Tm.var i

theorem replaceTwo_scope :
    sub (replaceTwo (Tm.lit true) (Tm.var 0))
      (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))) =
      Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 1)) := rfl

theorem replaceTwo_agrees :
    sub (replaceTwo (Tm.lit true) (Tm.var 0))
      (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))) =
      inst (Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 2)))
        (Tm.var 0) ∧
      inst (Tm.lam (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))))
        (Tm.lit true) =
        Tm.lam (Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 2))) :=
  ⟨rfl, rfl⟩

/-! ## Homework 2.7 -/

theorem twoInputs_open :
    inst (Tm.lam (Tm.app flipBit (Tm.var 1))) (Tm.app flipBit (Tm.var 0)) =
      Tm.lam (Tm.app flipBit (Tm.app flipBit (Tm.var 1))) := rfl

theorem twoInputs_openTyped :
    HasType [Ty.bool]
      (inst (Tm.lam (Tm.app flipBit (Tm.var 1))) (Tm.app flipBit (Tm.var 0)))
      (Ty.arr Ty.bool Ty.bool) :=
  HasType.inst
    (HasType.app flipBit_typed (HasType.var Lookup.here))
    (HasType.lam (HasType.app flipBit_typed (HasType.var (Lookup.there Lookup.here))))

theorem twoInputs_openSecond :
    inst (Tm.app flipBit (Tm.app flipBit (Tm.var 1))) (Tm.lit false) =
      Tm.app flipBit (Tm.app flipBit (Tm.var 0)) := rfl

end Simple.FunctionsAndSubstitution.Sheet
