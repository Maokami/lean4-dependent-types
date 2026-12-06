import Binding
namespace Poly

inductive Ty where
  | var (i : Nat)
  | bit
  | arr (a b : Ty)
  | all (body : Ty)
  deriving DecidableEq, Repr

def rename (ρ : Nat → Nat) : Ty → Ty
  | .var i => .var (ρ i)
  | .bit => .bit
  | .arr a b => .arr (rename ρ a) (rename ρ b)
  | .all b => .all (rename (Workbook.liftRen ρ) b)

def subst (σ : Nat → Ty) : Ty → Ty
  | .var i => σ i
  | .bit => .bit
  | .arr a b => .arr (subst σ a) (subst σ b)
  | .all b => .all (subst (fun | 0 => .var 0 | i+1 => rename Nat.succ (σ i)) b)

def inst (a b : Ty) := subst (fun | 0 => a | i+1 => .var i) b

def Scoped (n : Nat) : Ty → Prop
  | .var i => i < n
  | .bit => True
  | .arr a b => Scoped n a ∧ Scoped n b
  | .all b => Scoped (n+1) b

inductive Tm where
  | var (i : Nat)
  | lit (b : Bool)
  | lam (a : Ty) (b : Tm)
  | app (f x : Tm)
  | tabs (b : Tm)
  | tapp (f : Tm) (a : Ty)

inductive Has : Nat → List Ty → Tm → Ty → Prop where
  | var : Γ[i]? = some A → Has n Γ (.var i) A
  | lit : Has n Γ (.lit b) .bit
  | lam : Scoped n A → Has n (A::Γ) b B → Has n Γ (.lam A b) (.arr A B)
  | app : Has n Γ f (.arr A B) → Has n Γ x A → Has n Γ (.app f x) B
  | tabs : Has (n+1) (Γ.map (rename Nat.succ)) b B → Has n Γ (.tabs b) (.all B)
  | tapp : Has n Γ f (.all B) → Scoped n A → Has n Γ (.tapp f A) (inst A B)

def polyId := Tm.tabs (.lam (.var 0) (.var 0))

theorem universal : Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) :=
  .tabs (.lam (by change 0 < 1; decide) (.var rfl))

theorem specialized : Has 0 [] (.tapp polyId .bit) (.arr .bit .bit) :=
  Has.tapp universal trivial

theorem unbound {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T := by
  intro h
  cases h with
  | tapp _ scope => exact Nat.not_lt_zero _ scope

theorem arrowSpecialization : Has 0 [] (.tapp polyId (.arr .bit .bit)) (.arr (.arr .bit .bit) (.arr .bit .bit)) :=
  Has.tapp universal ⟨trivial, trivial⟩

end Poly
