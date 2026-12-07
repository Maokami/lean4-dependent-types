namespace Workbook

inductive Ty where
  | bit
  | arr (dom cod : Ty)
  deriving DecidableEq, Repr

inductive Tm where
  | var (i : Nat)
  | lit (b : Bool)
  | gate (c y n : Tm)
  | lam (A : Ty) (body : Tm)
  | app (f a : Tm)
  deriving DecidableEq, Repr

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .lit b => .lit b
  | .gate c y n => .gate (rename ρ c) (rename ρ y) (rename ρ n)
  | .lam A b => .lam A (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)

def liftSub (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i+1 => rename Nat.succ (σ i)

def subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .lit b => .lit b
  | .gate c y n => .gate (subst σ c) (subst σ y) (subst σ n)
  | .lam A b => .lam A (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)

def plug (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => .var i

theorem rename_id (t : Tm) : rename id t = t := by
  have lift : liftRen id = id := by funext i; cases i <;> rfl
  induction t <;> simp_all [rename]

theorem free_stays_free :
    subst (plug (.var 0)) (.lam .bit (.var 1)) = .lam .bit (.var 1) := rfl

theorem renameAcrossBinder : rename Nat.succ (.lam .bit (.app (.var 0) (.var 1))) = .lam .bit (.app (.var 0) (.var 2)) :=
  rfl

end Workbook
