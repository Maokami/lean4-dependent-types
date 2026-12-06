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

def liftRen (ρ : Nat → Nat) : Nat → Nat := by
  skip

def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .lit b => .lit b
  | .gate c y n => .gate (rename ρ c) (rename ρ y) (rename ρ n)
  | .lam A b => .lam A (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)

def liftSub (σ : Nat → Tm) : Nat → Tm := by
  skip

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
  skip

theorem free_stays_free :
    subst (plug (.var 0)) (.lam .bit (.var 1)) = .lam .bit (.var 1) := by
  skip

-- 확인 문제 · rename Nat.succ가 람다 본문의 인덱스 0과 1을 각각 어디로 보내는가?
theorem renameAcrossBinder : rename Nat.succ (.lam .bit (.app (.var 0) (.var 1))) = .lam .bit (.app (.var 0) (.var 2)) := by
  skip

end Workbook
