namespace Core

inductive E where
  | var (i : Nat)
  | univ (level : Nat)
  | name (key : Nat)
  | pi (dom cod : E)
  | lam (body : E)
  | app (f a : E)
  deriving DecidableEq, Repr

def ren (ρ : Nat → Nat) : E → E
  | .var i => .var (ρ i)
  | .univ i => .univ i
  | .name k => .name k
  | .pi A B => .pi (ren ρ A) (ren (fun | 0 => 0 | i+1 => ρ i + 1) B)
  | .lam b => .lam (ren (fun | 0 => 0 | i+1 => ρ i + 1) b)
  | .app f a => .app (ren ρ f) (ren ρ a)

def lift (σ : Nat → E) : Nat → E
  | 0 => .var 0
  | i+1 => ren Nat.succ (σ i)

def sub (σ : Nat → E) : E → E
  | .var i => σ i
  | .name k => .name k
  | .univ i => .univ i
  | .pi A B => .pi (sub σ A) (sub (lift σ) B)
  | .lam b => .lam (sub (lift σ) b)
  | .app f a => .app (sub σ f) (sub σ a)

def instantiate (B a : E) := sub (fun | 0 => a | i+1 => .var i) B

def lookup : List E → Nat → Option E
  | [], _ => none
  | A :: _, 0 => some (ren Nat.succ A)
  | _ :: Γ, i+1 => (lookup Γ i).map (ren Nat.succ)

-- R is a path from a type to a reduct. Chapter 17 supplies its rules.
abbrev Join (R : E → E → Prop) (a b : E) := ∃ w, R a w ∧ R b w

inductive Has (R : E → E → Prop) : List E → E → E → Prop where
  | var : lookup Γ i = some A → Has R Γ (.var i) A
  | sort : Has R Γ (.univ i) (.univ (i+1))
  | alias : Has R Γ (.name 0) (.univ 1)
  | pi : Has R Γ A (.univ i) → Has R (A :: Γ) B (.univ j) →
      Has R Γ (.pi A B) (.univ (max i j))
  | lam : Has R Γ A (.univ i) → Has R (A :: Γ) b B → Has R Γ (.lam b) (.pi A B)
  | app : Has R Γ f (.pi A B) → Has R Γ a A → Has R Γ (.app f a) (instantiate B a)
  | conv : Has R Γ t A → Join R A B → Has R Γ t B

inductive WF (R : E → E → Prop) : List E → Prop where
  | nil : WF R []
  | cons : WF R Γ → Has R Γ A (.univ i) → WF R (A :: Γ)

theorem sampleCtx : WF Eq [.var 0, .univ 0] := by
  skip

theorem identityFamily : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := by
  skip

theorem identityTerm : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := by
  skip

theorem dependentApp (f : Has R Γ fn (.pi A (.var 0))) (a : Has R Γ arg A) :
    Has R Γ (.app fn arg) arg := by
  skip

theorem captureBoundary : instantiate (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := by
  skip

-- 확인 문제 · 중첩 바인더 아래로 자유 변수 4를 대입하면 그 인덱스가 그대로인가?
theorem nestedIndex : instantiate (.pi (.univ 0) (.var 1)) (.var 4) = .pi (.univ 0) (.var 5) := by
  skip

end Core
