/-
Shared running language of Part 1 (new edition). Owned by the lead author.

Chapters 1–3 display and explain these declarations; they live here so that both editions and
every chapter of Part 1 share one definition. Chapter 1 uses only literals and conditionals
(and defines its own three-rule step relation for them); Chapter 2 adds variables, abstraction,
application, simple types and call-by-value β; Chapter 3 adds finite executions and safety.
`let x = a in t` is the abbreviation `(λx. t) a` of Chapter 3, not a constructor. Chapter 4
translates this language into `Dep` (Theorem 4.4) in its own companion file.
-/
namespace Simple

/-- Simple types: `Bool` and arrows. -/
inductive Ty where
  | bool
  | arr (A B : Ty)
  deriving DecidableEq, Repr

/-- Terms. `#i` is a de Bruijn index counted outward from the innermost binder; `lam` binds one
variable and its abstraction carries no type annotation. -/
inductive Tm where
  | lit (b : Bool)
  | ite (c t e : Tm)
  | var (i : Nat)
  | lam (body : Tm)
  | app (f a : Tm)
  deriving DecidableEq, Repr

/-- A renaming passed under one binder: index `0` is the new bound variable. -/
def up (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def ren (ρ : Nat → Nat) : Tm → Tm
  | .lit b => .lit b
  | .ite c t e => .ite (ren ρ c) (ren ρ t) (ren ρ e)
  | .var i => .var (ρ i)
  | .lam b => .lam (ren (up ρ) b)
  | .app f a => .app (ren ρ f) (ren ρ a)

/-- A simultaneous substitution passed under one binder (Definition 2.1): `0 ↦ #0` and
`i+1 ↦ ren succ (σ i)`. -/
def lift (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i+1 => ren Nat.succ (σ i)

def sub (σ : Nat → Tm) : Tm → Tm
  | .lit b => .lit b
  | .ite c t e => .ite (sub σ c) (sub σ t) (sub σ e)
  | .var i => σ i
  | .lam b => .lam (sub (lift σ) b)
  | .app f a => .app (sub σ f) (sub σ a)

/-- The substitution that replaces `#0` by `a` and lowers every other index. -/
def single (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => .var i

/-- `inst t a` is `t[a/x]`: the bound variable of the body `t` replaced by `a`. -/
def inst (t a : Tm) : Tm := sub (single a) t

/-- `Lookup Γ i A`: position `i` of the context `Γ` (newest assumption first) holds `A`. -/
inductive Lookup : List Ty → Nat → Ty → Prop where
  | here : Lookup (A :: Γ) 0 A
  | there : Lookup Γ i A → Lookup (B :: Γ) (i+1) A

/-- Simple typing (Definition 2.2). -/
inductive HasType : List Ty → Tm → Ty → Prop where
  | lit : HasType Γ (.lit b) .bool
  | ite : HasType Γ c .bool → HasType Γ t A → HasType Γ e A → HasType Γ (.ite c t e) A
  | var : Lookup Γ i A → HasType Γ (.var i) A
  | lam : HasType (A :: Γ) b B → HasType Γ (.lam b) (.arr A B)
  | app : HasType Γ f (.arr A B) → HasType Γ a A → HasType Γ (.app f a) B

/-- Values of call-by-value execution: literals and abstractions, whatever their body. -/
inductive Value : Tm → Prop where
  | lit : Value (.lit b)
  | lam : Value (.lam b)

/-- One step of call-by-value execution: the condition first, then the function, then the
argument, and β only on a value. It never enters an unselected branch or a body. -/
inductive Step : Tm → Tm → Prop where
  | iteCond : Step c c' → Step (.ite c t e) (.ite c' t e)
  | iteTrue : Step (.ite (.lit true) t e) t
  | iteFalse : Step (.ite (.lit false) t e) e
  | appFun : Step f f' → Step (.app f a) (.app f' a)
  | appArg : Value f → Step a a' → Step (.app f a) (.app f a')
  | beta : Value v → Step (.app (.lam b) v) (inst b v)

/-- Finite executions: the reflexive–transitive closure of `Step` (Chapter 3). -/
inductive Steps : Tm → Tm → Prop where
  | refl : Steps a a
  | head : Step a b → Steps b c → Steps a c

/-! ## Running examples of Chapters 1–3 -/

/-- The input line `m = if false then false else true`. -/
def m : Tm := .ite (.lit false) (.lit false) (.lit true)

/-- `flip = λx. if x then false else true`. -/
def flipBit : Tm := .lam (.ite (.var 0) (.lit false) (.lit true))

theorem m_typed : HasType Γ m .bool := .ite .lit .lit .lit

theorem flipBit_typed : HasType Γ flipBit (.arr .bool .bool) :=
  .lam (.ite (.var .here) .lit .lit)

end Simple
