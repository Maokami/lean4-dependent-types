/-
Shared running language of Parts 2–3 (new edition). Owned by the lead author.

Chapter 4 shows the whole grammar at once and introduces the judgments; each later chapter
explains the rules of its own constructors: Chapter 5 the dependent product and the dependent
eliminator of `Bool`, Chapter 6 dependent pairs, Chapter 7 the identity type and transport,
Chapter 8 annotations. Chapters display the rules they teach; the declarations live here so
that both editions and every chapter share one definition. A chapter that needs a different
rule asks the lead author (docs/writing-plan.ko.md).
-/
namespace Dep

/-- Terms and types in one grammar. `#i` is a de Bruijn index; `pi`, `lam` and the motive of
`elim`, the second component of `sigma` and the family of `transport` bind one variable. -/
inductive E where
  | var (i : Nat)
  | univ (level : Nat)
  | bool
  | lit (b : Bool)
  | pi (dom cod : E)
  | lam (body : E)
  | app (f a : E)
  | ite (c t e : E)
  | elim (motive c t e : E)
  | sigma (fst snd : E)
  | pair (a b : E)
  | fst (p : E)
  | snd (p : E)
  | id (A a b : E)
  | refl (a : E)
  | transport (family h r : E)
  | ann (t A : E)
  deriving DecidableEq, Repr

/-- A renaming passed under one binder: index `0` is the new bound variable. -/
def up (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def ren (ρ : Nat → Nat) : E → E
  | .var i => .var (ρ i)
  | .univ l => .univ l
  | .bool => .bool
  | .lit b => .lit b
  | .pi A B => .pi (ren ρ A) (ren (up ρ) B)
  | .lam b => .lam (ren (up ρ) b)
  | .app f a => .app (ren ρ f) (ren ρ a)
  | .ite c t e => .ite (ren ρ c) (ren ρ t) (ren ρ e)
  | .elim P c t e => .elim (ren (up ρ) P) (ren ρ c) (ren ρ t) (ren ρ e)
  | .sigma A B => .sigma (ren ρ A) (ren (up ρ) B)
  | .pair a b => .pair (ren ρ a) (ren ρ b)
  | .fst p => .fst (ren ρ p)
  | .snd p => .snd (ren ρ p)
  | .id A a b => .id (ren ρ A) (ren ρ a) (ren ρ b)
  | .refl a => .refl (ren ρ a)
  | .transport P h r => .transport (ren (up ρ) P) (ren ρ h) (ren ρ r)
  | .ann t A => .ann (ren ρ t) (ren ρ A)

/-- A substitution passed under one binder. -/
def lift (σ : Nat → E) : Nat → E
  | 0 => .var 0
  | i+1 => ren Nat.succ (σ i)

def sub (σ : Nat → E) : E → E
  | .var i => σ i
  | .univ l => .univ l
  | .bool => .bool
  | .lit b => .lit b
  | .pi A B => .pi (sub σ A) (sub (lift σ) B)
  | .lam b => .lam (sub (lift σ) b)
  | .app f a => .app (sub σ f) (sub σ a)
  | .ite c t e => .ite (sub σ c) (sub σ t) (sub σ e)
  | .elim P c t e => .elim (sub (lift σ) P) (sub σ c) (sub σ t) (sub σ e)
  | .sigma A B => .sigma (sub σ A) (sub (lift σ) B)
  | .pair a b => .pair (sub σ a) (sub σ b)
  | .fst p => .fst (sub σ p)
  | .snd p => .snd (sub σ p)
  | .id A a b => .id (sub σ A) (sub σ a) (sub σ b)
  | .refl a => .refl (sub σ a)
  | .transport P h r => .transport (sub (lift σ) P) (sub σ h) (sub σ r)
  | .ann t A => .ann (sub σ t) (sub σ A)

/-- The substitution that replaces `#0` by `a` and lowers every other index. -/
def single (a : E) : Nat → E
  | 0 => a
  | i+1 => .var i

/-- `inst B a` is `B[a/x]`: the bound variable of `B` replaced by `a`. -/
def inst (B a : E) : E := sub (single a) B

/-- The non-dependent arrow `A → B`: a product whose codomain ignores the new variable. -/
def arr (A B : E) : E := .pi A (ren Nat.succ B)

/-- `Lookup Γ i A`: position `i` of `Γ` holds a type that reads as `A` in the whole of `Γ`. -/
inductive Lookup : List E → Nat → E → Prop where
  | here : Lookup (A :: Γ) 0 (ren Nat.succ A)
  | there : Lookup Γ i A → Lookup (B :: Γ) (i+1) (ren Nat.succ A)

/-- Conversion: the least congruence and equivalence that contains the computation rules. -/
inductive Conv : E → E → Prop where
  | refl : Conv a a
  | symm : Conv a b → Conv b a
  | trans : Conv a b → Conv b c → Conv a c
  | beta : Conv (.app (.lam b) a) (inst b a)
  | iteTrue : Conv (.ite (.lit true) t e) t
  | iteFalse : Conv (.ite (.lit false) t e) e
  | elimTrue : Conv (.elim P (.lit true) t e) t
  | elimFalse : Conv (.elim P (.lit false) t e) e
  | fstPair : Conv (.fst (.pair a b)) a
  | sndPair : Conv (.snd (.pair a b)) b
  | transportRefl : Conv (.transport P (.refl a) r) r
  | annErase : Conv (.ann t A) t
  | pi : Conv A A' → Conv B B' → Conv (.pi A B) (.pi A' B')
  | lam : Conv b b' → Conv (.lam b) (.lam b')
  | app : Conv f f' → Conv a a' → Conv (.app f a) (.app f' a')
  | ite : Conv c c' → Conv t t' → Conv e e' → Conv (.ite c t e) (.ite c' t' e')
  | elim : Conv P P' → Conv c c' → Conv t t' → Conv e e' →
      Conv (.elim P c t e) (.elim P' c' t' e')
  | sigma : Conv A A' → Conv B B' → Conv (.sigma A B) (.sigma A' B')
  | pair : Conv a a' → Conv b b' → Conv (.pair a b) (.pair a' b')
  | fst : Conv p p' → Conv (.fst p) (.fst p')
  | snd : Conv p p' → Conv (.snd p) (.snd p')
  | id : Conv A A' → Conv a a' → Conv b b' → Conv (.id A a b) (.id A' a' b')
  | reflCong : Conv a a' → Conv (.refl a) (.refl a')
  | transport : Conv P P' → Conv h h' → Conv r r' →
      Conv (.transport P h r) (.transport P' h' r')
  | ann : Conv t t' → Conv A A' → Conv (.ann t A) (.ann t' A')

/-- Typing. The judgment does not inspect the context; `WF` below says when a context is
well formed, and the book states its theorems for well-formed contexts. -/
inductive Has : List E → E → E → Prop where
  | var : Lookup Γ i A → Has Γ (.var i) A
  | univ : Has Γ (.univ l) (.univ (l+1))
  | bool : Has Γ .bool (.univ 0)
  | lit : Has Γ (.lit b) .bool
  | pi : Has Γ A (.univ i) → Has (A :: Γ) B (.univ j) → Has Γ (.pi A B) (.univ (max i j))
  | lam : Has Γ (.pi A B) (.univ i) → Has (A :: Γ) b B → Has Γ (.lam b) (.pi A B)
  | app : Has Γ f (.pi A B) → Has Γ a A → Has Γ (.app f a) (inst B a)
  | ite : Has Γ c .bool → Has Γ t A → Has Γ e A → Has Γ (.ite c t e) A
  | elim : Has (.bool :: Γ) P (.univ i) → Has Γ c .bool →
      Has Γ t (inst P (.lit true)) → Has Γ e (inst P (.lit false)) →
      Has Γ (.elim P c t e) (inst P c)
  | sigma : Has Γ A (.univ i) → Has (A :: Γ) B (.univ j) → Has Γ (.sigma A B) (.univ (max i j))
  | pair : Has Γ (.sigma A B) (.univ i) → Has Γ a A → Has Γ b (inst B a) →
      Has Γ (.pair a b) (.sigma A B)
  | fst : Has Γ p (.sigma A B) → Has Γ (.fst p) A
  | snd : Has Γ p (.sigma A B) → Has Γ (.snd p) (inst B (.fst p))
  | id : Has Γ A (.univ i) → Has Γ a A → Has Γ b A → Has Γ (.id A a b) (.univ i)
  | refl : Has Γ a A → Has Γ (.refl a) (.id A a a)
  | transport : Has (A :: Γ) P (.univ j) → Has Γ h (.id A a b) → Has Γ r (inst P a) →
      Has Γ (.transport P h r) (inst P b)
  | ann : Has Γ A (.univ i) → Has Γ t A → Has Γ (.ann t A) A
  | conv : Has Γ t A → Conv A B → Has Γ B (.univ i) → Has Γ t B

/-- Well-formed contexts: each type is a type in the context of the older assumptions. -/
inductive WF : List E → Prop where
  | nil : WF []
  | cons : WF Γ → Has Γ A (.univ i) → WF (A :: Γ)

/-- Values of the call-by-value execution: literals, abstractions, type formers, pairs of
values and reflexivity proofs of values. Type expressions are values so that a function applied
to a type argument, such as `(λX. true) Bool`, can take its β step; with literals and
abstractions alone that closed, well-typed term would be stuck. -/
inductive Value : E → Prop where
  | lit : Value (.lit b)
  | lam : Value (.lam b)
  | univ : Value (.univ l)
  | bool : Value .bool
  | pi : Value (.pi A B)
  | sigma : Value (.sigma A B)
  | id : Value (.id A a b)
  | pair : Value a → Value b → Value (.pair a b)
  | refl : Value a → Value (.refl a)

/-- One step of call-by-value execution. It never enters a motive, a family, an unselected
branch or a type; pairs compute left to right, and an annotation is erased. -/
inductive Step : E → E → Prop where
  | appFun : Step f f' → Step (.app f a) (.app f' a)
  | appArg : Value f → Step a a' → Step (.app f a) (.app f a')
  | beta : Value v → Step (.app (.lam b) v) (inst b v)
  | iteCond : Step c c' → Step (.ite c t e) (.ite c' t e)
  | iteTrue : Step (.ite (.lit true) t e) t
  | iteFalse : Step (.ite (.lit false) t e) e
  | elimCond : Step c c' → Step (.elim P c t e) (.elim P c' t e)
  | elimTrue : Step (.elim P (.lit true) t e) t
  | elimFalse : Step (.elim P (.lit false) t e) e
  | pairL : Step a a' → Step (.pair a b) (.pair a' b)
  | pairR : Value a → Step b b' → Step (.pair a b) (.pair a b')
  | fstArg : Step p p' → Step (.fst p) (.fst p')
  | fstPair : Value a → Value b → Step (.fst (.pair a b)) a
  | sndArg : Step p p' → Step (.snd p) (.snd p')
  | sndPair : Value a → Value b → Step (.snd (.pair a b)) b
  | reflArg : Step a a' → Step (.refl a) (.refl a')
  | transportProof : Step h h' → Step (.transport P h r) (.transport P h' r)
  | transportArg : Value h → Step r r' → Step (.transport P h r) (.transport P h r')
  | transportRefl : Value a → Value r → Step (.transport P (.refl a) r) r
  | annErase : Step (.ann t A) t

/-- Finite executions. -/
inductive Steps : E → E → Prop where
  | refl : Steps a a
  | head : Step a b → Steps b c → Steps a c

/-! ## Running examples of Chapters 1–4, as expressions of this grammar -/

/-- The input line of Chapter 1: `if false then false else true`. -/
def m : E := .ite (.lit false) (.lit false) (.lit true)

/-- `flip = λx. if x then false else true` (Chapter 2). -/
def flipBit : E := .lam (.ite (.var 0) (.lit false) (.lit true))

/-- `T(b) = if b then Bool else (Bool → Bool)` (Chapter 4). -/
def T (b : E) : E := .ite b .bool (arr .bool .bool)

/-- `Packet = Σb:Bool. T(b)`: a mode stored with a reply of that mode (Chapter 6). -/
def Packet : E := .sigma .bool (T (.var 0))

/-! ## Facts from Chapter 4 that Chapter 5 uses -/

theorem arr_bool_bool : arr .bool .bool = .pi .bool .bool := rfl

/-- `Bool → Bool` is a type in every context. -/
theorem arr_bool_typed : Has Γ (arr .bool .bool) (.univ 0) :=
  Has.pi (i := 0) (j := 0) .bool .bool

/-- `⊢ flip : Bool → Bool` in every context. -/
theorem flipBit_typed : Has Γ flipBit (arr .bool .bool) :=
  .lam arr_bool_typed (.ite (.var .here) .lit .lit)

/-- Theorem 4.3, formation: if `b : Bool` then `T(b) : U₀`. -/
theorem T_typed (h : Has Γ b .bool) : Has Γ (T b) (.univ 0) :=
  .ite h .bool arr_bool_typed

/-- Theorem 4.3, computation: `T(true) ≡ Bool` and `T(false) ≡ Bool → Bool`. -/
theorem T_true : Conv (T (.lit true)) .bool := .iteTrue
theorem T_false : Conv (T (.lit false)) (arr .bool .bool) := .iteFalse

/-- The input line computes to `true`, also inside a type: `T(m) ≡ T(true)`. -/
theorem m_conv : Conv m (.lit true) := .iteFalse
theorem T_m : Conv (T m) (T (.lit true)) := .ite m_conv .refl .refl

theorem m_typed : Has Γ m .bool := .ite .lit .lit .lit

/-- `Packet` is a type in every context. -/
theorem Packet_typed : Has Γ Packet (.univ 0) :=
  Has.sigma (i := 0) (j := 0) .bool (T_typed (.var .here))

end Dep
