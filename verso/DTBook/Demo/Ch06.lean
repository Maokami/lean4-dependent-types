/-
Companion to Chapter 6 , Section 6.4. Owned by the chapter.

`HasBadSnd` copies the typing judgment `Has` of the shared language, keeps every rule and adds
`sndAny`, a second projection rule that lets the caller choose the first component `b` whose
type instance `B[b/x]` the result gets, instead of the stored `fst p`. `ofHas` shows that every
correct derivation is also a derivation of the mistaken system. The chapter derives a stuck
call with it.
-/
import DTBook.Lang.DepMeta

namespace Dep

namespace BadSnd

inductive HasBadSnd : List E → E → E → Prop where
  | var : Lookup Γ i A → HasBadSnd Γ (.var i) A
  | univ : HasBadSnd Γ (.univ l) (.univ (l+1))
  | bool : HasBadSnd Γ .bool (.univ 0)
  | lit : HasBadSnd Γ (.lit b) .bool
  | pi : HasBadSnd Γ A (.univ i) →
      HasBadSnd (A :: Γ) B (.univ j) →
      HasBadSnd Γ (.pi A B) (.univ (max i j))
  | lam : HasBadSnd Γ (.pi A B) (.univ i) →
      HasBadSnd (A :: Γ) b B →
      HasBadSnd Γ (.lam b) (.pi A B)
  | app : HasBadSnd Γ f (.pi A B) → HasBadSnd Γ a A →
      HasBadSnd Γ (.app f a) (inst B a)
  | sndAny : HasBadSnd Γ p (.sigma A B) → HasBadSnd Γ b A →
      HasBadSnd Γ (.snd p) (inst B b)
  | ite : HasBadSnd Γ c .bool → HasBadSnd Γ t A →
      HasBadSnd Γ e A → HasBadSnd Γ (.ite c t e) A
  | elim : HasBadSnd (.bool :: Γ) P (.univ i) →
      HasBadSnd Γ c .bool →
      HasBadSnd Γ t (inst P (.lit true)) →
      HasBadSnd Γ e (inst P (.lit false)) →
      HasBadSnd Γ (.elim P c t e) (inst P c)
  | sigma : HasBadSnd Γ A (.univ i) →
      HasBadSnd (A :: Γ) B (.univ j) →
      HasBadSnd Γ (.sigma A B) (.univ (max i j))
  | pair : HasBadSnd Γ (.sigma A B) (.univ i) →
      HasBadSnd Γ a A → HasBadSnd Γ b (inst B a) →
      HasBadSnd Γ (.pair a b) (.sigma A B)
  | fst : HasBadSnd Γ p (.sigma A B) →
      HasBadSnd Γ (.fst p) A
  | snd : HasBadSnd Γ p (.sigma A B) →
      HasBadSnd Γ (.snd p) (inst B (.fst p))
  | id : HasBadSnd Γ A (.univ i) → HasBadSnd Γ a A →
      HasBadSnd Γ b A → HasBadSnd Γ (.id A a b) (.univ i)
  | refl : HasBadSnd Γ a A →
      HasBadSnd Γ (.refl a) (.id A a a)
  | transport : HasBadSnd (A :: Γ) P (.univ j) →
      HasBadSnd Γ h (.id A a b) →
      HasBadSnd Γ r (inst P a) →
      HasBadSnd Γ (.transport P h r) (inst P b)
  | ann : HasBadSnd Γ A (.univ i) → HasBadSnd Γ t A →
      HasBadSnd Γ (.ann t A) A
  | conv : HasBadSnd Γ t A → Conv A B →
      HasBadSnd Γ B (.univ i) → HasBadSnd Γ t B
  | nat : HasBadSnd Γ .nat (.univ 0)
  | zero : HasBadSnd Γ .zero .nat
  | succ : HasBadSnd Γ n .nat → HasBadSnd Γ (.succ n) .nat
  | natrec : HasBadSnd (.nat :: Γ) P (.univ i) → HasBadSnd Γ z (inst P .zero) →
      HasBadSnd (P :: .nat :: Γ) s (stepTy P) → HasBadSnd Γ n .nat →
      HasBadSnd Γ (.natrec P z s n) (inst P n)
  | unit : HasBadSnd Γ .unit (.univ 0)
  | tt : HasBadSnd Γ .tt .unit
  | empty : HasBadSnd Γ .empty (.univ 0)
  | absurd : HasBadSnd Γ A (.univ i) → HasBadSnd Γ e .empty → HasBadSnd Γ (.absurd A e) A

theorem ofHas (h : Has Γ t A) : HasBadSnd Γ t A := by
  induction h with
  | var hl => exact .var hl
  | univ => exact .univ
  | bool => exact .bool
  | lit => exact .lit
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | lam _ _ ihP ihb => exact .lam ihP ihb
  | app _ _ ihf iha => exact .app ihf iha
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | elim _ _ _ _ ihP ihc iht ihe =>
    exact .elim ihP ihc iht ihe
  | sigma _ _ ihA ihB => exact .sigma ihA ihB
  | pair _ _ _ ihS iha ihb => exact .pair ihS iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | id _ _ _ ihA iha ihb => exact .id ihA iha ihb
  | refl _ ih => exact .refl ih
  | transport _ _ _ ihP ihh ihr => exact .transport ihP ihh ihr
  | ann _ _ ihA iht => exact .ann ihA iht
  | conv _ hc _ iht ihB => exact .conv iht hc ihB
  | nat => exact .nat
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | natrec _ _ _ _ ihP ihz ihs ihn => exact .natrec ihP ihz ihs ihn
  | unit => exact .unit
  | tt => exact .tt
  | empty => exact .empty
  | absurd _ _ ihA ihe => exact .absurd ihA ihe

end BadSnd

end Dep
