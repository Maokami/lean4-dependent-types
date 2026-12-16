/-
Companion to Chapter 5 , Section 5.7. Owned by the chapter.

`HasBadApp` copies the typing judgment `Has` of the shared language, keeps every rule and adds
`appShortcut`, an application rule that forgets to substitute the argument into the result
type. `ofHas` shows that every correct derivation is also a derivation of the mistaken system.
The chapter derives a stuck call with it.
-/
import DTBook.Lang.DepMeta

namespace Dep

namespace BadApp

inductive HasBadApp : List E → E → E → Prop where
  | var : Lookup Γ i A → HasBadApp Γ (.var i) A
  | univ : HasBadApp Γ (.univ l) (.univ (l+1))
  | bool : HasBadApp Γ .bool (.univ 0)
  | lit : HasBadApp Γ (.lit b) .bool
  | pi : HasBadApp Γ A (.univ i) →
      HasBadApp (A :: Γ) B (.univ j) →
      HasBadApp Γ (.pi A B) (.univ (max i j))
  | lam : HasBadApp Γ (.pi A B) (.univ i) →
      HasBadApp (A :: Γ) b B →
      HasBadApp Γ (.lam b) (.pi A B)
  | app : HasBadApp Γ f (.pi A B) → HasBadApp Γ a A →
      HasBadApp Γ (.app f a) (inst B a)
  | appShortcut : HasBadApp Γ f (.pi A B) →
      HasBadApp Γ a A →
      HasBadApp Γ (.app f a) B
  | ite : HasBadApp Γ c .bool → HasBadApp Γ t A →
      HasBadApp Γ e A → HasBadApp Γ (.ite c t e) A
  | elim : HasBadApp (.bool :: Γ) P (.univ i) →
      HasBadApp Γ c .bool →
      HasBadApp Γ t (inst P (.lit true)) →
      HasBadApp Γ e (inst P (.lit false)) →
      HasBadApp Γ (.elim P c t e) (inst P c)
  | sigma : HasBadApp Γ A (.univ i) →
      HasBadApp (A :: Γ) B (.univ j) →
      HasBadApp Γ (.sigma A B) (.univ (max i j))
  | pair : HasBadApp Γ (.sigma A B) (.univ i) →
      HasBadApp Γ a A → HasBadApp Γ b (inst B a) →
      HasBadApp Γ (.pair a b) (.sigma A B)
  | fst : HasBadApp Γ p (.sigma A B) →
      HasBadApp Γ (.fst p) A
  | snd : HasBadApp Γ p (.sigma A B) →
      HasBadApp Γ (.snd p) (inst B (.fst p))
  | id : HasBadApp Γ A (.univ i) → HasBadApp Γ a A →
      HasBadApp Γ b A → HasBadApp Γ (.id A a b) (.univ i)
  | refl : HasBadApp Γ a A →
      HasBadApp Γ (.refl a) (.id A a a)
  | transport : HasBadApp (A :: Γ) P (.univ j) →
      HasBadApp Γ h (.id A a b) →
      HasBadApp Γ r (inst P a) →
      HasBadApp Γ (.transport P h r) (inst P b)
  | ann : HasBadApp Γ A (.univ i) → HasBadApp Γ t A →
      HasBadApp Γ (.ann t A) A
  | conv : HasBadApp Γ t A → Conv A B →
      HasBadApp Γ B (.univ i) → HasBadApp Γ t B
  | nat : HasBadApp Γ .nat (.univ 0)
  | zero : HasBadApp Γ .zero .nat
  | succ : HasBadApp Γ n .nat → HasBadApp Γ (.succ n) .nat
  | natrec : HasBadApp (.nat :: Γ) P (.univ i) → HasBadApp Γ z (inst P .zero) →
      HasBadApp (P :: .nat :: Γ) s (stepTy P) → HasBadApp Γ n .nat →
      HasBadApp Γ (.natrec P z s n) (inst P n)
  | unit : HasBadApp Γ .unit (.univ 0)
  | tt : HasBadApp Γ .tt .unit
  | empty : HasBadApp Γ .empty (.univ 0)
  | absurd : HasBadApp Γ A (.univ i) → HasBadApp Γ e .empty → HasBadApp Γ (.absurd A e) A

theorem ofHas (h : Has Γ t A) : HasBadApp Γ t A := by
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

end BadApp

/-! Section 5.9: the reversed context `[.bool, T (.var 0)]` is not well formed. -/

theorem Has.not_var_nil (h : Has [] (.var i) A) :
    False := by
  generalize hΓ : ([] : List E) = Γ at h
  generalize ht : E.var i = t at h
  induction h with
  | var hl => cases hΓ; cases hl
  | conv _ _ _ ih _ => exact ih hΓ ht
  | _ => cases ht

theorem Has.ite_cond (h : Has Γ (.ite c t e) A) :
    Has Γ c .bool := by
  generalize hx : E.ite c t e = x at h
  induction h with
  | ite hc _ _ => cases hx; exact hc
  | conv _ _ _ ih _ => exact ih hx
  | _ => cases hx

theorem reversed_not_wf : ¬ WF [.bool, T (.var 0)] := by
  intro h
  cases h with
  | cons hOld _ =>
    cases hOld with
    | cons _ hT => exact (Has.ite_cond hT).not_var_nil

end Dep
