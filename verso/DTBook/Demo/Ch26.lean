/-
Companion to Chapter 5 (pilot, tooling slot 22), Section 5.7. Owned by the chapter.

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
  | conv : HasBadApp Γ t A → Conv A B →
      HasBadApp Γ B (.univ i) → HasBadApp Γ t B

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
  | conv _ hc _ iht ihB => exact .conv iht hc ihB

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
