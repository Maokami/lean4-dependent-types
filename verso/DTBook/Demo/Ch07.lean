import DTBook.Lang.DepMeta

namespace Dep.BadRefl

/-- Section 7.4: the ordinary typing rules plus reflexivity with independently chosen ends. -/
inductive HasBadRefl : List E → E → E → Prop where
  | var : Lookup Γ i A → HasBadRefl Γ (.var i) A
  | univ : HasBadRefl Γ (.univ l) (.univ (l+1))
  | bool : HasBadRefl Γ .bool (.univ 0)
  | lit : HasBadRefl Γ (.lit b) .bool
  | pi : HasBadRefl Γ A (.univ i) →
      HasBadRefl (A :: Γ) B (.univ j) →
      HasBadRefl Γ (.pi A B) (.univ (max i j))
  | lam : HasBadRefl Γ (.pi A B) (.univ i) →
      HasBadRefl (A :: Γ) b B →
      HasBadRefl Γ (.lam b) (.pi A B)
  | app : HasBadRefl Γ f (.pi A B) → HasBadRefl Γ a A →
      HasBadRefl Γ (.app f a) (inst B a)
  | ite : HasBadRefl Γ c .bool → HasBadRefl Γ t A →
      HasBadRefl Γ e A → HasBadRefl Γ (.ite c t e) A
  | elim : HasBadRefl (.bool :: Γ) P (.univ i) →
      HasBadRefl Γ c .bool →
      HasBadRefl Γ t (inst P (.lit true)) →
      HasBadRefl Γ e (inst P (.lit false)) →
      HasBadRefl Γ (.elim P c t e) (inst P c)
  | sigma : HasBadRefl Γ A (.univ i) →
      HasBadRefl (A :: Γ) B (.univ j) →
      HasBadRefl Γ (.sigma A B) (.univ (max i j))
  | pair : HasBadRefl Γ (.sigma A B) (.univ i) →
      HasBadRefl Γ a A → HasBadRefl Γ b (inst B a) →
      HasBadRefl Γ (.pair a b) (.sigma A B)
  | fst : HasBadRefl Γ p (.sigma A B) →
      HasBadRefl Γ (.fst p) A
  | snd : HasBadRefl Γ p (.sigma A B) →
      HasBadRefl Γ (.snd p) (inst B (.fst p))
  | id : HasBadRefl Γ A (.univ i) → HasBadRefl Γ a A →
      HasBadRefl Γ b A → HasBadRefl Γ (.id A a b) (.univ i)
  | refl : HasBadRefl Γ a A →
      HasBadRefl Γ (.refl a) (.id A a a)
  | reflDifferent : HasBadRefl Γ a A → HasBadRefl Γ b A →
      HasBadRefl Γ (.refl a) (.id A a b)
  | transport : HasBadRefl (A :: Γ) P (.univ j) →
      HasBadRefl Γ h (.id A a b) →
      HasBadRefl Γ r (inst P a) →
      HasBadRefl Γ (.transport P h r) (inst P b)
  | ann : HasBadRefl Γ A (.univ i) → HasBadRefl Γ t A →
      HasBadRefl Γ (.ann t A) A
  | conv : HasBadRefl Γ t A → Conv A B →
      HasBadRefl Γ B (.univ i) → HasBadRefl Γ t B
  | nat : HasBadRefl Γ .nat (.univ 0)
  | zero : HasBadRefl Γ .zero .nat
  | succ : HasBadRefl Γ n .nat → HasBadRefl Γ (.succ n) .nat
  | natrec : HasBadRefl (.nat :: Γ) P (.univ i) → HasBadRefl Γ z (inst P .zero) →
      HasBadRefl (P :: .nat :: Γ) s (stepTy P) → HasBadRefl Γ n .nat →
      HasBadRefl Γ (.natrec P z s n) (inst P n)
  | unit : HasBadRefl Γ .unit (.univ 0)
  | tt : HasBadRefl Γ .tt .unit
  | empty : HasBadRefl Γ .empty (.univ 0)
  | absurd : HasBadRefl Γ A (.univ i) → HasBadRefl Γ e .empty → HasBadRefl Γ (.absurd A e) A

theorem ofHas (h : Has Γ t A) : HasBadRefl Γ t A := by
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

-- The reduct of the counterexample has application at its head, so no value rule applies.
theorem stuck_not_value : ¬ Value (.app (.lit true) (.lit true)) := by
  intro h
  cases h

-- A step would require either a step of a literal or a lambda in function position.
theorem stuck_no_step : ¬ Step (.app (.lit true) (.lit true)) u := by
  intro h
  cases h with
  | appFun h => cases h
  | appArg _ h => cases h

end Dep.BadRefl
