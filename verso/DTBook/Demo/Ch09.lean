import DTBook.Demo.Ch08

namespace Dep.Check

/-! ## Taking a response apart -/

@[simp] theorem bind_eq_ok {r : Result α} {f : α → Result β} {b : β} :
    (r >>= f) = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r <;> simp [bind, Result.bind]

@[simp] theorem Result.bind_eq_ok {r : Result α} {f : α → Result β} {b : β} :
    r.bind f = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r <;> simp [Result.bind]

@[simp] theorem pure_eq_ok {a b : α} : (pure a : Result α) = .ok b ↔ a = b := by
  constructor
  · intro h
    injection h
  · intro h
    rw [h]
    rfl

theorem lookup_sound {Γ : List E} {i : Nat} {A : E} (h : lookup Γ i = .ok A) :
    Lookup Γ i A := by
  induction Γ generalizing i A with
  | nil => cases h
  | cons B Γ ih =>
    cases i with
    | zero =>
      simp only [lookup] at h
      injection h with h
      subst h
      exact .here
    | succ i =>
      simp only [lookup, Result.bind_eq_ok] at h
      obtain ⟨C, hC, h⟩ := h
      injection h with h
      subst h
      exact .there (ih hC)

/-! ## The core functions, by induction on the budget -/

/-- Soundness of the three core functions at one budget, in the shape that induction on the
budget needs: synthesis gives a derivation, checking gives a classified target and a
derivation, classification gives a derivation into the universe it reports. -/
def CoreSound (n : Nat) : Prop :=
  (∀ {Γ t A}, inferCore n Γ t = .ok A → Has Γ t A) ∧
  (∀ {Γ t A}, checkCore n Γ t A = .ok () → (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A) ∧
  (∀ {Γ A i}, classify n Γ A = .ok i → Has Γ A (.univ i))

theorem core_sound (n : Nat) : CoreSound n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h
  | succ n ih =>
    obtain ⟨ihInfer, ihCheck, ihClassify⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · -- synthesis
      intro Γ t A h
      cases t with
      | var i =>
        exact .var (lookup_sound h)
      | univ l =>
        injection h with h
        subst h
        exact .univ
      | bool =>
        injection h with h
        subst h
        exact .bool
      | lit b =>
        injection h with h
        subst h
        exact .lit
      | pi D C =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hD, j, hC, rfl⟩ := h
        exact .pi (ihClassify hD) (ihClassify hC)
      | sigma D C =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hD, j, hC, rfl⟩ := h
        exact .sigma (ihClassify hD) (ihClassify hC)
      | ann t T =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨⟨⟩, ht, rfl⟩ := h
        obtain ⟨⟨i, hT⟩, ht⟩ := ihCheck ht
        exact .ann hT ht
      | app f a =>
        simp only [inferCore, bind_eq_ok] at h
        obtain ⟨F, hf, ⟨head, hF⟩, -, h⟩ := h
        simp only at h
        split at h
        · rename_i D C
          simp only [bind_eq_ok, pure_eq_ok] at h
          obtain ⟨i, hhead, ⟨⟩, ha, rfl⟩ := h
          have hf' : Has Γ f (.pi D C) := .conv (ihInfer hf) hF (ihClassify hhead)
          exact .app hf' (ihCheck ha).2
        · cases h
      | ite c t e =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨⟨⟩, hc, B, ht, ⟨⟩, he, rfl⟩ := h
        exact .ite (ihCheck hc).2 (ihInfer ht) (ihCheck he).2
      | elim P c t e =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨⟨⟩, hc, i, hP, ⟨⟩, ht, ⟨⟩, he, rfl⟩ := h
        exact .elim (ihClassify hP) (ihCheck hc).2 (ihCheck ht).2 (ihCheck he).2
      | fst p =>
        simp only [inferCore, bind_eq_ok] at h
        obtain ⟨S, hp, ⟨head, hS⟩, -, h⟩ := h
        simp only at h
        split at h
        · rename_i D C
          simp only [bind_eq_ok, pure_eq_ok] at h
          obtain ⟨i, hhead, rfl⟩ := h
          exact .fst (.conv (ihInfer hp) hS (ihClassify hhead))
        · cases h
      | snd p =>
        simp only [inferCore, bind_eq_ok] at h
        obtain ⟨S, hp, ⟨head, hS⟩, -, h⟩ := h
        simp only at h
        split at h
        · rename_i D C
          simp only [bind_eq_ok, pure_eq_ok] at h
          obtain ⟨i, hhead, rfl⟩ := h
          exact .snd (.conv (ihInfer hp) hS (ihClassify hhead))
        · cases h
      | id T a b =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hT, ⟨⟩, ha, ⟨⟩, hb, rfl⟩ := h
        exact .id (ihClassify hT) (ihCheck ha).2 (ihCheck hb).2
      | transport P q r =>
        simp only [inferCore, bind_eq_ok] at h
        obtain ⟨I, hq, ⟨head, hI⟩, -, h⟩ := h
        simp only at h
        split at h
        · rename_i T a b
          simp only [bind_eq_ok, pure_eq_ok] at h
          obtain ⟨i, hhead, j, hP, ⟨⟩, hr, rfl⟩ := h
          exact .transport (ihClassify hP) (.conv (ihInfer hq) hI (ihClassify hhead))
            (ihCheck hr).2
        · cases h
      | nat => injection h with h; subst h; exact .nat
      | zero => injection h with h; subst h; exact .zero
      | unit => injection h with h; subst h; exact .unit
      | tt => injection h with h; subst h; exact .tt
      | empty => injection h with h; subst h; exact .empty
      | succ k =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨⟨⟩, hk, rfl⟩ := h
        exact .succ (ihCheck hk).2
      | natrec P z s k =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨⟨⟩, hk, i, hP, ⟨⟩, hz, ⟨⟩, hs, rfl⟩ := h
        exact .natrec (ihClassify hP) (ihCheck hz).2 (ihCheck hs).2 (ihCheck hk).2
      | absurd T e =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hT, ⟨⟩, he, rfl⟩ := h
        exact .absurd (ihClassify hT) (ihCheck he).2
      | lam b => cases h
      | pair a b => cases h
      | refl a => cases h
    · -- checking
      intro Γ t A h
      simp only [checkCore, bind_eq_ok] at h
      obtain ⟨k, hA, h⟩ := h
      have hA := ihClassify hA
      refine ⟨⟨k, hA⟩, ?_⟩
      split at h
      · -- λ
        simp only [bind_eq_ok] at h
        obtain ⟨⟨head, hhead⟩, -, h⟩ := h
        simp only at h
        split at h
        · rename_i D C
          simp only [bind_eq_ok] at h
          obtain ⟨i, hP, hb⟩ := h
          exact .conv (.lam (ihClassify hP) (ihCheck hb).2) (.symm hhead) hA
        · cases h
      · -- pair
        simp only [bind_eq_ok] at h
        obtain ⟨⟨head, hhead⟩, -, h⟩ := h
        simp only at h
        split at h
        · rename_i D C
          simp only [bind_eq_ok] at h
          obtain ⟨i, hS, ⟨⟩, ha, hb⟩ := h
          exact .conv (.pair (ihClassify hS) (ihCheck ha).2 (ihCheck hb).2) (.symm hhead) hA
        · cases h
      · -- reflexivity
        simp only [bind_eq_ok] at h
        obtain ⟨⟨head, hhead⟩, -, h⟩ := h
        simp only at h
        split at h
        · rename_i T l r
          simp only [bind_eq_ok] at h
          obtain ⟨i, hI, ⟨⟩, ha, cl, hl, cr, hr, -⟩ := h
          have ends : Conv (.id T _ _) (.id T l r) :=
            .id .refl (compare_sound hl) (compare_sound hr)
          exact .conv (.conv (.refl (ihCheck ha).2) ends (ihClassify hI)) (.symm hhead) hA
        · cases h
      · -- conditional
        simp only [bind_eq_ok] at h
        obtain ⟨⟨⟩, hc, ⟨⟩, ht, he⟩ := h
        exact .ite (ihCheck hc).2 (ihCheck ht).2 (ihCheck he).2
      · -- the direction switch
        simp only [bind_eq_ok] at h
        obtain ⟨B, ht, c, hc, -⟩ := h
        exact .conv (ihInfer ht) (compare_sound hc) hA
    · -- classification
      intro Γ A i h
      simp only [classify, bind_eq_ok] at h
      obtain ⟨U, hU, ⟨head, hhead⟩, -, h⟩ := h
      simp only at h
      split at h
      · rename_i l
        simp only [pure_eq_ok] at h
        subst h
        exact .conv (ihInfer hU) hhead .univ
      · cases h

/-! ## Contexts and the two public functions -/

theorem context_sound {n : Nat} {Γ : List E} (h : context n Γ = .ok ()) : WF Γ := by
  induction n generalizing Γ with
  | zero => cases h
  | succ n ih =>
    cases Γ with
    | nil => exact .nil
    | cons A Γ =>
      simp only [context, bind_eq_ok] at h
      obtain ⟨⟨⟩, hΓ, i, hA, -⟩ := h
      exact .cons (ih hΓ) ((core_sound n).2.2 hA)

/-- Theorem 9.1 (soundness of synthesis). -/
theorem infer_sound {fuel : Nat} {Γ : List E} {t A : E} (h : infer fuel Γ t = .ok A) :
    WF Γ ∧ Has Γ t A := by
  simp only [infer, bind_eq_ok] at h
  obtain ⟨⟨⟩, hΓ, ht⟩ := h
  exact ⟨context_sound hΓ, (core_sound fuel).1 ht⟩

/-- Theorem 9.2 (soundness of checking). -/
theorem check_sound {fuel : Nat} {Γ : List E} {t A : E} (h : check fuel Γ t A = .ok ()) :
    WF Γ ∧ (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A := by
  simp only [check, bind_eq_ok] at h
  obtain ⟨⟨⟩, hΓ, ht⟩ := h
  exact ⟨context_sound hΓ, (core_sound fuel).2.1 ht⟩

/-! ## The synthesized type is a type -/

/-- In a well-formed context the type stored at a position is a type there. -/
theorem Lookup.typed {Γ : List E} {i : Nat} {A : E} (hΓ : WF Γ) (h : Lookup Γ i A) :
    ∃ j, Has Γ A (.univ j) := by
  induction h with
  | here =>
    cases hΓ with
    | cons _ hA => exact ⟨_, hA.weaken⟩
  | there _ ih =>
    cases hΓ with
    | cons hΓ _ =>
      obtain ⟨j, hA⟩ := ih hΓ
      exact ⟨j, hA.weaken⟩

/-- A product or a Σ-type that the checker classified has a classified domain and codomain:
the classification ran the formation case, with a smaller budget, on both parts. -/
theorem classify_binder {n : Nat} {Γ : List E} {D C : E} {i : Nat}
    (hb : classify n Γ (.pi D C) = .ok i ∨ classify n Γ (.sigma D C) = .ok i) :
    (∃ k, Has Γ D (.univ k)) ∧ ∃ j, Has (D :: Γ) C (.univ j) := by
  cases n with
  | zero => rcases hb with hb | hb <;> cases hb
  | succ n =>
    rcases hb with hb | hb <;>
    · simp only [classify, bind_eq_ok] at hb
      obtain ⟨U, hU, -, -, -⟩ := hb
      cases n with
      | zero => cases hU
      | succ n =>
        simp only [inferCore, bind_eq_ok, pure_eq_ok] at hU
        obtain ⟨k, hD, j, hC, -⟩ := hU
        exact ⟨⟨k, (core_sound n).2.2 hD⟩, ⟨j, (core_sound n).2.2 hC⟩⟩

/-- An identity type that the checker classified has endpoints in its carrier. -/
theorem classify_identity {n : Nat} {Γ : List E} {T a b : E} {i : Nat}
    (h : classify n Γ (.id T a b) = .ok i) : Has Γ b T := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [classify, bind_eq_ok] at h
    obtain ⟨U, hU, -, -, -⟩ := h
    cases n with
    | zero => cases hU
    | succ n =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at hU
      obtain ⟨_, _, ⟨⟩, _, ⟨⟩, hb, -⟩ := hU
      exact ((core_sound n).2.1 hb).2

/-- The type returned by synthesis in a well-formed context is a type. -/
theorem inferCore_typed {n : Nat} {Γ : List E} {t A : E} (hΓ : WF Γ)
    (h : inferCore n Γ t = .ok A) : ∃ i, Has Γ A (.univ i) := by
  induction n generalizing t A with
  | zero => cases h
  | succ n ih =>
    cases t with
    | var i => exact Lookup.typed hΓ (lookup_sound h)
    | univ l => injection h with h; subst h; exact ⟨_, .univ⟩
    | bool => injection h with h; subst h; exact ⟨_, .univ⟩
    | lit b => injection h with h; subst h; exact ⟨_, .bool⟩
    | pi D C | sigma D C =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨_, _, _, _, rfl⟩ := h
      exact ⟨_, .univ⟩
    | ann t T =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨⟨⟩, ht, rfl⟩ := h
      exact ((core_sound n).2.1 ht).1
    | app f a =>
      simp only [inferCore, bind_eq_ok] at h
      obtain ⟨F, -, ⟨head, _⟩, -, h⟩ := h
      simp only at h
      split at h
      · rename_i D C
        simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hhead, ⟨⟩, ha, rfl⟩ := h
        obtain ⟨-, j, hC⟩ := classify_binder (.inl hhead)
        exact ⟨j, ((core_sound n).2.1 ha).2.inst_type hC⟩
      · cases h
    | ite c t e =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨⟨⟩, -, B, ht, ⟨⟩, -, rfl⟩ := h
      exact ih ht
    | elim P c t e =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨⟨⟩, hc, i, hP, -, -, -, -, rfl⟩ := h
      exact ⟨i, ((core_sound n).2.1 hc).2.inst_type ((core_sound n).2.2 hP)⟩
    | fst p =>
      simp only [inferCore, bind_eq_ok] at h
      obtain ⟨S, -, ⟨head, _⟩, -, h⟩ := h
      simp only at h
      split at h
      · rename_i D C
        simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hhead, rfl⟩ := h
        exact (classify_binder (.inr hhead)).1
      · cases h
    | snd p =>
      simp only [inferCore, bind_eq_ok] at h
      obtain ⟨S, hp, ⟨head, hS⟩, -, h⟩ := h
      simp only at h
      split at h
      · rename_i D C
        simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hhead, rfl⟩ := h
        obtain ⟨-, j, hC⟩ := classify_binder (.inr hhead)
        have hp' : Has Γ p (.sigma D C) :=
          .conv ((core_sound n).1 hp) hS ((core_sound n).2.2 hhead)
        exact ⟨j, (Has.fst hp').inst_type hC⟩
      · cases h
    | id T a b =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h
      exact ⟨_, .univ⟩
    | transport P q r =>
      simp only [inferCore, bind_eq_ok] at h
      obtain ⟨I, -, ⟨head, _⟩, -, h⟩ := h
      simp only at h
      split at h
      · rename_i T a b
        simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨i, hhead, j, hP, -, -, rfl⟩ := h
        exact ⟨j, (classify_identity hhead).inst_type ((core_sound n).2.2 hP)⟩
      · cases h
    | nat | unit | empty => injection h with h; subst h; exact ⟨_, .univ⟩
    | zero => injection h with h; subst h; exact ⟨_, .nat⟩
    | tt => injection h with h; subst h; exact ⟨_, .unit⟩
    | succ k =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨-, -, rfl⟩ := h
      exact ⟨_, .nat⟩
    | natrec P z s k =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨⟨⟩, hk, i, hP, -, -, -, -, rfl⟩ := h
      exact ⟨i, ((core_sound n).2.1 hk).2.inst_type ((core_sound n).2.2 hP)⟩
    | absurd T e =>
      simp only [inferCore, bind_eq_ok, pure_eq_ok] at h
      obtain ⟨i, hT, -, -, rfl⟩ := h
      exact ⟨i, (core_sound n).2.2 hT⟩
    | lam b => cases h
    | pair a b => cases h
    | refl a => cases h

/-- A successful synthesis returns a type: the companion of Theorem 9.1 for the output. -/
theorem infer_typed {fuel : Nat} {Γ : List E} {t A : E} (h : infer fuel Γ t = .ok A) :
    ∃ i, Has Γ A (.univ i) := by
  simp only [infer, bind_eq_ok] at h
  obtain ⟨⟨⟩, hΓ, ht⟩ := h
  exact inferCore_typed (context_sound hΓ) ht

/-! ## What a derivation of the unclassified example would need (Section 9.2) -/

/-- Every type derived for a literal is convertible from `Bool`. -/
theorem lit_types {Γ : List E} {b : Bool} {X : E} (h : Has Γ (.lit b) X) : Conv .bool X := by
  generalize ht : E.lit b = t at h
  induction h with
  | lit => exact .refl
  | conv _ hc _ ih _ => exact .trans (ih ht) hc
  | _ => cases ht

/-- Every type derived for `Bool` is convertible from `U₀`. -/
theorem bool_types {Γ : List E} {X : E} (h : Has Γ .bool X) : Conv (.univ 0) X := by
  generalize ht : E.bool = t at h
  induction h with
  | bool => exact .refl
  | conv _ hc _ ih _ => exact .trans (ih ht) hc
  | _ => cases ht

/-- A derivation for a conditional derives one type for both branches. -/
theorem ite_types {Γ : List E} {c t e X : E} (h : Has Γ (.ite c t e) X) :
    ∃ A, Has Γ t A ∧ Has Γ e A ∧ Conv A X := by
  generalize hs : E.ite c t e = s at h
  induction h with
  | ite _ ht he =>
    injection hs with _ h₁ h₂
    subst h₁ h₂
    exact ⟨_, ht, he, .refl⟩
  | conv _ hc _ ih _ =>
    obtain ⟨A, ht, he, hA⟩ := ih hs
    exact ⟨A, ht, he, .trans hA hc⟩
  | _ => cases hs

/-- A derivation of `true : if true then Bool else true` would make `Bool` and `U₀`
convertible. -/
theorem unclassified_target_conv
    (h : Has [] (.lit true) (.ite (.lit true) .bool (.lit true))) :
    Conv .bool (.univ 0) := by
  cases h with
  | conv _ _ hX =>
    obtain ⟨A, hBool, hTrue, -⟩ := ite_types hX
    exact .trans (lit_types hTrue) (.symm (bool_types hBool))

end Dep.Check
