/-
Metatheory of the shared running language. Owned by the lead author.

Renaming and substitution laws, conversion under substitution, and the two structural
lemmas of the typing judgment: renaming (weakening) and substitution. Chapter 5 cites the
substitution lemma as Lemma 5.4 and gives its proof by cases in prose; this file is the
companion proof, with the cases of every constructor, including the pairs, identity types and
annotations of Chapters 6–8 and the two binders of the recursion step in Chapter 10.
-/
import DTBook.Lang.Dep

namespace Dep

/-! ## Renaming and substitution laws -/

theorem up_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ i, up f i = up g i := by
  intro i; cases i <;> simp [up, h]

theorem lift_congr {f g : Nat → E} (h : ∀ i, f i = g i) : ∀ i, lift f i = lift g i := by
  intro i; cases i <;> simp [lift, h]

theorem ren_ext {ρ τ : Nat → Nat} (h : ∀ i, ρ i = τ i) (t : E) : ren ρ t = ren τ t := by
  induction t generalizing ρ τ with
  | var i => simp [ren, h]
  | univ | bool | lit => rfl
  | pi A B ihA ihB => simp [ren, ihA h, ihB (up_congr h)]
  | lam b ih => simp [ren, ih (up_congr h)]
  | app f a ihf iha => simp [ren, ihf h, iha h]
  | ite c t e ihc iht ihe => simp [ren, ihc h, iht h, ihe h]
  | elim P c t e ihP ihc iht ihe => simp [ren, ihP (up_congr h), ihc h, iht h, ihe h]
  | sigma A B ihA ihB => simp [ren, ihA h, ihB (up_congr h)]
  | pair a b iha ihb => simp [ren, iha h, ihb h]
  | fst p ih => simp [ren, ih h]
  | snd p ih => simp [ren, ih h]
  | id A a b ihA iha ihb => simp [ren, ihA h, iha h, ihb h]
  | refl a ih => simp [ren, ih h]
  | transport P q r ihP ihq ihr => simp [ren, ihP (up_congr h), ihq h, ihr h]
  | ann t A iht ihA => simp [ren, iht h, ihA h]
  | nat | zero | unit | tt | empty => rfl
  | succ n ih => simp [ren, ih h]
  | natrec P z s n ihP ihz ihs ihn =>
    simp [ren, ihP (up_congr h), ihz h, ihs (up_congr (up_congr h)), ihn h]
  | absurd A e ihA ihe => simp [ren, ihA h, ihe h]

theorem sub_ext {σ τ : Nat → E} (h : ∀ i, σ i = τ i) (t : E) : sub σ t = sub τ t := by
  induction t generalizing σ τ with
  | var i => simp [sub, h]
  | univ | bool | lit => rfl
  | pi A B ihA ihB => simp [sub, ihA h, ihB (lift_congr h)]
  | lam b ih => simp [sub, ih (lift_congr h)]
  | app f a ihf iha => simp [sub, ihf h, iha h]
  | ite c t e ihc iht ihe => simp [sub, ihc h, iht h, ihe h]
  | elim P c t e ihP ihc iht ihe => simp [sub, ihP (lift_congr h), ihc h, iht h, ihe h]
  | sigma A B ihA ihB => simp [sub, ihA h, ihB (lift_congr h)]
  | pair a b iha ihb => simp [sub, iha h, ihb h]
  | fst p ih => simp [sub, ih h]
  | snd p ih => simp [sub, ih h]
  | id A a b ihA iha ihb => simp [sub, ihA h, iha h, ihb h]
  | refl a ih => simp [sub, ih h]
  | transport P q r ihP ihq ihr => simp [sub, ihP (lift_congr h), ihq h, ihr h]
  | ann t A iht ihA => simp [sub, iht h, ihA h]
  | nat | zero | unit | tt | empty => rfl
  | succ n ih => simp [sub, ih h]
  | natrec P z s n ihP ihz ihs ihn =>
    simp [sub, ihP (lift_congr h), ihz h, ihs (lift_congr (lift_congr h)), ihn h]
  | absurd A e ihA ihe => simp [sub, ihA h, ihe h]

theorem ren_ren (ρ τ : Nat → Nat) (t : E) : ren ρ (ren τ t) = ren (fun i => ρ (τ i)) t := by
  have hup : ∀ (ρ τ : Nat → Nat) i, up ρ (up τ i) = up (fun j => ρ (τ j)) i := by
    intro ρ τ i; cases i <;> rfl
  induction t generalizing ρ τ with
  | var i => rfl
  | univ | bool | lit => rfl
  | pi A B ihA ihB => simp [ren, ihA, ihB, ren_ext (hup ρ τ)]
  | lam b ih => simp [ren, ih, ren_ext (hup ρ τ)]
  | app f a ihf iha => simp [ren, ihf, iha]
  | ite c t e ihc iht ihe => simp [ren, ihc, iht, ihe]
  | elim P c t e ihP ihc iht ihe => simp [ren, ihP, ihc, iht, ihe, ren_ext (hup ρ τ)]
  | sigma A B ihA ihB => simp [ren, ihA, ihB, ren_ext (hup ρ τ)]
  | pair a b iha ihb => simp [ren, iha, ihb]
  | fst p ih => simp [ren, ih]
  | snd p ih => simp [ren, ih]
  | id A a b ihA iha ihb => simp [ren, ihA, iha, ihb]
  | refl a ih => simp [ren, ih]
  | transport P q r ihP ihq ihr => simp [ren, ihP, ihq, ihr, ren_ext (hup ρ τ)]
  | ann t A iht ihA => simp [ren, iht, ihA]
  | nat | zero | unit | tt | empty => rfl
  | succ n ih => simp [ren, ih]
  | natrec P z s n ihP ihz ihs ihn =>
    have h2 : ∀ i, up (up ρ) (up (up τ) i) = up (up (fun j => ρ (τ j))) i := fun i =>
      (hup (up ρ) (up τ) i).trans (up_congr (hup ρ τ) i)
    simp [ren, ihP, ihz, ihs, ihn, ren_ext (hup ρ τ), ren_ext h2]
  | absurd A e ihA ihe => simp [ren, ihA, ihe]

theorem sub_ren (σ : Nat → E) (ρ : Nat → Nat) (t : E) :
    sub σ (ren ρ t) = sub (fun i => σ (ρ i)) t := by
  have hl : ∀ (σ : Nat → E) (ρ : Nat → Nat) i, lift σ (up ρ i) = lift (fun j => σ (ρ j)) i := by
    intro σ ρ i; cases i <;> rfl
  induction t generalizing σ ρ with
  | var i => rfl
  | univ | bool | lit => rfl
  | pi A B ihA ihB => simp [ren, sub, ihA, ihB, sub_ext (hl σ ρ)]
  | lam b ih => simp [ren, sub, ih, sub_ext (hl σ ρ)]
  | app f a ihf iha => simp [ren, sub, ihf, iha]
  | ite c t e ihc iht ihe => simp [ren, sub, ihc, iht, ihe]
  | elim P c t e ihP ihc iht ihe => simp [ren, sub, ihP, ihc, iht, ihe, sub_ext (hl σ ρ)]
  | sigma A B ihA ihB => simp [ren, sub, ihA, ihB, sub_ext (hl σ ρ)]
  | pair a b iha ihb => simp [ren, sub, iha, ihb]
  | fst p ih => simp [ren, sub, ih]
  | snd p ih => simp [ren, sub, ih]
  | id A a b ihA iha ihb => simp [ren, sub, ihA, iha, ihb]
  | refl a ih => simp [ren, sub, ih]
  | transport P q r ihP ihq ihr => simp [ren, sub, ihP, ihq, ihr, sub_ext (hl σ ρ)]
  | ann t A iht ihA => simp [ren, sub, iht, ihA]
  | nat | zero | unit | tt | empty => rfl
  | succ n ih => simp [ren, sub, ih]
  | natrec P z s n ihP ihz ihs ihn =>
    have h2 : ∀ i, lift (lift σ) (up (up ρ) i) = lift (lift (fun j => σ (ρ j))) i := fun i =>
      (hl (lift σ) (up ρ) i).trans (lift_congr (hl σ ρ) i)
    simp [ren, sub, ihP, ihz, ihs, ihn, sub_ext (hl σ ρ), sub_ext h2]
  | absurd A e ihA ihe => simp [ren, sub, ihA, ihe]

/-- Passing a renaming under a binder commutes with the shift `ren Nat.succ`. -/
theorem ren_up_succ (ρ : Nat → Nat) (t : E) :
    ren (up ρ) (ren Nat.succ t) = ren Nat.succ (ren ρ t) := by
  rw [ren_ren, ren_ren]; rfl

theorem ren_sub (ρ : Nat → Nat) (σ : Nat → E) (t : E) :
    ren ρ (sub σ t) = sub (fun i => ren ρ (σ i)) t := by
  have hl : ∀ (ρ : Nat → Nat) (σ : Nat → E) i,
      ren (up ρ) (lift σ i) = lift (fun j => ren ρ (σ j)) i := by
    intro ρ σ i; cases i with
    | zero => rfl
    | succ i => exact ren_up_succ ρ (σ i)
  induction t generalizing ρ σ with
  | var i => rfl
  | univ | bool | lit => rfl
  | pi A B ihA ihB => simp [ren, sub, ihA, ihB, sub_ext (hl ρ σ)]
  | lam b ih => simp [ren, sub, ih, sub_ext (hl ρ σ)]
  | app f a ihf iha => simp [ren, sub, ihf, iha]
  | ite c t e ihc iht ihe => simp [ren, sub, ihc, iht, ihe]
  | elim P c t e ihP ihc iht ihe => simp [ren, sub, ihP, ihc, iht, ihe, sub_ext (hl ρ σ)]
  | sigma A B ihA ihB => simp [ren, sub, ihA, ihB, sub_ext (hl ρ σ)]
  | pair a b iha ihb => simp [ren, sub, iha, ihb]
  | fst p ih => simp [ren, sub, ih]
  | snd p ih => simp [ren, sub, ih]
  | id A a b ihA iha ihb => simp [ren, sub, ihA, iha, ihb]
  | refl a ih => simp [ren, sub, ih]
  | transport P q r ihP ihq ihr => simp [ren, sub, ihP, ihq, ihr, sub_ext (hl ρ σ)]
  | ann t A iht ihA => simp [ren, sub, iht, ihA]
  | nat | zero | unit | tt | empty => rfl
  | succ n ih => simp [ren, sub, ih]
  | natrec P z s n ihP ihz ihs ihn =>
    have h2 : ∀ i, ren (up (up ρ)) (lift (lift σ) i) = lift (lift (fun j => ren ρ (σ j))) i := fun i =>
      (hl (up ρ) (lift σ) i).trans (lift_congr (hl ρ σ) i)
    simp [ren, sub, ihP, ihz, ihs, ihn, sub_ext (hl ρ σ), sub_ext h2]
  | absurd A e ihA ihe => simp [ren, sub, ihA, ihe]

/-- Passing a substitution under a binder commutes with the shift `ren Nat.succ`. -/
theorem sub_lift_succ (σ : Nat → E) (t : E) :
    sub (lift σ) (ren Nat.succ t) = ren Nat.succ (sub σ t) := by
  rw [sub_ren, ren_sub]; rfl

theorem sub_sub (σ τ : Nat → E) (t : E) :
    sub σ (sub τ t) = sub (fun i => sub σ (τ i)) t := by
  have hl : ∀ (σ τ : Nat → E) i, sub (lift σ) (lift τ i) = lift (fun j => sub σ (τ j)) i := by
    intro σ τ i; cases i with
    | zero => rfl
    | succ i => exact sub_lift_succ σ (τ i)
  induction t generalizing σ τ with
  | var i => rfl
  | univ | bool | lit => rfl
  | pi A B ihA ihB => simp [sub, ihA, ihB, sub_ext (hl σ τ)]
  | lam b ih => simp [sub, ih, sub_ext (hl σ τ)]
  | app f a ihf iha => simp [sub, ihf, iha]
  | ite c t e ihc iht ihe => simp [sub, ihc, iht, ihe]
  | elim P c t e ihP ihc iht ihe => simp [sub, ihP, ihc, iht, ihe, sub_ext (hl σ τ)]
  | sigma A B ihA ihB => simp [sub, ihA, ihB, sub_ext (hl σ τ)]
  | pair a b iha ihb => simp [sub, iha, ihb]
  | fst p ih => simp [sub, ih]
  | snd p ih => simp [sub, ih]
  | id A a b ihA iha ihb => simp [sub, ihA, iha, ihb]
  | refl a ih => simp [sub, ih]
  | transport P q r ihP ihq ihr => simp [sub, ihP, ihq, ihr, sub_ext (hl σ τ)]
  | ann t A iht ihA => simp [sub, iht, ihA]
  | nat | zero | unit | tt | empty => rfl
  | succ n ih => simp [sub, ih]
  | natrec P z s n ihP ihz ihs ihn =>
    have h2 : ∀ i, sub (lift (lift σ)) (lift (lift τ) i) = lift (lift (fun j => sub σ (τ j))) i :=
      fun i => (hl (lift σ) (lift τ) i).trans (lift_congr (hl σ τ) i)
    simp [sub, ihP, ihz, ihs, ihn, sub_ext (hl σ τ), sub_ext h2]
  | absurd A e ihA ihe => simp [sub, ihA, ihe]

theorem sub_var (t : E) : sub .var t = t := by
  have hl : ∀ i, lift .var i = E.var i := by intro i; cases i <;> rfl
  induction t with
  | var i => rfl
  | univ | bool | lit => rfl
  | pi A B ihA ihB => simp [sub, ihA, sub_ext hl, ihB]
  | lam b ih => simp [sub, sub_ext hl, ih]
  | app f a ihf iha => simp [sub, ihf, iha]
  | ite c t e ihc iht ihe => simp [sub, ihc, iht, ihe]
  | elim P c t e ihP ihc iht ihe => simp [sub, sub_ext hl, ihP, ihc, iht, ihe]
  | sigma A B ihA ihB => simp [sub, ihA, ihB, sub_ext hl]
  | pair a b iha ihb => simp [sub, iha, ihb]
  | fst p ih => simp [sub, ih]
  | snd p ih => simp [sub, ih]
  | id A a b ihA iha ihb => simp [sub, ihA, iha, ihb]
  | refl a ih => simp [sub, ih]
  | transport P q r ihP ihq ihr => simp [sub, ihP, ihq, ihr, sub_ext hl]
  | ann t A iht ihA => simp [sub, iht, ihA]
  | nat | zero | unit | tt | empty => rfl
  | succ n ih => simp [sub, ih]
  | natrec P z s n ihP ihz ihs ihn =>
    have h2 : ∀ i, lift (lift .var) i = E.var i := fun i => (lift_congr hl i).trans (hl i)
    simp [sub, sub_ext hl, sub_ext h2, ihP, ihz, ihs, ihn]
  | absurd A e ihA ihe => simp [sub, ihA, ihe]

/-- Instantiating a shifted expression gives the expression back. -/
theorem inst_ren_succ (A a : E) : inst (ren Nat.succ A) a = A := by
  unfold inst; rw [sub_ren]; exact sub_var A

/-- Substitution commutes with instantiation. -/
theorem sub_inst (σ : Nat → E) (B a : E) :
    sub σ (inst B a) = inst (sub (lift σ) B) (sub σ a) := by
  unfold inst; rw [sub_sub, sub_sub]
  apply sub_ext; intro i; cases i with
  | zero => rfl
  | succ i =>
    show σ i = sub (single (sub σ a)) (ren Nat.succ (σ i))
    rw [sub_ren]; exact (sub_var (σ i)).symm

theorem ren_eq_sub (ρ : Nat → Nat) (t : E) : ren ρ t = sub (fun i => .var (ρ i)) t := by
  have h := sub_ren E.var ρ t
  rw [sub_var] at h; exact h

/-- Renaming commutes with instantiation. -/
theorem ren_inst (ρ : Nat → Nat) (B a : E) :
    ren ρ (inst B a) = inst (ren (up ρ) B) (ren ρ a) := by
  unfold inst; rw [ren_sub, sub_ren]
  apply sub_ext; intro i; cases i <;> rfl

/-- Substitution commutes with the two-variable instantiation of `natrec`'s step. -/
theorem sub_inst2 (σ : Nat → E) (s a b : E) :
    sub σ (inst2 s a b) = inst2 (sub (lift (lift σ)) s) (sub σ a) (sub σ b) := by
  unfold inst2; rw [sub_sub, sub_sub]
  apply sub_ext; intro i
  match i with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    show σ k = sub _ (lift (lift σ) (k+2))
    simp only [lift]
    rw [sub_ren, sub_ren]; exact (sub_var (σ k)).symm

/-- Substitution commutes with the step type. -/
theorem sub_stepTy (σ : Nat → E) (P : E) :
    sub (lift (lift σ)) (stepTy P) = stepTy (sub (lift σ) P) := by
  unfold stepTy; rw [sub_sub, sub_sub]
  apply sub_ext; intro i
  cases i with
  | zero => rfl
  | succ k =>
    show ren Nat.succ (ren Nat.succ (σ k)) = sub _ (ren Nat.succ (σ k))
    rw [sub_ren, ren_ren, ren_eq_sub]

theorem ren_inst2 (ρ : Nat → Nat) (s a b : E) :
    ren ρ (inst2 s a b) = inst2 (ren (up (up ρ)) s) (ren ρ a) (ren ρ b) := by
  unfold inst2
  rw [ren_sub, sub_ren]
  apply sub_ext
  intro i
  match i with
  | 0 | 1 | _+2 => rfl

theorem ren_stepTy (ρ : Nat → Nat) (P : E) :
    ren (up (up ρ)) (stepTy P) = stepTy (ren (up ρ) P) := by
  unfold stepTy
  rw [ren_sub, sub_ren]
  apply sub_ext
  intro i
  cases i <;> rfl

/-! ## Conversion is closed under substitution and renaming -/

theorem Conv.sub {σ : Nat → E} (h : Conv a b) : Conv (Dep.sub σ a) (Dep.sub σ b) := by
  induction h generalizing σ with
  | refl => exact .refl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | beta => rw [sub_inst]; exact .beta
  | iteTrue => exact .iteTrue
  | iteFalse => exact .iteFalse
  | elimTrue => exact .elimTrue
  | elimFalse => exact .elimFalse
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂
  | lam _ ih => exact .lam ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | ite _ _ _ ih₁ ih₂ ih₃ => exact .ite ih₁ ih₂ ih₃
  | elim _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .elim ih₁ ih₂ ih₃ ih₄
  | fstPair => exact .fstPair
  | sndPair => exact .sndPair
  | transportRefl => exact .transportRefl
  | annErase => exact .annErase
  | sigma _ _ ih₁ ih₂ => exact .sigma ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | id _ _ _ ih₁ ih₂ ih₃ => exact .id ih₁ ih₂ ih₃
  | reflCong _ ih => exact .reflCong ih
  | transport _ _ _ ih₁ ih₂ ih₃ => exact .transport ih₁ ih₂ ih₃
  | ann _ _ ih₁ ih₂ => exact .ann ih₁ ih₂
  | natrecZero => exact .natrecZero
  | natrecSucc => rw [sub_inst2]; exact .natrecSucc
  | succ _ ih => exact .succ ih
  | natrec _ _ _ _ ihP ihz ihs ihn => exact .natrec ihP ihz ihs ihn
  | absurd _ _ ihA ihe => exact .absurd ihA ihe

theorem Conv.ren {ρ : Nat → Nat} (h : Conv a b) : Conv (Dep.ren ρ a) (Dep.ren ρ b) := by
  rw [ren_eq_sub, ren_eq_sub]; exact h.sub

/-! ## Renaming and weakening -/

/-- A renaming that sends every assumption of `Γ` to an assumption of `Δ` with the renamed type. -/
def RenOK (Δ : List E) (ρ : Nat → Nat) (Γ : List E) : Prop :=
  ∀ {i B}, Lookup Γ i B → Lookup Δ (ρ i) (ren ρ B)

theorem RenOK.up (h : RenOK Δ ρ Γ) : RenOK (ren ρ A :: Δ) (up ρ) (A :: Γ) := by
  intro i B hl
  cases hl with
  | here => rw [ren_up_succ]; exact .here
  | there hl => rw [ren_up_succ]; exact .there (h hl)

theorem Has.rename (h : Has Γ t A) (hρ : RenOK Δ ρ Γ) : Has Δ (ren ρ t) (ren ρ A) := by
  induction h generalizing Δ ρ with
  | var hl => exact .var (hρ hl)
  | univ => exact .univ
  | bool => exact .bool
  | lit => exact .lit
  | pi _ _ ihA ihB => exact .pi (ihA hρ) (ihB hρ.up)
  | lam _ _ ihP ihb => exact .lam (ihP hρ) (ihb hρ.up)
  | app _ _ ihf iha => rw [ren_inst]; exact .app (ihf hρ) (iha hρ)
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hρ) (iht hρ) (ihe hρ)
  | elim _ _ _ _ ihP ihc iht ihe =>
    rw [ren_inst]
    have ht := iht hρ
    have he := ihe hρ
    rw [ren_inst] at ht he
    exact .elim (ihP (hρ.up (A := .bool))) (ihc hρ) ht he
  | sigma _ _ ihA ihB => exact .sigma (ihA hρ) (ihB hρ.up)
  | pair _ _ _ ihS iha ihb =>
    have hb := ihb hρ
    rw [ren_inst] at hb
    exact .pair (ihS hρ) (iha hρ) hb
  | fst _ ih => exact .fst (ih hρ)
  | snd _ ih => rw [ren_inst]; exact .snd (ih hρ)
  | id _ _ _ ihA iha ihb => exact .id (ihA hρ) (iha hρ) (ihb hρ)
  | refl _ ih => exact .refl (ih hρ)
  | transport _ _ _ ihP ihh ihr =>
    rw [ren_inst]
    have hr := ihr hρ
    rw [ren_inst] at hr
    exact .transport (ihP hρ.up) (ihh hρ) hr
  | ann _ _ ihA iht => exact .ann (ihA hρ) (iht hρ)
  | conv _ hc _ iht ihB => exact .conv (iht hρ) hc.ren (ihB hρ)
  | nat => exact .nat
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hρ)
  | natrec _ _ _ _ ihP ihz ihs ihn =>
    rw [ren_inst]
    have hz := ihz hρ
    have hs := ihs (RenOK.up (RenOK.up hρ))
    rw [ren_inst] at hz
    rw [ren_stepTy] at hs
    exact .natrec (ihP hρ.up) hz hs (ihn hρ)
  | unit => exact .unit
  | tt => exact .tt
  | empty => exact .empty
  | absurd _ _ ihA ihe => exact .absurd (ihA hρ) (ihe hρ)

/-- Weakening: a judgment stays valid under one more assumption, with its free indices shifted. -/
theorem Has.weaken (h : Has Γ t A) : Has (B :: Γ) (ren Nat.succ t) (ren Nat.succ A) :=
  h.rename fun hl => .there hl

/-! ## Substitution -/

/-- A substitution that sends every assumption `#i : B` of `Γ` to a term of type `B[σ]` in `Δ`. -/
def SubOK (Δ : List E) (σ : Nat → E) (Γ : List E) : Prop :=
  ∀ {i B}, Lookup Γ i B → Has Δ (σ i) (sub σ B)

theorem SubOK.lift (h : SubOK Δ σ Γ) : SubOK (sub σ A :: Δ) (lift σ) (A :: Γ) := by
  intro i B hl
  cases hl with
  | here => rw [sub_lift_succ]; exact .var .here
  | there hl => rw [sub_lift_succ]; exact (h hl).weaken

/-- The substitution lemma: substituting well-typed terms preserves typing, in the term and in
its type. -/
theorem Has.subst (h : Has Γ t A) (hσ : SubOK Δ σ Γ) : Has Δ (sub σ t) (sub σ A) := by
  induction h generalizing Δ σ with
  | var hl => exact hσ hl
  | univ => exact .univ
  | bool => exact .bool
  | lit => exact .lit
  | pi _ _ ihA ihB => exact .pi (ihA hσ) (ihB hσ.lift)
  | lam _ _ ihP ihb => exact .lam (ihP hσ) (ihb hσ.lift)
  | app _ _ ihf iha => rw [sub_inst]; exact .app (ihf hσ) (iha hσ)
  | ite _ _ _ ihc iht ihe => exact .ite (ihc hσ) (iht hσ) (ihe hσ)
  | elim _ _ _ _ ihP ihc iht ihe =>
    rw [sub_inst]
    have ht := iht hσ
    have he := ihe hσ
    rw [sub_inst] at ht he
    exact .elim (ihP (hσ.lift (A := .bool))) (ihc hσ) ht he
  | sigma _ _ ihA ihB => exact .sigma (ihA hσ) (ihB hσ.lift)
  | pair _ _ _ ihS iha ihb =>
    have hb := ihb hσ
    rw [sub_inst] at hb
    exact .pair (ihS hσ) (iha hσ) hb
  | fst _ ih => exact .fst (ih hσ)
  | snd _ ih => rw [sub_inst]; exact .snd (ih hσ)
  | id _ _ _ ihA iha ihb => exact .id (ihA hσ) (iha hσ) (ihb hσ)
  | refl _ ih => exact .refl (ih hσ)
  | transport _ _ _ ihP ihh ihr =>
    rw [sub_inst]
    have hr := ihr hσ
    rw [sub_inst] at hr
    exact .transport (ihP hσ.lift) (ihh hσ) hr
  | ann _ _ ihA iht => exact .ann (ihA hσ) (iht hσ)
  | conv _ hc _ iht ihB => exact .conv (iht hσ) hc.sub (ihB hσ)
  | nat => exact .nat
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hσ)
  | natrec _ _ _ _ ihP ihz ihs ihn =>
    rw [sub_inst]
    have hz := ihz hσ
    have hs := ihs (SubOK.lift (SubOK.lift hσ))
    rw [sub_inst] at hz
    rw [sub_stepTy] at hs
    exact .natrec (ihP hσ.lift) hz hs (ihn hσ)
  | unit => exact .unit
  | tt => exact .tt
  | empty => exact .empty
  | absurd _ _ ihA ihe => exact .absurd (ihA hσ) (ihe hσ)

/-- Lemma 5.4 (dependent substitution): if `a : A` and `x : A ⊢ t : B`, then `t[a/x] : B[a/x]`.
In particular a family `x : A ⊢ B : Uⱼ` gives a type `B[a/x] : Uⱼ`. -/
theorem Has.inst (ha : Has Γ a A) (h : Has (A :: Γ) t B) : Has Γ (Dep.inst t a) (Dep.inst B a) := by
  apply h.subst
  intro i C hl
  cases hl with
  | here => show Has Γ a (Dep.inst (ren Nat.succ A) a); rw [inst_ren_succ]; exact ha
  | there hl => show Has Γ (.var _) (Dep.inst (ren Nat.succ _) a); rw [inst_ren_succ]; exact .var hl

theorem Has.inst_type (ha : Has Γ a A) (h : Has (A :: Γ) B (.univ j)) :
    Has Γ (Dep.inst B a) (.univ j) :=
  ha.inst h

/-- The two local assumptions of a recursion step, newest first. -/
theorem WF.natrecStep (hΓ : WF Γ) (hP : Has (.nat :: Γ) P (.univ i)) :
    WF (P :: .nat :: Γ) :=
  .cons (.cons hΓ .nat) hP

/-- The step checks against a type in the same universe as the motive. -/
theorem Has.stepTy_typed (hP : Has (.nat :: Γ) P (.univ i)) :
    Has (P :: .nat :: Γ) (stepTy P) (.univ i) := by
  apply hP.subst
  intro j A h
  cases h with
  | here => exact .succ (.var (.there .here))
  | there h =>
    rw [sub_ren]
    have h' := Has.var (.there (B := P) (.there (B := .nat) h))
    rw [ren_ren, ren_eq_sub] at h'
    exact h'

/-- Instantiating the two binders in the step type produces the motive at the successor. -/
theorem inst2_stepTy (P n ih : E) :
    inst2 (stepTy P) n ih = inst P (.succ n) := by
  unfold inst2 stepTy inst
  rw [sub_sub]
  apply sub_ext
  intro i
  cases i <;> rfl

/-- Substitution in a typed recursion step. The two arguments need different types. -/
theorem Has.instantiateStep (hn : Has Γ n .nat) (hih : Has Γ ih (Dep.inst P n))
    (hs : Has (P :: .nat :: Γ) s (stepTy P)) :
    Has Γ (inst2 s n ih) (Dep.inst P (.succ n)) := by
  rw [← inst2_stepTy P n ih]
  apply hs.subst
  intro i A h
  cases h with
  | here =>
    rw [sub_ren]
    refine Eq.mpr (congrArg (Has Γ ih) ?_) hih
    apply sub_ext
    intro i
    cases i <;> rfl
  | there h =>
    cases h with
    | here => exact hn
    | there h =>
      rw [sub_ren, sub_ren]
      simpa only [sub_var] using Has.var h

end Dep
