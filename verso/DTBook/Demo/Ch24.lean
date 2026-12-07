/-
Companion to Chapter 3 (tooling slot 24). Owned by the chapter; both editions import it.

Section 3.4 (`Mistaken.HasThen`): the typing judgment of Part 1 with a conditional rule that
keeps only the type of the true branch. `ofHasType` shows that every correct derivation is also
a derivation of the mistaken system; the chapter derives a type for a term that is stuck.

Section 3.8: weak normalization of the simply typed fragment by a logical relation. `Good` is
defined by recursion on the type; `fundamental` is the fundamental theorem and `normalize` the
corollary. The substitution laws and the determinism of `Step` are private to this file, since
the demo files of Part 1 import only the shared language.
-/
import DTBook.Lang.SimpleMeta

namespace Simple

/-- Canonical forms for arrow types (Lemma 3.1 (2)); `canonical_bool` is in the chapter. -/
theorem canonical_arr (hv : Value v) (h : HasType Γ v (.arr A B)) :
    ∃ b, v = .lam b := by
  cases hv with
  | lit => cases h
  | lam => exact ⟨_, rfl⟩

namespace Mistaken

/-- The typing rules of Part 1, except that the conditional keeps the type of its true branch and
only asks the false branch to have some type. -/
inductive HasThen : List Ty → Tm → Ty → Prop where
  | lit : HasThen Γ (.lit b) .bool
  | ite : HasThen Γ c .bool → HasThen Γ t A → HasThen Γ e B → HasThen Γ (.ite c t e) A
  | var : Lookup Γ i A → HasThen Γ (.var i) A
  | lam : HasThen (A :: Γ) b B → HasThen Γ (.lam b) (.arr A B)
  | app : HasThen Γ f (.arr A B) → HasThen Γ a A → HasThen Γ (.app f a) B

theorem ofHasType (h : HasType Γ t A) : HasThen Γ t A := by
  induction h with
  | lit => exact .lit
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | var hl => exact .var hl
  | lam _ ih => exact .lam ih
  | app _ _ ihf iha => exact .app ihf iha

end Mistaken


/-! Substitution laws used by the fundamental theorem. -/

private theorem up_comp (ρ τ : Nat → Nat) : Simple.up τ ∘ Simple.up ρ = Simple.up (τ ∘ ρ) := by
  funext i; cases i <;> rfl

private theorem ren_comp (t : Tm) (ρ τ : Nat → Nat) :
    ren τ (ren ρ t) = ren (τ ∘ ρ) t := by
  induction t generalizing ρ τ <;> simp_all [ren, up_comp]

private theorem sub_ren (t : Tm) (ρ : Nat → Nat) (σ : Nat → Tm) :
    sub σ (ren ρ t) = sub (σ ∘ ρ) t := by
  have h : ∀ ρ σ, lift σ ∘ Simple.up ρ = lift (σ ∘ ρ) := by
    intro ρ σ; funext i; cases i <;> rfl
  induction t generalizing ρ σ <;> simp_all [sub, ren]

private theorem ren_sub (t : Tm) (σ : Nat → Tm) (ρ : Nat → Nat) :
    ren ρ (sub σ t) = sub (ren ρ ∘ σ) t := by
  have h : ∀ ρ σ, ren (Simple.up ρ) ∘ lift σ = lift (ren ρ ∘ σ) := by
    intro ρ σ; funext i; cases i with
    | zero => rfl
    | succ i =>
      show ren (Simple.up ρ) (ren Nat.succ (σ i)) = ren Nat.succ (ren ρ (σ i))
      rw [ren_comp, ren_comp]; rfl
  induction t generalizing ρ σ <;> simp_all [sub, ren]

private theorem sub_comp (t : Tm) (σ τ : Nat → Tm) :
    sub τ (sub σ t) = sub (sub τ ∘ σ) t := by
  have h : ∀ σ τ, sub (lift τ) ∘ lift σ = lift (sub τ ∘ σ) := by
    intro σ τ; funext i; cases i with
    | zero => rfl
    | succ i =>
      show sub (lift τ) (ren Nat.succ (σ i)) = ren Nat.succ (sub τ (σ i))
      rw [sub_ren, ren_sub]; rfl
  induction t generalizing σ τ <;> simp_all [sub]

private theorem sub_id (t : Tm) : sub Tm.var t = t := by
  have h : lift Tm.var = Tm.var := by funext i; cases i <;> rfl
  induction t <;> simp_all [sub]

/-- The substitution that sends `#0` to `a` and `#(i+1)` to `σ i`. -/
private def extend (a : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => a
  | i+1 => σ i

private theorem inst_lift (b a : Tm) (σ : Nat → Tm) :
    inst (sub (lift σ) b) a = sub (extend a σ) b := by
  unfold inst
  rw [sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    show sub (single a) (ren Nat.succ (σ i)) = σ i
    rw [sub_ren]
    exact sub_id _

/-! Paths. -/

theorem Steps.trans (h : Steps a b) (k : Steps b c) : Steps a c := by
  induction h with
  | refl => exact k
  | head s _ ih => exact .head s (ih k)

theorem Steps.map (F : Tm → Tm) (rule : ∀ {x y}, Step x y → Step (F x) (F y))
    (h : Steps t u) : Steps (F t) (F u) := by
  induction h with
  | refl => exact .refl
  | head s _ ih => exact .head (rule s) ih

private theorem value_no_step (v : Value t) (s : Step t u) : False := by
  cases v <;> cases s

private theorem step_det (s : Step t u) (k : Step t v) : u = v := by
  induction s generalizing v with
  | iteCond s ih =>
    cases k with
    | iteCond k => rw [ih k]
    | iteTrue => cases s
    | iteFalse => cases s
  | iteTrue =>
    cases k with
    | iteCond k => cases k
    | iteTrue => rfl
  | iteFalse =>
    cases k with
    | iteCond k => cases k
    | iteFalse => rfl
  | appFun s ih =>
    cases k with
    | appFun k => rw [ih k]
    | appArg hv _ => exact (value_no_step hv s).elim
    | beta _ => cases s
  | appArg hv s ih =>
    cases k with
    | appFun k => exact (value_no_step hv k).elim
    | appArg _ k => rw [ih k]
    | beta hw => exact (value_no_step hw s).elim
  | beta hv =>
    cases k with
    | appFun k => cases k
    | appArg _ k => exact (value_no_step hv k).elim
    | beta _ => rfl

/-! The logical relation. -/

def Halts (t : Tm) : Prop := ∃ v, Steps t v ∧ Value v

def Good : Ty → Tm → Prop
  | .bool, t => ∃ b, Steps t (.lit b)
  | .arr A B, t => Halts t ∧ ∀ a, Value a → Good A a → Good B (.app t a)

theorem good_halts (h : Good A t) : Halts t := by
  cases A with
  | bool =>
    obtain ⟨b, hs⟩ := h
    exact ⟨_, hs, .lit⟩
  | arr =>
    obtain ⟨hh, _⟩ := h
    exact hh

theorem good_backward (h : Steps t u) (g : Good A u) : Good A t := by
  induction A generalizing t u with
  | bool =>
    obtain ⟨b, k⟩ := g
    exact ⟨b, h.trans k⟩
  | arr A B _ ih =>
    obtain ⟨⟨v, k, hv⟩, app⟩ := g
    exact ⟨⟨v, h.trans k, hv⟩, fun a va ga =>
      ih (Steps.map (fun x => .app x a) .appFun h) (app a va ga)⟩

private theorem steps_after (s : Step t u) (k : Steps t v) (hv : Value v) : Steps u v := by
  cases k with
  | refl => exact (value_no_step hv s).elim
  | head first rest =>
    cases step_det s first
    exact rest

theorem good_forward_step (g : Good A t) (s : Step t u) : Good A u := by
  induction A generalizing t u with
  | bool =>
    obtain ⟨b, k⟩ := g
    exact ⟨b, steps_after s k .lit⟩
  | arr A B _ ih =>
    obtain ⟨⟨v, k, hv⟩, app⟩ := g
    exact ⟨⟨v, steps_after s k hv, hv⟩, fun a va ga => ih (app a va ga) (.appFun s)⟩

theorem good_forward (g : Good A t) (s : Steps t u) : Good A u := by
  induction s with
  | refl => exact g
  | head k _ ih => exact ih (good_forward_step g k)

theorem fundamental (h : HasType Γ t A) (σ : Nat → Tm)
    (hσ : ∀ {i B}, Lookup Γ i B → Good B (σ i)) : Good A (sub σ t) := by
  induction h generalizing σ with
  | lit => exact ⟨_, .refl⟩
  | var hl => exact hσ hl
  | @ite _ c t _ e _ _ _ ihc iht ihe =>
    obtain ⟨b, k⟩ := ihc σ hσ
    have toLit : Steps (.ite (sub σ c) (sub σ t) (sub σ e)) (.ite (.lit b) (sub σ t) (sub σ e)) :=
      Steps.map (fun x => .ite x (sub σ t) (sub σ e)) .iteCond k
    cases b with
    | true => exact good_backward (toLit.trans (.head .iteTrue .refl)) (iht σ hσ)
    | false => exact good_backward (toLit.trans (.head .iteFalse .refl)) (ihe σ hσ)
  | lam _ ih =>
    refine ⟨⟨_, .refl, .lam⟩, fun a va ga => ?_⟩
    refine good_backward (.head (.beta va) .refl) ?_
    rw [inst_lift]
    refine ih (extend a σ) ?_
    intro i C hl
    cases hl with
    | here => exact ga
    | there hl => exact hσ hl
  | @app _ f _ _ a _ _ ihf iha =>
    obtain ⟨⟨g, kf, vf⟩, app⟩ := ihf σ hσ
    obtain ⟨v, ka, va⟩ := good_halts (iha σ hσ)
    have path : Steps (.app (sub σ f) (sub σ a)) (.app g v) :=
      (Steps.map (fun x => .app x (sub σ a)) .appFun kf).trans
        (Steps.map (fun x => .app g x) (.appArg vf) ka)
    obtain ⟨_, hfun⟩ := good_forward (ihf σ hσ) kf
    exact good_backward path (hfun v va (good_forward (iha σ hσ) ka))

theorem normalize (h : HasType [] t A) : Halts t := by
  have g := fundamental h Tm.var (fun hl => by cases hl)
  rw [sub_id] at g
  exact good_halts g

end Simple
