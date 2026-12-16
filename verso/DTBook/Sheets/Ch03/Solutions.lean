import DTBook.Ch03

/-!
# Chapter 3 · Solutions

Every declaration of the exercise sheet and the homework sheet, with the same header, proved.
-/

namespace Simple

/-! ## Exercise 3.1 -/

-- (a) The function `#0` is a variable, so it is not a value and has no step. App-Fun needs a step
-- of `#0`, App-Arg needs the function to be a value, and β needs an abstraction.
theorem open_counterexample :
    HasType [.arr .bool .bool] (.app (.var 0) (.lit true)) .bool ∧
      Stuck (.app (.var 0) (.lit true)) := by
  refine ⟨.app (.var .here) .lit, ?_, ?_⟩
  · intro h
    cases h
  · intro u h
    cases h with
    | appFun h => cases h
    | appArg hv _ => cases hv

-- (b) The condition is an abstraction. If-Cond needs it to step, and If-True and If-False need a
-- literal. A derivation would have to end in If with `Γ ⊢ λx. x : Bool`, but Lam gives an arrow.
theorem closed_counterexample :
    (¬ ∃ A, HasType [] (.ite (.lam (.var 0)) (.lit true) (.lit false)) A) ∧
      Stuck (.ite (.lam (.var 0)) (.lit true) (.lit false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hex
    obtain ⟨A, h⟩ := hex
    cases h with
    | ite hc _ _ => cases hc
  · intro h
    cases h
  · intro u h
    cases h with
    | iteCond h => cases h

/-! ## Exercise 3.2 -/

-- The typing fails as in `reader_untypable`; the execution selects the first branch.
theorem safe_but_untyped :
    (¬ ∃ A, HasType [] (.ite (.lit true) (.lit true) flipBit) A) ∧
      Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) := by
  refine ⟨?_, .head .iteTrue .refl⟩
  intro hex
  obtain ⟨A, h⟩ := hex
  cases h with
  | ite _ ht he =>
    cases ht
    cases he

/-! ## Exercise 3.3 -/

def flipTwice : Tm := .app flipBit (.app flipBit (.lit true))

theorem flipTwice_typed : HasType [] flipTwice .bool :=
  .app flipBit_typed (.app flipBit_typed .lit)

-- By-hand path, with every term of type `Bool`:
--   flip (flip true) → flip (if true then false else true) → flip false
--     → if false then false else true → true
theorem flipTwice_runs : Steps flipTwice (.lit true) :=
  .head (.appArg .lam (.beta .lit))
    (.head (.appArg .lam .iteTrue)
      (.head (.beta .lit) (.head .iteFalse .refl)))

-- One use of preservation for the first step, `.appArg` over the β step of the argument.
theorem flipTwice_middle :
    HasType [] (.app flipBit (.ite (.lit true) (.lit false) (.lit true))) .bool :=
  preservation (.appArg .lam (.beta .lit)) flipTwice_typed

/-! ## Exercise 3.4 -/

-- If the disjunction is `Or.inl b`, the rule `f` turns `b : B` into `C`. If it is `Or.inr c`, the
-- rule is not needed.
theorem collapseOr {A B C : Prop} (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  obtain ⟨a, hbc⟩ := h
  rcases hbc with b | c
  · exact ⟨a, f b⟩
  · exact ⟨a, c⟩

/-! ## Exercise 3.5 -/

theorem stuck_iff (t : Tm) : Stuck t ↔ ¬ (Value t ∨ ∃ u, Step t u) := by
  constructor
  · intro hstuck h
    obtain ⟨hnv, hns⟩ := hstuck
    rcases h with hv | ⟨u, s⟩
    · exact hnv hv
    · exact hns u s
  · intro h
    exact ⟨fun hv => h (.inl hv), fun u s => h (.inr ⟨u, s⟩)⟩

-- The same statement in one line: `by simp [Stuck]`.

/-! ## Exercise 3.6 -/

def idLam : Tm := .lam (.var 0)

-- β substitutes the argument for `#0`, so the result is the argument itself. It is a value, and
-- the redex `m` in its body is not run.
theorem body_redex_path :
    Steps (.app idLam (.lam m)) (.lam m) ∧ Value (.lam m) ∧ (∃ u, Step m u) ∧
      ∀ u, ¬ Step (.lam m) u :=
  ⟨.head (.beta .lam) .refl, .lam, ⟨_, .iteFalse⟩, fun _ h => nomatch h⟩

/-! ## Homework 3.7 -/

-- `b` sits under the binder of `x`, and `t` under the binders of `x` and `y`.
def letSeq (a b t : Tm) : Tm := letIn a (letIn b t)

theorem letSeq_typed (ha : HasType Γ a A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) : HasType Γ (letSeq a b t) C :=
  letIn_typed ha (letIn_typed hb ht)

/-! ## Homework 3.8 -/

-- `inst (letIn b t) v` computes to `letIn (inst b v) (sub (lift (single v)) t)`: the binder of
-- `y` makes `t` meet the lifted substitution.
theorem letSeq_step (hv : Value v) :
    Step (letSeq v b t) (letIn (inst b v) (sub (lift (single v)) t)) :=
  .beta hv

/-! ## Homework 3.9 -/

-- The first substitution is Theorem 2.3 in its single form. The second sends `B :: A :: Γ` to
-- `B :: Γ` and is the lift of the substitution that sends `A :: Γ` to `Γ`.
theorem letSeq_preserves (hv : HasType Γ v A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) :
    HasType Γ (letIn (inst b v) (sub (lift (single v)) t)) C := by
  have single : SubOK Γ (single v) (A :: Γ) := by
    intro i D hl
    cases hl with
    | here => exact hv
    | there hl => exact .var hl
  exact letIn_typed (hv.inst hb) (ht.subst single.lift)

/-! ## Homework 3.10 -/

-- The body `b` is arbitrary and so is `v`, so no literal rule applies. After the two inversions
-- `ha : Γ ⊢ v : A'` and `hb : A' :: Γ ⊢ b : A` are exactly the premises of Theorem 2.3. Only for
-- the body `#0` does the result equal `v`, and `ha` alone would finish the proof.
theorem beta_preserves (h : HasType Γ (.app (.lam b) v) B) :
    HasType Γ (inst b v) B := by
  cases h with
  | app hf ha =>
    cases hf with
    | lam hb => exact ha.inst hb

/-! ## Homework 3.11 (optional) -/

def omegaTm : Tm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

-- β substitutes the abstraction for `#0` in `#0 #0`, which gives `omegaTm` again.
theorem omega_step : Step omegaTm omegaTm := .beta .lam

-- App-Fun and App-Arg would need a step of an abstraction, which has none. Only β remains.
theorem omega_only_step (h : Step omegaTm u) : u = omegaTm := by
  cases h with
  | appFun h => cases h
  | appArg _ h => cases h
  | beta _ => rfl

-- Every path from `omegaTm` stays at `omegaTm`, which is not a value. The function and the
-- argument are values, yet the application does not halt, so "if both reach a value, so does the
-- application" is false without a typing hypothesis. The term has no typing derivation, which is
-- why Theorem 3.9 does not apply to it. As in Section 3.6, the start of the path is a variable.
theorem omega_diverges : ¬ Halts omegaTm := by
  intro hh
  obtain ⟨v, hs, hv⟩ := hh
  have stays : ∀ {a w}, Steps a w → a = omegaTm → w = omegaTm := by
    intro a w hs
    induction hs with
    | refl => intro h; exact h
    | head s _ ih =>
      intro h
      subst_vars
      exact ih (omega_only_step s)
  have hw := stays hs rfl
  subst_vars
  cases hv

/-! ## Homework 3.12 (optional) -/

-- The first clause: `flip` is a value, so it halts by the empty path. The second clause: a good
-- argument reaches a literal `b`; the application reaches `flip b` by lifting that path, and one
-- β step and one conditional step give the literal `!b`.
theorem good_flip : Good (.arr .bool .bool) flipBit := by
  refine ⟨⟨flipBit, .refl, .lam⟩, ?_⟩
  intro a _ ga
  obtain ⟨b, hb⟩ := ga
  have lifted : Steps (.app flipBit a) (.app flipBit (.lit b)) :=
    Steps.map (fun x => .app flipBit x) (.appArg .lam) hb
  cases b
  · exact ⟨true, lifted.trans (.head (.beta .lit) (.head .iteFalse .refl))⟩
  · exact ⟨false, lifted.trans (.head (.beta .lit) (.head .iteTrue .refl))⟩

-- A variable has no step, so the only path from `#0` is the empty one, which ends at `#0`.
theorem not_good_var : ¬ Good .bool (.var 0) := by
  intro h
  obtain ⟨b, hs⟩ := h
  cases hs with
  | head s _ => cases s

end Simple
