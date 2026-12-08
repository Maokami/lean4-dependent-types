import DTBook.Ch01

/-!
# Chapter 1 · Solutions

Every declaration of the exercise sheet and the homework sheet, with the same header, proved.
-/

namespace Simple

/-! ## Exercise 1.1 -/

-- `g` needs a proof of `B`. The proof `a` in hand proves `A`, so `f` is applied first and its
-- result is passed to `g`. With `g a` the expected type is `B` and the actual type is `A`: the
-- missing evidence is a proof of `B`, which only `f` can supply.
theorem composeTerm {A B C : Prop}
    (g : B → C) (f : A → B) (a : A) : C :=
  g (f a)

-- In the chain `(B → C) → (A → B) → A → C` the rules are arguments of the whole statement, so
-- each needs its own parentheses; without them the arrows would group to the right.
-- After `intro g f a` the goal is `C`; `apply g` turns it into `B`, `apply f` into `A`.
theorem composeTactic {A B C : Prop} : (B → C) → (A → B) → A → C := by
  intro g f a
  apply g
  apply f
  exact a

/-! ## Exercise 1.2 -/

-- `h` requires a proof of `C`, and `composeTerm g f a` is one. Swapping `f` and `g` fails
-- because the first argument of `composeTerm` must end in the final proposition.
theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D :=
  h (composeTerm g f a)

/-! ## Exercise 1.3 -/

-- By hand, with the rule of each step:
--   if (if m then true else false) then false else true
--   → if (if true then true else false) then false else true   (If-Cond, If-Cond, If-False)
--   → if true then false else true                             (If-Cond, If-True)
--   → false                                                    (If-True)
def threeFold : Tm :=
  Tm.ite (Tm.ite m (Tm.lit true) (Tm.lit false)) (Tm.lit false) (Tm.lit true)

def threeFoldA : Tm :=
  Tm.ite (Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)) (Tm.lit false)
    (Tm.lit true)

-- The step happens inside the input line: two uses of If-Cond around the axiom If-False.
theorem threeFold_first : IfStep threeFold threeFoldA :=
  IfStep.iteCond (IfStep.iteCond IfStep.iteFalse)

theorem threeFold_second : IfStep threeFoldA reducedIf :=
  IfStep.iteCond IfStep.iteTrue

/-! ## Exercise 1.4 -/

-- Theorem 1.3 applied to the given derivation and to `stepNested`.
theorem onlyStep (h : IfStep nestedIf u) : u = reducedIf :=
  ifStep_deterministic h stepNested

-- The condition of `threeFold` is a conditional, so only If-Cond can be last, and its target
-- would keep the shape `if c' then false else true` with `c'` a step of the condition
-- `if m then true else false`. That step would again end with If-Cond, whose target is a
-- conditional, not the literal `true`.
theorem threeFold_no_skip : ¬ IfStep threeFold reducedIf := by
  intro h
  cases h with
  | iteCond h' => cases h'

-- A step to a literal needs a literal condition, and the condition is a conditional.
theorem threeFold_no_jump : ¬ IfStep threeFold (Tm.lit false) := by
  intro h
  cases h

/-! ## Exercise 1.5 -/

def swapped : Tm := Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)

-- The condition is the literal `true`, so If-True selects the then-branch `true`.
theorem swapped_step : IfStep swapped (Tm.lit true) :=
  IfStep.iteTrue

-- If-True is the only rule that fits, and its target is `true`, not `false`.
theorem swapped_not_false : ¬ IfStep swapped (Tm.lit false) := by
  intro h
  cases h

/-! ## Exercise 1.6 -/

-- No constructor of `IfStep` has a variable as its source.
theorem var_no_step : ¬ IfStep (Tm.var i) u := by
  intro h
  cases h

-- Only If-Cond could apply, and its premise would be a step of the variable.
theorem var_cond_no_step : ¬ IfStep (Tm.ite (Tm.var i) t e) u := by
  intro h
  cases h with
  | iteCond h' => exact var_no_step h'

/-- Literals, conditionals and negation. -/
inductive NTm where
  | lit (b : Bool)
  | ite (c t e : NTm)
  | not (t : NTm)

/-- The three rules of Definition 1.1, two rules for `not` on a literal, and one rule that
lifts a step of the argument. -/
inductive NStep : NTm → NTm → Prop where
  | iteTrue : NStep (NTm.ite (NTm.lit true) t e) t
  | iteFalse : NStep (NTm.ite (NTm.lit false) t e) e
  | iteCond : NStep c c' → NStep (NTm.ite c t e) (NTm.ite c' t e)
  | notTrue : NStep (NTm.not (NTm.lit true)) (NTm.lit false)
  | notFalse : NStep (NTm.not (NTm.lit false)) (NTm.lit true)
  | notArg : NStep t t' → NStep (NTm.not t) (NTm.not t')

/-! ## Homework 1.7 -/

-- By hand:
--   not (not nm) → not (not true)   (notArg, notArg, If-False)
--                → not false        (notArg, notTrue)
--                → true             (notFalse)
def nm : NTm := NTm.ite (NTm.lit false) (NTm.lit false) (NTm.lit true)

theorem notnot_first :
    NStep (NTm.not (NTm.not nm)) (NTm.not (NTm.not (NTm.lit true))) :=
  NStep.notArg (NStep.notArg NStep.iteFalse)

theorem notnot_second :
    NStep (NTm.not (NTm.not (NTm.lit true))) (NTm.not (NTm.lit false)) :=
  NStep.notArg NStep.notTrue

theorem notnot_third : NStep (NTm.not (NTm.lit false)) (NTm.lit true) :=
  NStep.notFalse

/-! ## Homework 1.8 -/

-- Every conclusion of the six rules is an `ite` or a `not`.
theorem NStep.lit_no_step : ¬ NStep (NTm.lit b) u := by
  intro h
  cases h

/-! ## Homework 1.9 -/

-- The overlap of `notTrue` and `notArg` would need a step of the literal `true`.
theorem not_true_only (h : NStep (NTm.not (NTm.lit true)) u) : u = NTm.lit false := by
  cases h with
  | notTrue => rfl
  | notArg h' => exact absurd h' NStep.lit_no_step

theorem not_false_only (h : NStep (NTm.not (NTm.lit false)) u) : u = NTm.lit true := by
  cases h with
  | notFalse => rfl
  | notArg h' => exact absurd h' NStep.lit_no_step

/-! ## Homework 1.10 -/

-- Three new cases. In `notTrue` and `notFalse` the second derivation may end with `notArg`,
-- which Homework 1.8 excludes. In `notArg` the second derivation may end with `notTrue` or
-- `notFalse`, so the argument is a literal and the premise of `notArg` is a step from it, which
-- Homework 1.8 excludes; if it ends with `notArg` the induction hypothesis applies.
theorem nstep_deterministic {t u v : NTm}
    (hu : NStep t u) (hv : NStep t v) : u = v := by
  induction hu generalizing v with
  | iteTrue =>
    cases hv with
    | iteTrue => rfl
    | iteCond h => exact absurd h NStep.lit_no_step
  | iteFalse =>
    cases hv with
    | iteFalse => rfl
    | iteCond h => exact absurd h NStep.lit_no_step
  | iteCond h ih =>
    cases hv with
    | iteTrue => exact absurd h NStep.lit_no_step
    | iteFalse => exact absurd h NStep.lit_no_step
    | iteCond k =>
      cases ih k
      rfl
  | notTrue =>
    cases hv with
    | notTrue => rfl
    | notArg h => exact absurd h NStep.lit_no_step
  | notFalse =>
    cases hv with
    | notFalse => rfl
    | notArg h => exact absurd h NStep.lit_no_step
  | notArg h ih =>
    cases hv with
    | notTrue => exact absurd h NStep.lit_no_step
    | notFalse => exact absurd h NStep.lit_no_step
    | notArg k =>
      cases ih k
      rfl

/-! ## Homework 1.11 -/

inductive NStepBad : NTm → NTm → Prop where
  | iteTrue : NStepBad (NTm.ite (NTm.lit true) t e) t
  | iteFalse : NStepBad (NTm.ite (NTm.lit false) t e) e
  | iteCond : NStepBad c c' → NStepBad (NTm.ite c t e) (NTm.ite c' t e)
  | notTrue : NStepBad (NTm.not (NTm.lit true)) (NTm.lit false)
  | notFalse : NStepBad (NTm.not (NTm.lit false)) (NTm.lit true)
  | notArg : NStepBad t t' → NStepBad (NTm.not t) (NTm.not t')
  | notNot : NStepBad (NTm.not (NTm.not t)) t

-- The term `not (not true)` steps to `true` by `notNot` and to `not false` by `notArg` and
-- `notTrue`. These differ. Two rules apply to the outer `not`. The argument `not true` of the
-- outer negation is not a literal, so it can take a step and `notArg` applies to it. In
-- Homework 1.9 the argument was a literal, which cannot step, and that excluded `notArg`.
theorem notNot_not_deterministic :
    ¬ (∀ t u v, NStepBad t u → NStepBad t v → u = v) := by
  intro h
  cases h (NTm.not (NTm.not (NTm.lit true))) (NTm.lit true)
    (NTm.not (NTm.lit false)) NStepBad.notNot
    (NStepBad.notArg NStepBad.notTrue)

end Simple
