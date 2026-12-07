import DTBook.Ch22

/-!
# Chapter 1 · Homework sheet

Problems that extend the language. Replace each `sorry` by a proof. The extension adds
`not t` to the grammar of conditionals. The shared `Simple.Tm` stays as it is: the new terms
and their steps are declared here, in a new inductive type and a new inductive predicate.
-/

namespace Simple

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

/-! ## Homework 1.7 (Running the new switch)

The input line as a term of the new grammar is `nm`. Compute by hand the run of
`not (not nm)`, naming the rule of every step; there are three steps. Then prove them. -/

def nm : NTm := NTm.ite (NTm.lit false) (NTm.lit false) (NTm.lit true)

theorem notnot_first :
    NStep (NTm.not (NTm.not nm)) (NTm.not (NTm.not (NTm.lit true))) := sorry

theorem notnot_second :
    NStep (NTm.not (NTm.not (NTm.lit true))) (NTm.not (NTm.lit false)) := sorry

theorem notnot_third : NStep (NTm.not (NTm.lit false)) (NTm.lit true) := sorry

/-! ## Homework 1.8 (Literals still do not step)

Lemma 1.2 for the new language. Check that none of the six rules has a literal as its
source. -/

theorem NStep.lit_no_step : ¬ NStep (NTm.lit b) u := sorry

/-! ## Homework 1.9 (The new overlaps)

The rule `notArg` overlaps with `notTrue` and with `notFalse` on the terms `not true` and
`not false`: the argument of `not` is a literal, and `notArg` would need it to take a step.
Exclude each overlap with `NStep.lit_no_step`, by showing that the only step from each term
is the one the literal rule gives. -/

theorem not_true_only (h : NStep (NTm.not (NTm.lit true)) u) : u = NTm.lit false := sorry

theorem not_false_only (h : NStep (NTm.not (NTm.lit false)) u) : u = NTm.lit true := sorry

/-! ## Homework 1.10 (Determinism with `not`)

Theorem 1.3 for the new language. Follow the proof of the chapter: induction on the first
derivation with the second target generalized, and an inversion of the second derivation in
every case. Three cases are new. In each of them, say which overlap appears and
which earlier lemma excludes it. -/

theorem nstep_deterministic {t u v : NTm}
    (hu : NStep t u) (hv : NStep t v) : u = v := sorry

/-! ## Homework 1.11 (A rule that breaks determinism)

A designer adds the rule `notNot`, which removes a double negation in one step. The relation
`NStepBad` below has all rules of `NStep` and the new one. Find a term with two different
successors, and use it to prove that `NStepBad` is not deterministic. Which two rules apply to
the outer `not` of your term? Why does the argument that excluded the overlap in Homework 1.9
not work here? -/

inductive NStepBad : NTm → NTm → Prop where
  | iteTrue : NStepBad (NTm.ite (NTm.lit true) t e) t
  | iteFalse : NStepBad (NTm.ite (NTm.lit false) t e) e
  | iteCond : NStepBad c c' → NStepBad (NTm.ite c t e) (NTm.ite c' t e)
  | notTrue : NStepBad (NTm.not (NTm.lit true)) (NTm.lit false)
  | notFalse : NStepBad (NTm.not (NTm.lit false)) (NTm.lit true)
  | notArg : NStepBad t t' → NStepBad (NTm.not t) (NTm.not t')
  | notNot : NStepBad (NTm.not (NTm.not t)) t

theorem notNot_not_deterministic :
    ¬ (∀ t u v, NStepBad t u → NStepBad t v → u = v) := sorry

end Simple
