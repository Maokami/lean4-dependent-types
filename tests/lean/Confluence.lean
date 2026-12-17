import DTBook.Demo.Ch11
import DTBook.Demo.Ch10

namespace Dep.ConfluenceExamples

-- The diamond and path theorems must work on open terms without typing premises.
example (p : Par t u) (q : Par t v) : ∃ w, Par u w ∧ Par v w := p.diamond q
example (p : ParStar t u) (q : ParStar t v) : ∃ w, ParStar u w ∧ ParStar v w :=
  p.confluent q
example : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w := conv_iff_join

-- These are raw terms. An annotation marks an independently contractible redex.
def mark (t : E) : E := .ann t .nat
theorem erase (t : E) : Par (mark t) t := .annErase (Par.rfl _)

def family : E := .pair (.var 0) (.var 1)
def stepBody : E := .pair (.var 1) (.pair (.var 0) (.var 2))
def openRec : E := .natrec family (.var 0) stepBody (.var 0)

-- Keep the bound indices and shift the new variable by one and two respectively.
theorem subNat : sub (single (.var 3)) openRec =
    .natrec (.pair (.var 0) (.var 4)) (.var 3)
      (.pair (.var 1) (.pair (.var 0) (.var 5))) (.var 3) := rfl
theorem subTransport : sub (single (.var 3)) (.transport family (.refl (.var 0)) (.var 0)) =
    .transport (.pair (.var 0) (.var 4)) (.refl (.var 3)) (.var 3) := rfl
theorem instUnderLam : inst2 (.lam (.pair (.var 2) (.pair (.var 1) (.var 3)))) (.var 3) (.var 4) =
    .lam (.pair (.var 4) (.pair (.var 5) (.var 1))) := rfl

theorem substErase : ∀ i, Par (single (mark (.var 3)) i) (single (.var 3) i)
  | 0 => erase _
  | _+1 => .var

theorem subOpen : Par (sub (single (mark (.var 3))) (mark openRec))
    (sub (single (.var 3)) openRec) := (erase openRec).sub substErase

-- Contract only the root, or contract all four annotations under the root.
def start : E := .natrec (mark family) (mark (.var 0)) (mark stepBody) (.succ (mark .zero))
def root : E := inst2 (mark stepBody) (mark .zero)
  (.natrec (mark family) (mark (.var 0)) (mark stepBody) (mark .zero))
def inside : E := .natrec family (.var 0) stepBody (.succ .zero)
def meet : E := .pair .zero (.pair (.natrec family (.var 0) stepBody .zero) (.var 0))

theorem rootStep : Par start root :=
  .natrecSucc (Par.rfl _) (Par.rfl _) (Par.rfl _) (Par.rfl _)
theorem insideStep : Par start inside :=
  .natrec (erase _) (erase _) (erase _) (.succ (erase _))
theorem succDistinct : root ≠ inside := by decide
theorem succTarget : cd start = meet := rfl
theorem succRootTriangle : Par root meet := rootStep.triangle
theorem succInsideTriangle : Par inside meet := insideStep.triangle
theorem succRootExplicit : Par root meet :=
  (erase stepBody).inst2 (erase .zero) (.natrec (erase _) (erase _) (erase _) (erase _))
theorem succInsideExplicit : Par inside meet := .natrecSucc (Par.rfl _) .var (Par.rfl _) .zero
theorem secondRound : cd meet = .pair .zero (.pair (.var 0) (.var 0)) := rfl
theorem notNormal : cd meet ≠ meet := by decide
theorem unequalLengths : Join root (cd meet) :=
  rootStep.star.confluent (.head insideStep (.head insideStep.triangle (Par.develop meet).star))

-- A fresh head exposed by congruence cannot fire in the same development.
theorem freshHead : cd (.natrec family .tt stepBody (mark .zero)) =
    .natrec family .tt stepBody .zero := rfl

def tr : E := .transport (mark family) (.refl (mark .zero)) (mark .tt)
def trInside : E := .transport family (.refl .zero) .tt
theorem trRootStep : Par tr (mark .tt) := .transportRefl (Par.rfl _)
theorem trInsideStep : Par tr trInside := .transport (erase _) (.refl (erase _)) (erase _)
theorem trDistinct : mark .tt ≠ trInside := by decide
theorem trTarget : cd tr = .tt := rfl
theorem trTriangle : Par (mark .tt) .tt ∧ Par trInside .tt := ⟨trRootStep.triangle, trInsideStep.triangle⟩

-- Regression tests for all other root rules. The two reducts differ and
-- both reduce to the prescribed target, independently of the existential witness.
def Fork (t u v w : E) : Prop := Par t u ∧ Par t v ∧ u ≠ v ∧ cd t = w ∧ Par u w ∧ Par v w
theorem fork {t u v w : E} (hu : Par t u) (hv : Par t v) (hne : u ≠ v) (hw : cd t = w) :
    Fork t u v w := ⟨hu, hv, hne, hw, hw ▸ hu.triangle, hw ▸ hv.triangle⟩

theorem betaFork : Fork (.app (.lam (mark (.var 0))) (mark .zero)) (mark (mark .zero))
    (.app (.lam (.var 0)) .zero) .zero :=
  fork (.beta (Par.rfl _) (Par.rfl _)) (.app (.lam (erase _)) (erase _)) (by decide) rfl
theorem zeroFork : Fork (.natrec .nat (mark .zero) stepBody .zero) (mark .zero)
    (.natrec .nat .zero stepBody .zero) .zero :=
  fork (.natrecZero (Par.rfl _)) (.natrec .nat (erase _) (Par.rfl _) .zero) (by decide) rfl
theorem iteTrueFork : Fork (.ite (.lit true) (mark .tt) .zero) (mark .tt) (.ite (.lit true) .tt .zero) .tt :=
  fork (.iteTrue (Par.rfl _)) (.ite .lit (erase _) .zero) (by decide) rfl
theorem iteFalseFork : Fork (.ite (.lit false) .zero (mark .tt)) (mark .tt) (.ite (.lit false) .zero .tt) .tt :=
  fork (.iteFalse (Par.rfl _)) (.ite .lit .zero (erase _)) (by decide) rfl
theorem elimTrueFork : Fork (.elim .unit (.lit true) (mark .tt) .zero) (mark .tt)
    (.elim .unit (.lit true) .tt .zero) .tt :=
  fork (.elimTrue (Par.rfl _)) (.elim .unit .lit (erase _) .zero) (by decide) rfl
theorem elimFalseFork : Fork (.elim .unit (.lit false) .zero (mark .tt)) (mark .tt)
    (.elim .unit (.lit false) .zero .tt) .tt :=
  fork (.elimFalse (Par.rfl _)) (.elim .unit .lit .zero (erase _)) (by decide) rfl
theorem fstFork : Fork (.fst (.pair (mark .tt) .zero)) (mark .tt) (.fst (.pair .tt .zero)) .tt :=
  fork (.fstPair (Par.rfl _)) (.fst (.pair (erase _) .zero)) (by decide) rfl
theorem sndFork : Fork (.snd (.pair .zero (mark .tt))) (mark .tt) (.snd (.pair .zero .tt)) .tt :=
  fork (.sndPair (Par.rfl _)) (.snd (.pair .zero (erase _))) (by decide) rfl
theorem annFork : Fork (.ann (mark .tt) (mark .unit)) (mark .tt) (.ann .tt .unit) .tt :=
  fork (.annErase (Par.rfl _)) (.ann (erase _) (erase _)) (by decide) rfl

open NatExamples
theorem doubleJoin : Join (.app double (num 2)) (num 4) := conv_iff_join.mp double_two
theorem tupleJoin : Join (Tuple (num 2)) tuple2 := conv_iff_join.mp Tuple_two
theorem doublePath : ParStar (.app double (num 2)) (num 4) :=
  .head (Par.develop _) (.head (Par.develop _) (.head (Par.develop _) (Par.develop _).star))
theorem tuplePath : ParStar (Tuple (num 2)) tuple2 :=
  .head (Par.develop _) (.head (Par.develop _) (Par.develop _).star)

theorem oneLiftCaptures : lift (single .zero) 1 = .zero := rfl
theorem twoLiftsProtect : lift (lift (single .zero)) 1 = .var 1 := rfl

-- Minimal discriminators for the order of the two step binders.
theorem predecessor : cd (.natrec .nat .zero (.var 1) (.succ .zero)) = .zero := rfl
theorem recursiveResult : cd (.natrec .nat .zero (.var 0) (.succ .zero)) =
    .natrec .nat .zero (.var 0) .zero := rfl

theorem transportKept : cd (.transport .unit (.refl .zero) (.ann .tt .unit)) = .tt := rfl

-- Sanity check of the forward direction on a negative conversion question.
theorem rigid (h : ParStar t u) (r : ∀ {v}, Par t v → t = v) : t = u := by
  induction h with
  | refl => rfl
  | head step _ ih =>
    cases r step
    exact ih r

theorem bool_ne_univ (i : Nat) : ¬ Conv .bool (.univ i) := by
  intro h
  obtain ⟨w, bw, uw⟩ := conv_iff_join.mp h
  have b : E.bool = w := rigid bw (by intro v p; cases p; rfl)
  have u : E.univ i = w := rigid uw (by intro v p; cases p; rfl)
  cases b.trans u.symm

end Dep.ConfluenceExamples
