import DTBook.Demo.Ch11Safety
import DTBook.Demo.Ch11Comparison
import DTBook.Demo.Ch10

namespace Dep.SafetyExamples
open Check NatExamples

-- Preservation applies in any well-formed context. Progress requires a closed program.
example (wf : WF Γ) (h : Has Γ t A) (s : Step t u) : Has Γ u A := preservation wf h s
example (wf : WF Γ) (h : Has Γ t A) (s : Steps t u) : Has Γ u A := s.preservation wf h
example (h : Has [] t A) : Value t ∨ ∃ u, Step t u := progress h
example (h : infer fuel [] t = .ok A) (s : Steps t u) : Value u ∨ ∃ v, Step u v :=
  infer_safe h s
example (h : check fuel [] t A = .ok ()) (s : Steps t u) : Value u ∨ ∃ v, Step u v :=
  check_safe h s
example : next true t = none ↔ Normal t := next_none_iff t
example (h : Check.compare fuel A B = .mismatch) : ¬ Conv A B := compare_mismatch_correct h

/-- The extra step removes the annotation in the function position. -/
theorem doubleRun :
    Steps (.app (.ann double (arr .nat .nat)) (num 2)) (num 4) :=
  .head (.appFun .annErase) double_two_runs

theorem doubleSafe : Value (num 4) ∨ ∃ u, Step (num 4) u :=
  infer_safe double_two_inferred doubleRun

theorem doubleResult : Has [] (num 4) .nat :=
  doubleRun.preservation .nil (infer_sound double_two_inferred).2

theorem checkSafe : Value zeroPlus ∨ ∃ u, Step zeroPlus u :=
  check_safe zeroPlus_checked .refl

theorem tinyBudget : check 16 [] zeroPlus (.pi .nat motive) = .exhausted :=
  zeroPlus_exhausted

theorem unclassified : ¬ Has [] (.lit true) (.ite (.lit true) .bool (.lit true)) := by
  intro h
  have c := unclassified_target_conv h
  cases c.separation (k := .bool) (l := .univ 0) rfl rfl

-- Execution needs a value for the predecessor. Conversion unfolds immediately.
def delayed : E := .natrec .nat .zero (.var 1) (.succ (.ann .zero .nat))
theorem delayedTyped : infer 12 [] delayed = .ok .nat := rfl
theorem delayedExecution : Step delayed (.natrec .nat .zero (.var 1) (.succ .zero)) :=
  .natrecArg (.succArg .annErase)
theorem delayedConversion : next true delayed = some ⟨.ann .zero .nat, .natrecSucc⟩ := rfl
theorem delayedCannotSkip : ¬ Step delayed (.ann .zero .nat) := by
  intro h
  cases h with | natrecSucc v => cases v

-- A type expression as argument is already a value. Execution never enters a lambda.
theorem typeArgument : Step (.app (.lam (.lit true)) .bool) (.lit true) := .beta .bool
def underLam : E := .lam (.ann .zero .nat)
theorem underLamNoExecution : ¬ Step underLam u := Value.lam.no_step
theorem underLamWhnf : next false underLam = none := rfl
theorem underLamDeep : next true underLam = some ⟨.lam .zero, .lam .annErase⟩ := rfl
theorem underLamNonNormal : ¬ Normal underLam := by
  intro n
  cases (next_none_iff _).mpr n

-- The other non-value components of a pair must run before either projection.
def projected : E := .fst (.pair .zero (.ann .tt .unit))
theorem projectionConversion : next false projected = some ⟨.zero, .fstPair⟩ := rfl
theorem projectionExecution : Step projected (.fst (.pair .zero .tt)) :=
  .fstArg (.pairR .zero .annErase)
theorem projectionCannotSkip : ¬ Step projected .zero := by
  intro h
  cases h with | fstPair _ b => cases b

def moved : E := .transport .unit (.refl .zero) (.ann .tt .unit)
theorem transportConversion : next true moved = some ⟨.ann .tt .unit, .transportRefl⟩ := rfl
theorem transportExecution : Step moved (.transport .unit (.refl .zero) .tt) :=
  .transportArg (.refl .zero) .annErase
theorem transportCannotSkip : ¬ Step moved (.ann .tt .unit) := by
  intro h
  cases h with | transportRefl _ v => cases v

-- The program is closed and syntactically normal, but ill-typed and stuck.
def stuck : E := .app (.lit true) (.lit true)
theorem stuckNormal : Normal stuck := (next_none_iff _).mp rfl
theorem stuckNeither : ¬ (Value stuck ∨ ∃ v, Step stuck v) := by
  rintro (v | ⟨_, s⟩)
  · cases v
  · cases s with
    | appFun d => cases d
    | appArg _ d => cases d

theorem stuckUntypable : ¬ Has [] stuck A := fun h => stuckNeither (progress h)

-- A variable explains the closedness restriction on checker safety.
theorem openAccepted : infer 8 [.bool] (.var 0) = .ok .bool := rfl
theorem openStuck : ¬ (Value (.var 0) ∨ ∃ v, Step (.var 0) v) := by
  rintro (v | ⟨_, s⟩)
  · cases v
  · cases s

-- Failure of synthesis does not exclude declarative typing.
def bare : E := .app (.lam (.var 0)) (.lit true)
theorem bareTyped : Has [] bare .bool :=
  .app (.lam (.pi .bool .bool) (.var .here)) .lit
theorem bareRejected (n : Nat) : infer (n + 2) [] bare = .mismatch := rfl

-- Comparison has three answers. At zero budget both convertible and
-- non-convertible inputs may exhaust.
theorem equalExhausted : Check.compare 0 underLam (.lam .zero) = .exhausted := rfl
theorem equalConvertible : Conv underLam (.lam .zero) := .lam .annErase
theorem equalOk : Check.compare 1 underLam (.lam .zero) = .ok ⟨equalConvertible⟩ := rfl
theorem unequalExhausted : Check.compare 0 (T (.lit true)) (T (.lit false)) = .exhausted := rfl
theorem unequalMismatch : Check.compare 1 (T (.lit true)) (T (.lit false)) = .mismatch := rfl
theorem branchesDistinct : ¬ Conv (T (.lit true)) (T (.lit false)) :=
  compare_mismatch_correct unequalMismatch

-- When the scrutinee is open, deep search still visits the step under two binders.
def openRec : E := .natrec .nat .zero (.ann (.var 1) .nat) (.var 0)
theorem openRecDeep : next true openRec =
    some ⟨.natrec .nat .zero (.var 1) (.var 0), .natrec .refl .refl .annErase .refl⟩ := rfl
theorem openRecHead : next false openRec = none := rfl
theorem openRecNonNormal : ¬ Normal openRec := by
  intro n
  cases (next_none_iff _).mpr n

-- A raw self-application. No typing premise or termination claim for typed terms.
def delta : E := .lam (.app (.var 0) (.var 0))
def omega : E := .app delta delta
theorem loops : Step omega omega := .beta .lam
theorem omegaRedex : next true omega = some ⟨omega, .beta⟩ := rfl
theorem neverFinishes (fuel : Nat) : reduce true fuel omega = .exhausted := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [reduce, omegaRedex]
    change (reduce true fuel omega).bind _ = _
    rw [ih]
    rfl

theorem sameSyntax : Check.compare 0 omega omega = .ok ⟨.refl⟩ := rfl

end Dep.SafetyExamples
