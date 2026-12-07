import Conversion
namespace Core

theorem univNormal (p : Path (.univ i) v) : v = .univ i := by
  skip

theorem apart (h : Join Path (.univ i) (.univ j)) : i = j := by
  skip

theorem higher : Has Path [] (.univ i) (.univ (i+1)) := .sort

-- A sort can only acquire types in the conversion class of its successor.
private theorem red_unique (h : Red a b) (k : Red a c) : b = c := by
  induction h generalizing c <;> cases k <;> first
    | rfl
    | solve_by_elim [congrArg]
    | exact False.elim (show False by cases ‹Red (.lam _) _›)

private theorem comparable (p : Path a b) (q : Path a c) : Path b c ∨ Path c b := by
  induction p generalizing c with
  | refl => exact .inl q
  | cons h _ ih =>
    cases q with
    | refl => exact .inr (.cons h ‹_›)
    | cons k rest => cases red_unique h k; exact ih rest

private theorem append (p : Path a b) (q : Path b c) : Path a c := by
  induction p with
  | refl => exact q
  | cons s _ ih => exact .cons s (ih q)

private theorem sortClass (h : Has Path Γ t A) (eq : t = .univ i) : Path A (.univ (i+1)) := by
  skip

theorem noSelf (i : Nat) : ¬ Has Path Γ (.univ i) (.univ i) := by
  skip

-- 확인 문제 · univ 1과 univ 2 사이에 공통 축약 결과가 있다면 어떤 자연수 등식이 필요한가?
theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) := by
  skip

end Core
