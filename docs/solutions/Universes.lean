import Conversion
namespace Core

theorem univNormal (p : Path (.univ i) v) : v = .univ i := by
  cases p with
  | refl => rfl
  | cons s _ => cases s

theorem apart (h : Join Path (.univ i) (.univ j)) : i = j := by
  obtain ⟨v,l,r⟩ := h
  exact E.univ.inj ((univNormal l).symm.trans (univNormal r))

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
  induction h with
  | sort => cases eq; exact .refl
  | conv _ j ih =>
    obtain ⟨w,l,r⟩ := j
    cases comparable (ih eq) l with
    | inl p => cases univNormal p; exact r
    | inr p => exact append r p
  | _ => cases eq

theorem noSelf (i : Nat) : ¬ Has Path Γ (.univ i) (.univ i) := by
  intro h
  have bad := E.univ.inj (univNormal (sortClass h rfl))
  omega

theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) :=
  fun h => by cases apart h

end Core
