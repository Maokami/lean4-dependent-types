import DTBook.Demo.Ch11
import DTBook.Demo.Ch08

namespace Dep

/-! ## Normal forms for conversion -/

/-- No redex at any position. This is a syntactic property, even for a
self-reproducing redex whose contraction gives the same term. -/
def Normal : E → Prop
  | .var _ | .univ _ | .bool | .lit _ | .nat | .zero | .unit | .tt | .empty => True
  | .pi a b | .sigma a b | .pair a b | .absurd a b => Normal a ∧ Normal b
  | .lam b | .refl b | .succ b => Normal b
  | .app f a => (∀ b, f ≠ .lam b) ∧ Normal f ∧ Normal a
  | .ite c t e => c ≠ .lit true ∧ c ≠ .lit false ∧ Normal c ∧ Normal t ∧ Normal e
  | .elim P c t e => c ≠ .lit true ∧ c ≠ .lit false ∧ Normal P ∧ Normal c ∧ Normal t ∧ Normal e
  | .fst p | .snd p => (∀ a b, p ≠ .pair a b) ∧ Normal p
  | .id A a b => Normal A ∧ Normal a ∧ Normal b
  | .transport P h r => (∀ a, h ≠ .refl a) ∧ Normal P ∧ Normal h ∧ Normal r
  | .ann .. => False
  | .natrec P z s n => n ≠ .zero ∧ (∀ k, n ≠ .succ k) ∧ Normal P ∧ Normal z ∧ Normal s ∧ Normal n

namespace Check

theorem next_none_iff (t : E) : next true t = none ↔ Normal t := by
  induction t using next.induct true <;> simp_all [Normal, next]

end Check

theorem Normal.par_eq (n : Normal t) (p : Par t u) : t = u := by
  induction p with
  | var | univ | lit | bool | nat | unit | empty | zero | tt => rfl
  | pi _ _ a b | sigma _ _ a b | pair _ _ a b | absurd _ _ a b =>
    rw [a n.1, b n.2]
  | lam _ a | refl _ a | succ _ a => rw [a n]
  | app _ _ f a => rw [f n.2.1, a n.2.2]
  | ite _ _ _ c t e =>
    obtain ⟨_, _, hc, ht, he⟩ := n
    rw [c hc, t ht, e he]
  | elim _ _ _ _ p c t e =>
    obtain ⟨_, _, hp, hc, ht, he⟩ := n
    rw [p hp, c hc, t ht, e he]
  | fst _ a | snd _ a => rw [a n.2]
  | id _ _ _ a b c => rw [a n.1, b n.2.1, c n.2.2]
  | transport _ _ _ p h r =>
    obtain ⟨_, hp, hh, hr⟩ := n
    rw [p hp, h hh, r hr]
  | natrec _ _ _ _ p z s k =>
    obtain ⟨_, _, hp, hz, hs, hk⟩ := n
    rw [p hp, z hz, s hs, k hk]
  | ann | annErase => cases n
  | beta | transportRefl => exact (n.1 _ rfl).elim
  | iteTrue | elimTrue | natrecZero => exact (n.1 rfl).elim
  | iteFalse | elimFalse => exact (n.2.1 rfl).elim
  | fstPair | sndPair => exact (n.1 _ _ rfl).elim
  | natrecSucc => exact (n.2.1 _ rfl).elim

theorem Normal.path_eq (n : Normal t) (p : ParStar t u) : t = u := by
  induction p with
  | refl => rfl
  | head h _ ih =>
    cases n.par_eq h
    exact ih n

theorem Normal.unique (na : Normal a) (nb : Normal b) (h : Conv a b) : a = b := by
  obtain ⟨_, p, q⟩ := h.join
  exact (na.path_eq p).trans (nb.path_eq q).symm

/-! ## What a completed comparison guarantees -/

namespace Check

/-- Exhaustion is the only way the traversal can fail to deliver a stopped term. -/
theorem reduce_outcome (deep : Bool) (fuel : Nat) (t : E) :
    reduce deep fuel t = .exhausted ∨
      ∃ r, reduce deep fuel t = .ok r ∧ next deep r.val = none := by
  induction fuel generalizing t with
  | zero =>
    rw [reduce]
    cases h : next deep t with
    | none => exact .inr ⟨_, rfl, h⟩
    | some r => exact .inl rfl
  | succ n ih =>
    rw [reduce]
    cases h : next deep t with
    | none => exact .inr ⟨_, rfl, h⟩
    | some r =>
      obtain ⟨u, c⟩ := r
      rcases ih u with e | ⟨⟨v, d⟩, e, stop⟩
      · simp only [e]; exact .inl rfl
      · simp only [e]; exact .inr ⟨⟨v, .trans c d⟩, rfl, stop⟩

theorem reduce_normal {r : {u // Conv t u}} (h : reduce true fuel t = .ok r) :
    Normal r.val := by
  rcases reduce_outcome true fuel t with e | ⟨s, e, stopped⟩
  · rw [h] at e; cases e
  · rw [h] at e
    cases e
    exact (next_none_iff _).mp stopped

theorem reduced_eq_iff {m n : Nat} {r : {a // Conv A a}} {s : {b // Conv B b}}
    (ha : reduce true m A = .ok r) (hb : reduce true n B = .ok s) :
    r.val = s.val ↔ Conv A B := by
  constructor
  · intro e
    exact .trans r.property (.symm (e.symm ▸ s.property))
  · intro c
    exact (reduce_normal ha).unique (reduce_normal hb)
      (.trans (.symm r.property) (.trans c s.property))

/-- A definite mismatch from comparison rules out conversion, even on open raw terms. -/
theorem compare_mismatch_correct (h : compare fuel A B = .mismatch) : ¬ Conv A B := by
  intro c
  unfold compare at h
  split at h
  · cases h
  · rcases reduce_outcome true fuel A with e | ⟨⟨a, p⟩, e, _⟩
    · rw [e] at h; cases h
    rcases reduce_outcome true fuel B with d | ⟨⟨b, q⟩, d, _⟩
    · rw [e, d] at h; cases h
    have eq : a = b := (reduced_eq_iff e d).mpr c
    subst b
    rw [e, d] at h
    simp [Bind.bind, Result.bind] at h

/-- Conditional converse. Nothing here asserts that a budget suffices. -/
theorem compare_mismatch_iff (he : compare fuel A B ≠ .exhausted) :
    compare fuel A B = .mismatch ↔ ¬ Conv A B := by
  refine ⟨compare_mismatch_correct, ?_⟩
  intro nc
  cases h : compare fuel A B with
  | ok r => exact (nc r.proof).elim
  | exhausted => exact (he h).elim
  | mismatch => rfl

end Check

end Dep
