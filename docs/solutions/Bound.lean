def checkedSlot (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none

theorem checked_value {n i : Nat} {p : Fin n} (h : checkedSlot n i = some p) :
    p.val = i := by
  unfold checkedSlot at h
  split at h
  · cases h
    rfl
  · contradiction

theorem checked_exists {n i : Nat} (h : i < n) :
    ∃ p, checkedSlot n i = some p := by
  exact ⟨⟨i, h⟩, by simp [checkedSlot, h]⟩

theorem checked_none (n i : Nat) : checkedSlot n i = none ↔ n ≤ i := by
  by_cases h : i < n
  · simp [checkedSlot, h, Nat.not_le_of_lt h]
  · simp [checkedSlot, h, Nat.le_of_not_lt h]

def lookupStamp {α : Type} {n : Nat} (xs : Vector α n) (i : Nat) : Option α :=
  (checkedSlot n i).map xs.get

theorem lookup_some {α : Type} {n i : Nat} (xs : Vector α n) {p : Fin n}
    (h : checkedSlot n i = some p) : lookupStamp xs i = some (xs.get p) := by
  simp [lookupStamp, h]

#eval lookupStamp #v[11, 23, 47] 2
#eval lookupStamp #v[11, 23, 47] 3
#eval lookupStamp (#v[] : Vector Nat 0) 0

theorem lookupAtZero : (lookupStamp (#v[] : Vector String 0) 0, lookupStamp #v["x"] 0) = (none, some "x") :=
  rfl
