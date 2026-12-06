def checkedSlot (n i : Nat) : Option (Fin n) :=
  ?_

theorem checked_value {n i : Nat} {p : Fin n} (h : checkedSlot n i = some p) :
    p.val = i := by
  skip

theorem checked_exists {n i : Nat} (h : i < n) :
    ∃ p, checkedSlot n i = some p := by
  skip

theorem checked_none (n i : Nat) : checkedSlot n i = none ↔ n ≤ i := by
  skip

def lookupStamp {α : Type} {n : Nat} (xs : Vector α n) (i : Nat) : Option α :=
  ?_

theorem lookup_some {α : Type} {n i : Nat} (xs : Vector α n) {p : Fin n}
    (h : checkedSlot n i = some p) : lookupStamp xs i = some (xs.get p) := by
  skip

#eval lookupStamp #v[11, 23, 47] 2
#eval lookupStamp #v[11, 23, 47] 3
#eval lookupStamp (#v[] : Vector Nat 0) 0
