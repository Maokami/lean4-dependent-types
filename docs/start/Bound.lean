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

-- 확인 문제 · 길이가 0에서 1이 되면 위치 0의 검사 결과는 어떻게 달라지는가?
theorem lookupAtZero : (lookupStamp (#v[] : Vector String 0) 0, lookupStamp #v["x"] 0) = (none, some "x") := by
  skip
