variable {Scanned Packed Sent : Prop}

theorem dispatchTerm : (Packed → Sent) → (Scanned → Packed) → Scanned → Sent :=
  fun ship pack scan => ship (pack scan)

theorem dispatchSteps : (Packed → Sent) → (Scanned → Packed) → Scanned → Sent := by
  intro ship pack scan
  apply ship
  apply pack
  exact scan

theorem dispatchReceipt {A B C D : Prop} (f : A → B) (g : B → C) (receipt : C → D) (a : A) : D :=
  receipt (dispatchTerm g f a)
