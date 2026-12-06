variable {Seal Barcode Signed : Prop}

theorem admit (record : Seal ∧ (Barcode ∨ Signed)) (stamp : Barcode → Signed) :
    Seal ∧ Signed := by
  skip
