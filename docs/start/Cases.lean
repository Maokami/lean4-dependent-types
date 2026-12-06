variable {Seal Barcode Signed : Prop}

theorem acceptRecord (record : Seal ∧ (Barcode ∨ Signed)) (stamp : Barcode → Signed) :
    Seal ∧ Signed := by
  skip
