variable {Seal Barcode Signed : Prop}

theorem acceptRecord (record : Seal ∧ (Barcode ∨ Signed)) (stamp : Barcode → Signed) :
    Seal ∧ Signed := by
  obtain ⟨mark, channel⟩ := record
  cases channel with
  | inl code => exact ⟨mark, stamp code⟩
  | inr signature => exact ⟨mark, signature⟩

theorem signedReceipt (s : Seal) (sig : Signed) (stamp : Barcode → Signed) : Signed :=
  (acceptRecord (record := ⟨s, Or.inr sig⟩) (stamp := stamp)).2
