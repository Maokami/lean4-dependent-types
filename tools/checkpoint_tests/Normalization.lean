theorem literalHalts : ∃ v, Steps (.lit true) v ∧ Value v := by
  exact ⟨_, Steps.refl, Value.lit⟩
