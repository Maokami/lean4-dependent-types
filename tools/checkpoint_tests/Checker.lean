theorem fuelBoundary : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted := by
  constructor <;> rfl
