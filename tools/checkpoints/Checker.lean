open Core

axiom expectedCheckpoint : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted

run_cmd checkCheckpoint `Core.fuelBoundary `expectedCheckpoint
