axiom expectedCheckpoint : readStamp longer ⟨2, by decide⟩ = 47

run_cmd checkCheckpoint `previousLast `expectedCheckpoint
