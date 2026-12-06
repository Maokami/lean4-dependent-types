axiom expectedCheckpoint (xs : List Nat) (n : Nat) : labels (xs ++ [n]) = labels xs + 1

run_cmd checkCheckpoint `labelsSnoc `expectedCheckpoint
