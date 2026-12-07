theorem labelsSnoc (xs : List Nat) (n : Nat) : labels (xs ++ [n]) = labels xs + 1 := by
  exact labels_join xs [n]
