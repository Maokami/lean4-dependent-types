theorem sameLabelTwice (i j : Nat) (h : i = j) : afterLabel (afterLabel i) = afterLabel (afterLabel j) := by
  cases h; rfl
