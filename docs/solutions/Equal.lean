def afterLabel (n : Nat) := n + 1

example : afterLabel 2 = 3 := rfl

theorem sameLabel (old fresh : Nat) (h : old = fresh) :
    afterLabel old = afterLabel fresh := by
  rw [h]

theorem sameLabelTwice (i j : Nat) (h : i = j) : afterLabel (afterLabel i) = afterLabel (afterLabel j) :=
  sameLabel _ _ (sameLabel _ _ h)
