def labels : List Nat → Nat
  | [] => 0
  | _ :: tail => (labels tail).succ

#eval labels [80, 80, 0]

theorem labels_join (xs ys : List Nat) :
    labels (xs ++ ys) = labels xs + labels ys := by
  induction xs with
  | nil => simp [labels]
  | cons x tail ih =>
    simp only [List.cons_append, labels, ih, Nat.succ_add]

theorem labelsSnoc (xs : List Nat) (n : Nat) : labels (xs ++ [n]) = labels xs + 1 :=
  labels_join xs [n]
