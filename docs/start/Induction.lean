def labels : List Nat → Nat
  | [] => ?_
  | _ :: tail => ?_

#eval labels [80, 80, 0]

theorem labels_join (xs ys : List Nat) :
    labels (xs ++ ys) = labels xs + labels ys := by
  skip
