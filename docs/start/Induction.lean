def labels : List Nat → Nat
  | [] => ?_
  | _ :: tail => ?_

#eval labels [80, 80, 0]

theorem labels_join (xs ys : List Nat) :
    labels (xs ++ ys) = labels xs + labels ys := by
  skip

-- 확인 문제 · 새 라벨의 숫자를 0으로 바꾸면 증가량도 바뀌는가?
theorem labelsSnoc (xs : List Nat) (n : Nat) : labels (xs ++ [n]) = labels xs + 1 := by
  skip
