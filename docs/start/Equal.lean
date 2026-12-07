def afterLabel (n : Nat) := n + 1

example : afterLabel 2 = 3 := rfl

theorem sameLabel (old fresh : Nat) (h : old = fresh) :
    afterLabel old = afterLabel fresh := by
  skip

-- 확인 문제 · 입력이 변수일 때 계산만으로 두 결과가 같아지는가?
theorem sameLabelTwice (i j : Nat) (h : i = j) : afterLabel (afterLabel i) = afterLabel (afterLabel j) := by
  skip
