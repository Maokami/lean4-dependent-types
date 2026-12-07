variable {Scanned Packed Sent : Prop}

-- 출고 규칙(Packed이면 Sent), 포장 규칙(Scanned이면 Packed), 스캔 증빙 순으로
-- 받아 출고 증빙을 돌려준다. 먼저 명제를 쓴 뒤 증명 항을 채운다.
theorem dispatchTerm : ?_ := ?_

-- 같은 명제를 작성하고 이번에는 전술로 증명한다.
theorem dispatchSteps : ?_ := by
  skip

-- 확인 문제 · 출고 증명을 영수증 발급 규칙에 건넨다. 이 규칙은 어느 명제의 증명을 받는가?
theorem dispatchReceipt {A B C D : Prop} (f : A → B) (g : B → C) (receipt : C → D) (a : A) : D := by
  skip
