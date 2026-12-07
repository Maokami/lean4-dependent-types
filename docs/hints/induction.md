# 묶음 세기 힌트

`induction xs with` 아래의 가지 이름은 `nil`과 `cons x tail ih`다. 빈 경우 `simp [labels]`로 시작한다. cons에서는 `List.cons_append`로 왼쪽을 펼친 뒤 `labels` 정의와 ih를 적용한다. 오른쪽 덧셈에서 successor를 바깥으로 꺼내는 보조정리는 `Nat.succ_add`다. [실습으로](../induction.md)
