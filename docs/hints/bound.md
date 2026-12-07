# 범위 검사기 힌트

- 값 보존에서 `unfold checkedSlot at h` 다음 `split at h`를 시도한다. 참이면 `cases h`로 결과 위치를 동일시하고, 거짓이면 가정 자체가 모순이다.
- 성공 증인의 타입은 Fin n이다. 명시적으로 번호와 경계 증명을 짝지어 넣고 `simp [checkedSlot, h]`로 등식을 검사한다.
- 실패 정리에서는 `by_cases h : i < n`으로 가정을 나눈다. `Nat.not_le_of_lt`와 `Nat.le_of_not_lt`의 타입을 #check로 먼저 본다.
- 조회에는 Option.map을 쓰면 실패를 그대로 전달할 수 있다.
- 합성 정리에서는 xs와 p를 그대로 둔다. `lookupStamp`를 펼친 뒤 검사 결과가 나타난 자리를 가정 h로 바꾸면 Option.map은 어느 생성자에서 계산될까?

[실습으로](../bound.md)
