# 보충 실험 풀이

7 + 2는 9이므로 nextTray 7은 Nat이고 값은 9다. 9 ≤ 8이 성립하지 않으므로 fits 7은 Bool이고 값은 false다. tally에 fits 7을 쓰면 실제 Bool을 기대 타입 Nat에 맞출 수 없어 Type mismatch가 난다. 사용량을 기록하려면 오른쪽을 nextTray 7로 바꾼다. 입력을 6으로 바꾸면 8 ≤ 8이 성립하므로 fits 6은 true다. 함수의 결과 타입은 여전히 Bool이다.

[검산 파일](Values.lean)을 루트에서 `lean docs/solutions/Values.lean`으로 실행한다. 마지막 두 example은 등식 양변의 계산 결과가 같아서 rfl로 확인된다. [5장으로](../slots.md)
