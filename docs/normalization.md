# 13. 값에 도달하는 닫힌 항

11장의 safe는 실행 중 막힘을 배제한다. 몇 걸음을 걸어야 값이 나오는지 알려면 별도의 논증이 필요하다. P §4.2.5와 T §12.1에서 타입에 대한 재귀를 찾아본다. [판본과 절](curriculum.md#object)

## 계산과 유도

(λx:bit.x) true는 β 한 걸음 뒤 true다. 함수 타입의 항이 값에 도달한다는 사실만 가지고는 그 함수의 적용이 끝날지 알 수 없다. Good은 bit에서는 리터럴 도달, A→B에서는 값 도달과 모든 좋은 A 값에 적용했을 때의 Good B를 함께 요구한다.

## 독립 실습

[시작 파일](start/Normalization.lean)을 TrialNormalization.lean으로 복사한다. fundamental에서 임의의 문맥을 좋은 항으로 채우는 σ를 받는다. gate에서는 조건이 도달한 리터럴을 따르고, app에서는 함수와 인자의 유한 경로를 먼저 잇는다. lam에서는 extend로 방금 받은 인자를 0번에 넣고 plug_lift로 β 결과를 맞춘다. normalize에서 빈 문맥에 특수화한다.

`python3 tools/grade.py Normalization TrialNormalization.lean`으로 확인한다. 본문 안에 축약 가능한 식을 가진 람다가 값에 도달하려면 몇 걸음이 필요한가? [단서](hints/normalization.md) · [풀이](solutions/normalization.md)
