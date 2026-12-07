# 7장 단서

`firstTick`의 출발점에서 바깥 조건은 gate다. 우선 `apply Step.test`로 남는 목표를 읽는다. 반면 `lastTick`의 조건은 이미 리터럴이다.

부정을 증명할 때 `intro h`로 유도 하나를 가정한다. `cases h`는 목표에 맞지 않는 출발·도착 인덱스의 가지를 지운다. 결정성에서는 `induction left generalizing v`로 시작해 각 가지에서 right를 분해한다. 리터럴에서 출발하는 `Step` 가정이 남으면 `literalStops`를 떠올리자. [실습](../signals.md)
