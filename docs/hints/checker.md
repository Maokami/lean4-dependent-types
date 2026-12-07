# 19장 단서

`tick` t가 u와 s : Red t u를 돌려주면, u에서 재귀 호출이 성공하면 그 결과는 v와 p : Path u v다. 두 증거는 중간 항 u를 공유하므로 Path.cons s p가 바로 Path t v다. `synth`의 적용 가지에서는 `match eq : form with`로 모양의 등식을 남기면 함수 타입이 Π에 도달한 경로를 conv로 옮길 수 있다. PLift.down은 성공 결과에 든 명제의 증거를 꺼낸다. [실습](../checker.md)
