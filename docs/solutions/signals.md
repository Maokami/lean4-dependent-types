# 7장 풀이

`probe`에서 바깥 gate를 보존하는 증거는 `Step.test Step.no`다. 이어 `Step.yes`가 첫 후보인 거짓을 고른다. `probe`에서 곧장 거짓으로 가려면 yes나 no가 필요하지만 조건은 gate다. test는 결과의 바깥 gate를 보존하므로 그 결과도 거짓 리터럴과 맞지 않는다.

결정성의 핵심은 두 유도의 마지막 규칙을 맞대 보는 것이다. yes와 test가 겹치려면 참에서 출발한 조건 평가가 있어야 하므로 `literalStops`에 모순이다. no와 test에서도 거짓에 같은 논리를 쓴다. 두 유도의 마지막 규칙이 모두 test이면, 안쪽 조건의 두 도착점은 귀납가정에 따라 같다. 두 유도는 각각 같은 참 가지 y와 같은 거짓 가지 n을 보존하므로 바깥 조건식의 도착점도 같다. 변형 (T ? T : F)의 다음 화면은 T이며 증거는 `Step.yes`다. [전체 Lean 답안](Signals.lean) · [본문](../signals.md)

## 확인 문제 복기

`probe`에서 한 걸음으로 갈 수 있는 임의의 u는 `middle`과 어떤 관계인가?

두 유도가 같은 `probe`에서 출발한다. `lastTick`은 `middle`에서 출발하므로 이 자리에 쓸 수 없다.

```lean
theorem firstTarget (h : Step probe u) : u = middle :=
  deterministic h firstTick
```
