# 11장 풀이

이 값 우선 전략에서는 람다 자체가 값이다. 적용할 때 몸이 노출된다. `safe`는 어떤 유한 경로 끝에서도 막히지 않음을 말하며 값에 이르는 유한 경로의 존재는 13장의 과제다. [전체 Lean 답안](./Safety.lean) · [실습](../safety.md)

## 확인 문제 복기

항등 함수에 true를 넣은 뒤 남는 항은 어떤 유도를 물려받는가?

인자가 값이어서 β 단계가 성립하고 본문의 0번이 true로 치환된다. `preservation`은 이 한 단계와 출발점의 타입 유도를 받는다.

```lean
theorem betaBit (h : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit) : HasType [] (.lit true) .bit :=
  preservation (.beta .lit) h
```
