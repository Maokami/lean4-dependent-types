# 9장 풀이

증인은 bit다. 빈 문맥에서 함수에는 bit → bit의 유도가 있고 인자에는 lit 규칙으로 bit의 유도가 있다. [전체 Lean 답안](./Typing.lean) · [실습](../typing.md)

## 확인 문제 복기

객체언어 항 (λx:bit.x) true의 타입을 유도할 때 `HasType.app`의 두 전제는 무엇인가?

빈 문맥에서 항등 람다의 화살표 타입 유도는 `bitId`, 리터럴 true의 bit 타입 유도는 `HasType.lit`이다. 두 전제의 순서를 바꾸면 함수 자리에 리터럴 유도가 온다.

```lean
theorem applyBitId : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit :=
  .app bitId .lit
```
