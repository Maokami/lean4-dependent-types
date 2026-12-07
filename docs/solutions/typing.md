# 9장 풀이

증인은 bit다. 빈 문맥에서 함수에는 bit → bit의 유도가 있고 인자에는 lit 규칙으로 bit의 유도가 있다. [전체 Lean 답안](./Typing.lean) · [실습](../typing.md)

## 확인 문제 복기

`bitId`에 true를 적용하면 마지막 규칙에 필요한 두 전제는 무엇인가?

함수 전제는 bit에서 bit로 가는 화살표이고 인자 전제는 bit다. 두 전제의 순서를 바꾸면 함수 자리에 리터럴 유도가 온다.

```lean
theorem applyBitId : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit :=
  .app bitId .lit
```
