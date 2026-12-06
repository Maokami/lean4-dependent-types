# 12장 풀이

none이다. 한 경로의 도착값을 알아도 정적 규칙은 두 후보 모두 같은 타입임을 요구한다. [전체 Lean 답안](./Inference.lean) · [실습](../inference.md)

## 확인 문제 복기

거짓 조건의 선택되지 않는 가지에 함수를 넣으면 추론은 성공하는가?

실행은 오른쪽 가지를 택하지만 타입 추론은 양쪽 가지를 검사한다. 화살표와 bit 사이의 불일치로 none이 된다.

```lean
theorem mixedBranches : infer [] (.gate (.lit false) (.lam .bit (.var 0)) (.lit true)) = none :=
  rfl
```
