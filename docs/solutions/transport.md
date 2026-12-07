# 10장 풀이

0번 조회는 치환할 인자의 타입을 지정한다. 필요한 유도는 빈 문맥에서 lit true : bit다. 후속자 조회는 꼬리 문맥으로 돌아간다. [전체 Lean 답안](./Transport.lean) · [실습](../transport.md)

## 확인 문제 복기

bit 하나인 문맥 앞에 함수 타입을 넣으면 원래 변수의 인덱스는 얼마인가?

항에 `rename Nat.succ`를 적용해 자유 변수 번호를 하나씩 올린다. `weaken`은 원래 유도에서 이렇게 바꾼 항의 타입 유도를 얻는다. 확장 뒤 0번 변수의 타입은 `bit → bit`이다. 원래 변수가 가리키던 `bit` 바인딩은 이제 1번에 있다.

```lean
theorem weakenBit : HasType [.arr .bit .bit, .bit] (.var 1) .bit :=
  weaken (HasType.var (i := 0) (by rfl))
```
