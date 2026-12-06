# 13장 풀이

0걸음이다. Value.lam은 몸에 전제를 두지 않는다. 목표는 이 값 우선 전략에서의 약정규화다. 다음 장의 다형 함수에는 타입 추상화가 하나 더 생긴다. [전체 Lean 답안](./Normalization.lean)

## 확인 문제 복기

이미 값인 true에도 정규화 결론이 요구하는 경로가 있는가?

값에 도달하는 경로는 길이 0도 허용한다. 목표의 존재 증인은 true 리터럴이고 Steps.refl과 Value.lit가 그 이유다.

```lean
theorem literalHalts : ∃ v, Steps (.lit true) v ∧ Value v :=
  normalize (HasType.lit (b := true))
```
