# 19장 풀이

f U0에서 공역 #0은 f를 가리키지 않는다. Π가 바인딩한 매개변수이므로 instantiate의 0번 가지에서 U0이 된다. 람다의 검사에서는 거꾸로 이미 받은 Π의 공역을 몸의 기대 타입으로 넘긴다. 변형으로 depth를 0으로 두면 δ를 전혀 쓰지 않는 U0의 추론도 exhausted다. [전체 Lean 답안](Checker.lean)

## 확인 문제 복기

`head`의 연료가 0일 때 univ 1과 name 0이 같은 응답을 주는가?

`tick`이 줄일 머리 식을 찾지 못하면 `head`는 빈 경로를 반환한다. 별칭에는 δ 단계가 필요해서 같은 연료로는 exhausted가 된다.

```lean
theorem fuelBoundary : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted :=
  ⟨rfl, rfl⟩
```
