# 15장 풀이

(false,true,false)에서 box/box는 operator_iff.mpr에 rfl을 주어 유도한다. box/star와 star/box는 각각 poly_iff.mp와 family_iff.mp를 적용하면 false = true가 필요해 거부된다.

세 플래그가 모두 꺼져 있어도 star/star는 가능하다. 다른 세 쌍은 각 iff의 정방향으로 false = true가 필요하므로 거부된다. 16장은 star/box에 해당하는 의존 가족을 쓰는 Π 규칙으로 이어진다. [전체 Lean 답안](./Cube.lean)

## 확인 문제 복기

operator만 켰을 때 box에서 box로 가는 곱과 box에서 star로 가는 곱 중 어느 쪽이 가능한가?

첫 곱은 operator 필드를 읽고 둘째는 poly 필드를 읽는다. 둘째의 유도를 가정하면 false = true가 나온다.

```lean
theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star :=
  ⟨.operator rfl, fun h => by cases poly_iff.mp h⟩
```
