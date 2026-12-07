# 18장 풀이

두 경로 모두 빈 경로여야 하므로 공통 항이면 2 = 3이다. 따라서 불가능하다. 19장은 이러한 우주와 Π 판단을 제한된 연료로 검사한다. [전체 Lean 답안](./Universes.lean)

## 확인 문제 복기

univ 1과 univ 2 사이에 공통 축약 결과가 있다면 어떤 자연수 등식이 필요한가?

두 우주는 모두 정규형이라 `apart`가 수준 1 = 2를 준다. 1과 2는 모두 succ로 시작한다. succ의 단사성을 적용하면 0 = 1이 되고, 여기서 zero와 succ가 충돌한다.

```lean
theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) :=
  fun h => by cases apart h
```
