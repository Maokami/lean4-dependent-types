# 범위 검사기 풀이

성공 분기의 ⟨i, h⟩는 i를 그대로 담는다. 이 값의 some이 some p라는 가정에서 두 위치를 동일시하면 값 보존 등식이 rfl로 닫힌다. 실패 분기에서 그 가정은 Option의 서로 다른 생성자를 동일시하므로 모순이다. 성공의 충분조건에서는 같은 위치를 존재 명제의 증인으로 주면 된다.

i < n이면 검사 결과는 some이고 n ≤ i는 거짓이다. 반대 가지에서는 검사가 none이고 n ≤ i를 얻는다. 따라서 ↔가 양쪽 가지에서 성립한다. 실패 조건을 엄격한 부등식으로 바꿨다면 n = i = 0에서 왼쪽만 참이다.

세 조회 결과는 some 47, none, none이다. `lookupStamp`는 성공한 위치에서만 get을 실행한다. 합성 정리 `lookup_some`에서는 `lookupStamp`를 펼치고 h로 검사 결과를 some p로 바꾼다. Option.map이 some에 xs.get을 적용해 some (xs.get p)가 되므로 `simp [lookupStamp, h]`가 닫힌다. [프로그램과 네 보편 정리](Bound.lean) · [응용편과 전체 과정](../curriculum.md)

## 확인 문제 복기

길이가 0에서 1이 되면 위치 0의 검사 결과는 어떻게 달라지는가?

검사는 위치가 길이보다 작은지 본다. 0 < 0은 거짓이고 0 < 1은 참이므로 같은 위치에서도 두 결과가 갈린다.

```lean
theorem lookupAtZero : (lookupStamp (#v[] : Vector String 0) 0, lookupStamp #v["x"] 0) = (none, some "x") :=
  rfl
```
