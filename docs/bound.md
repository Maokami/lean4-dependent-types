# 6. 외부에서 받은 위치를 한 번만 검사하기

**시작 파일을 열기 전에** 빈 문자열 벡터와 한 칸짜리 벡터에서 같은 위치를 조회한다. 길이가 0에서 1이 되면 위치 0의 검사 결과는 어떻게 달라지는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/10)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

도장 수집기에 사용자가 입력한 위치 i가 도착했다. 길이를 n으로 고정하면 필요한 변환은 `Nat → Option (Fin n)`이다. some에 든 위치로는 안전하게 조회할 수 있고 none이면 호출자에게 실패를 돌려준다. 원서 §6.4.6–8의 선택값·벡터·유한 집합과 §8.1.10의 의존 함수를 결합한 자체 프로그램이다. [원서 위치](sources.md)

길이 3에 2가 들어오면 2 < 3의 증빙과 번호 2를 묶어 반환해야 한다. 3이 들어오면 3 < 3이 성립하지 않아 none이다. **단순히 Fin 3에 속하는 값 하나를 골랐다는 사실만으로는 충분하지 않다.** 예컨대 매번 위치 0을 돌려주면 조회는 안전해도 요청한 도장을 읽지 못한다. 그래서 값 보존, 성공의 충분조건, 실패의 정확한 범위를 각각 명시한다.

`lookup_some`에서는 `checkedSlot n i = some p`, 즉 검사가 성공해 위치 p를 돌려주었다고 가정한다. 조회 함수는 그 위치로 벡터를 읽으므로, 결과의 값까지 추적할 수 있다.

## 가정을 나누는 전술 연습

참이면 8을, 거짓이면 0을 적는 표가 있다. 값이 8이라고 주어졌을 때 원래 표시를 복원해 보자. `unfold ... at h`는 가정의 정의를 펼치고, `split at h`는 그 안의 조건식이 택할 두 가지를 연다. 각 줄 뒤 편집기의 목표 창에서 새로 생긴 가정을 읽는다.

```lean
def ink (marked : Bool) : Nat := if marked then 8 else 0

example (marked : Bool) (h : ink marked = 8) : marked = true := by
  unfold ink at h
  split at h
  · assumption
  · contradiction

example (k : Nat) (h : some k = some 8) : k = 8 := by
  cases h
  rfl

example (P : Prop) [Decidable P] : P ↔ (if P then True else False) := by
  constructor
  · intro hp
    simp [hp]
  · intro flag
    by_cases hp : P
    · exact hp
    · simp [hp] at flag
```

`contradiction`은 함께 성립할 수 없는 가정에서 가지를 닫는다. `cases h`는 등식으로 동일시된 값을 대입한다. ↔ 목표에서 `constructor`는 정방향과 역방향을 만든다. `by_cases hp : P`는 P와 ¬P를 나눈다. 마지막 `simp [hp] at flag`에서 거짓 가정이 어떻게 드러나는지 확인한다.

## 독립 실습

1. [시작 파일](start/Bound.lean)을 TrialBound.lean으로 복사한다. 채점에서 참조할 이름은 checkedSlot, checked_value, checked_exists, checked_none, lookupStamp, lookup_some이다. `checkedSlot`에서 `if h : i < n then ... else ...`를 사용한다. 참 분기의 h는 Fin의 증명 필드에 넣을 수 있다. 원자료 i로 some을, 경계 밖에서는 none을 만든다.
2. `checked_value`에서 성공 결과 p의 번호가 원래 i임을 보인다. 참 분기에서는 두 some의 내용이 같다는 가정을 이용한다. 거짓 분기에서 none이 some과 같을 수 있는지 확인한다.
3. `checked_exists`에서는 h가 있는 상황에서 성공 결과를 **실제로 하나 만들어** 제시한다. `∃ p, ...`에는 증인 p와 그에 대한 등식 증명이 모두 필요하다.
4. `checked_none`의 ↔는 두 방향을 요구한다. i < n인 경우와 그 밖의 경우에 좌우가 각각 어떤 진릿값을 갖는지 표로 쓴다. 경계 조건의 ≤를 <로 바꾸면 어떤 가장 작은 입력에서 깨지는가?
5. `lookupStamp`는 checkedSlot의 some에만 xs.get을 적용한다. 주어진 세 #eval에서 정상·끝 경계·빈 입력 결과를 예측한다.
6. `lookup_some`에서 임의의 xs, i, p를 다룬다. 검사의 결과가 some p라고 주어지면 조회 결과가 바로 그 위치 xs.get p를 담는다는 등식을 증명한다. 다른 방식으로 조회를 구현해도 같은 계약을 만족해야 한다. 증명 뒤 `python3 tools/grade.py Bound TrialBound.lean`으로 실행한다.

통과 후 반례 실험. 성공 분기에 원래 i 대신 0을 넣으면 어떤 정리가 가장 먼저 거부해야 하는지, 길이 3과 입력 2로 설명한다. 다음 과제는 검사가 none인 경우에도 조회가 none임을 증명하는 것이다. lookup_some을 증명할 때 사용한 가정과 새로 필요한 가정을 비교하자. [힌트](hints/bound.md) · [풀이](solutions/bound.md) · [응용편 진입 안내](curriculum.md)

## 확인 문제 채점과 복기

작업본 끝의 `lookupAtZero` 정리를 완성한다. `python3 tools/grade.py Bound TrialBound.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/bound.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Bound`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialBound.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Bound .workbook/browser/TrialBound.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
