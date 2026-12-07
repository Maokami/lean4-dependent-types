# 2. 접수 기록의 두 경로

**시작 파일을 열기 전에** 접수 증빙에서 서명만 꺼낸다. 서명으로 접수한 기록에서도 바코드 증빙이 필요한가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/3)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

접수 기록에는 봉인 증빙과, 바코드 또는 서명 증빙이 들어 있다. 바코드를 서명으로 바꿀 규칙이 있으면 어느 경로로 접수했든 봉인과 서명을 함께 돌려줄 수 있을까? 선독은 §2.2.3–5다. §2.2.4의 논리곱·논리합 규칙에 집중한다. [원서 위치](sources.md)

`h : A ∧ B`이면 `h.1`은 A, `h.2`는 B의 증빙이다. 반대로 `a : A`와 `b : B`로 `⟨a, b⟩ : A ∧ B`를 만든다. 직접 입력할 때는 `∧`, `⟨`, `⟩`를 여기서 복사해도 된다. 증빙을 만드는 방향을 **도입**, 주어진 증빙에서 정보를 꺼내 쓰는 방향을 **제거**라 한다. `A ∨ B`는 `Or.inl a`나 `Or.inr b` 한쪽만 담는다. 어느 쪽인지 모르는 증빙에서 같은 결론을 얻으려면 두 경로 모두 결론에 도착해야 한다.

`Barcode ∨ Signed`는 두 명제가 동시에 참일 가능성도 허용한다. 주어진 증명을 경우로 나누면 각 가지에서 쓸 수 있는 가정이 달라진다. 어느 가지에서든 봉인 증명은 원래 기록의 첫 성분에서 얻는다.

## 낯선 문법으로 작은 목표 풀기

두 창구 중 한 곳에서 A 입장권을 받았다. 어느 창구였는지는 모른다. 어느 창구인지에 따라 분기하되, 두 경우 모두 목표 A를 채워야 한다. 아래 예제를 빈 Lean 파일에서 실행하고 두 번째 가지를 지워 어떤 오류가 생기는지 확인한다.

```lean
example {A : Prop} (window : A ∨ A) : A := by
  cases window with
  | inl leftTicket => exact leftTicket
  | inr rightTicket => exact rightTicket

example {A B : Prop} (pair : A ∧ B) : A := by
  obtain ⟨firstTicket, _⟩ := pair
  exact firstTicket
```

첫 예제에서 각각의 이름은 그 가지 안에서만 쓴다. 두 번째 예제에서는 포장된 증빙을 동시에 꺼낸다. 밑줄은 이번에 사용할 필요가 없는 성분이다.

## 독립 실습

[시작 파일](start/Cases.lean)을 `TrialCases.lean`으로 복사한다. record의 왼쪽과 오른쪽 타입을 써 보고, 오른쪽이 왼쪽 생성자인 경우와 오른쪽 생성자인 경우의 종착지를 각각 그린다. 예컨대 이미 서명이 들어온 경로에서는 변환 규칙을 쓸 필요가 없다. 정리 이름 `acceptRecord`와 인자 순서 `record`, `stamp`를 유지한다. skip을 지우고 두 경로를 구현한다. `obtain`으로 꺼낸 봉인 증빙에는 `mark` 같은 이름을 붙인다. 소문자 `seal`은 Lean 4.36의 예약어다. 출력 목표의 왼쪽 증빙이 어디서 왔는지도 주석에 적는다.

`python3 tools/grade.py Cases TrialCases.lean`으로 검사한다. 완성 후 한 분기만 삭제하고 다시 실행해 누락된 생성자 이름을 찾는다. 실험을 되돌린 뒤 어떤 줄이 ∧ 도입, 어떤 줄이 ∨ 제거인지 가리킬 수 있으면 통과다. [힌트](hints/cases.md) · [풀이](solutions/cases.md) · [3장](equal.md)

## 확인 문제 채점과 복기

작업본 끝의 `signedReceipt` 정리를 완성한다. `python3 tools/grade.py Cases TrialCases.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/cases.md)와 예측을 대조해 결과를 설명한다. 서명만 반환해도 목표는 성립한다. 이슈에는 acceptRecord를 거치는 방법에서 결과의 어느 성분을 선택하는지, 바코드로 접수되면 무엇이 달라지는지도 적는다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Cases`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialCases.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Cases .workbook/browser/TrialCases.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
