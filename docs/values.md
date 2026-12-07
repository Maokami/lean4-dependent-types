# 보충 실험 · 두 칸을 더 쓰면 들어갈까?

작업대에 쟁반이 여덟 칸 있다. 두 칸을 예약한 뒤의 사용량을 적는 칸과, 예약이 가능한지 적는 칸이 장부에 따로 있다. 장부의 어느 칸에 식을 쓸 수 있는지 계산 전에 판정해 보자.

## 보조 읽기 · Pie

Pie의 claim은 이름과 기대 타입을 먼저 알리고 define은 그 이름에 항을 붙인다. Lean의 `def nextTray (filled : Nat) : Nat := filled + 2`에서는 콜론 뒤의 결과 타입과 := 뒤의 항을 한 선언에서 확인한다.

[MIT Press 목차](https://mitpress.ublish.com/book/the-little-typer)의 1장(2쪽)에서 식과 타입에 관한 판단을, 2장(32쪽)에서 자연수 계산을 읽는다. 다음 두 식에서 한 칸을 더 세면 값은 무엇이고 타입은 무엇일까?

| Pie | Lean |
| --- | --- |
| `(the Nat (add1 4))` | `(Nat.succ 4 : Nat)` |

둘 다 Nat인 5를 가리킨다. Pie의 the와 Lean의 콜론은 독자가 기대하는 타입을 적는 자리다. Lean에서는 주석을 지워도 Nat.succ의 입력과 결과 타입이 이미 정해져 있다. 먼저 타입을 예상한 뒤 작업 사본에 `#check Nat.succ 4`를 추가해 확인한다. 이어서 `#check (Nat.succ 4 : Bool)`로 결과 타입 조건만 바꾸고 진단을 읽은 뒤 해당 줄을 지운다. 아래 쟁반과 Bool 판정은 원서 개념을 연습하기 위해 추가한 Lean 실험이다.

## 설명

`def nextTray (filled : Nat) : Nat := filled + 2`에서 첫 번째 Nat은 입력 조건이고 두 번째 Nat은 결과 타입이다. Nat에는 0, 1, 2 같은 자연수가 들어간다. filled에 4를 대입하면 본문은 4 + 2가 되고 값은 6이다. 이 계산의 각 단계에는 같은 타입 Nat이 붙는다.

`fits`의 본문은 `decide (nextTray filled ≤ 8)`이다. 괄호 안은 참인지 물을 수 있는 명제다. 자연수의 크기 비교에는 판정 절차가 있어서 decide가 그 결과를 Bool 값 true 또는 false로 돌려준다. 입력 4에서 계산을 끝까지 따라가면 6 ≤ 8이 성립하므로 true를 얻는다.

## 실습

1. [시작 파일](start/Values.lean)을 열고 `cp docs/start/Values.lean Trial1.lean`으로 작업 사본을 만든다. 7칸을 이미 사용 중이라고 하자. nextTray 7과 fits 7 각각에 대해 타입과 값을 먼저 주석에 쓴다.
2. 사본 끝에 두 식 각각의 `#check 식`과 `#eval 식`을 추가한다. `lean Trial1.lean`으로 실행하고 네 예측을 대조한다. 값을 출력하기 위해 어떤 계산이 필요했는지 식 옆에 적는다.
3. 새 줄에 `def tally : Nat := fits 7`을 넣고 다시 실행한다. Lean이 발견한 실제 타입과 장부가 요구하는 타입을 진단에서 순서대로 찾는다. 그 줄에서 호출할 함수를 바꾸어 사용량을 기록하도록 고친다.
4. 변형 문제. 이미 6칸을 사용한 경우 예약 가능 여부를 먼저 예측하고 실행한다. 7칸에서와 다른 값을 얻으면 타입도 바뀌는가?

## 스스로 채점하기

첫 실행에서 네 관찰이 예측과 일치하거나, 틀린 예측의 이유를 설명하면 첫 단계 통과다. 둘째 실행은 종료 코드가 0이 아니어야 한다. 진단의 두 타입과 고친 식의 역할을 말하고 마지막 실행을 오류 없이 마쳐야 한다. [힌트](hints/values.md) · [실행 후 풀이](solutions/values.md) · [다음 단원](slots.md)

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Values`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialValues.lean`에 저장한 사본에서 이어간다.
