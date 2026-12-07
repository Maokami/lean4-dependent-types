# 7. 조건 신호 하나를 한 걸음 읽기

**시작 파일을 열기 전에** 조건 신호에서 허용된 첫 도착점을 결정성으로 식별한다. probe에서 한 걸음으로 갈 수 있는 임의의 u는 middle과 어떤 관계인가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/11)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

두 갈래 선로의 표시판이 한 번 깜빡일 때 조건 하나를 읽는다. 조건 자체가 다른 표시판이라면 먼저 안쪽 조건을 처리한다. 한 번 깜빡인 다음 화면을 그려 보고, 같은 화면에서 서로 다른 다음 화면이 나올 수 있는지 증명해 보자.

4장에서 목록의 생성자로 귀납했고 6장에서 검사 결과에 따라 분기했다. 이번에는 실행 규칙을 적용한 **유도**에 귀납한다. Mimram의 §1.4.3 그림 1.1(35쪽)은 정수 덧셈·비교와 조건식의 축약 규칙을 함께 제시한다. 이 장은 불 리터럴과 if만 골라, 조건이 참일 때와 거짓일 때의 선택 및 조건 자리의 한 걸음을 Lean으로 옮긴다. Pierce §3.5에서는 이런 규칙의 전제와 결론을 읽고, Mimram §3.2.5에서는 여러 걸음을 이은 경로의 길이를 확인한다. [조건식 규칙 · 그림 1.1](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=35) · [β 경로 · §3.2.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=123) · [TAPL 출판사 목차](https://mitpress.ublish.com/book/types-and-programming-languages)

`deterministic`에는 같은 항에서 출발하는 한 걸음의 유도 두 개가 필요하다. 다음 걸음이 존재한다는 사실까지 이 정리에서 얻을 수는 없다.

## 화면과 깜빡임

`Term.lit false`는 거짓 표시 하나를 그린 **객체언어 항**이다. Lean의 `false : Bool`은 그 표시 안에 저장한 자료다. `Term.gate c y n`은 조건 c와 두 후보 화면을 함께 저장한다. 이 생성자를 Lean에 입력하면 세 자식을 가진 나무가 생긴다. 어느 가지를 택하는지는 우리가 따로 정한다.

`Step t u : Prop`은 t에서 한 번 깜빡이면 u가 된다는 판단이다. 그 증거는 다음 세 생성자 중 하나로 끝난다.

| 마지막 규칙 | 필요한 증거 | 다음 화면 |
|---|---|---|
| yes | 조건이 참 리터럴인 모양 | 첫 후보 그대로 |
| no | 조건이 거짓 리터럴인 모양 | 둘째 후보 그대로 |
| test | 조건 c에서 d로 가는 한 걸음 | d를 조건 자리에 넣고 두 후보를 그대로 둔 화면 |

F와 T를 리터럴로, 괄호 (c ? y : n)를 gate로 읽자. 실습의 probe는 ((F ? F : T) ? F : T)다. 안쪽 no를 바깥 test로 감싸면 (T ? F : T)가 된다. 이제 yes가 F를 고른다. probe의 조건은 gate여서 바깥 yes와 no를 쓸 수 없다. test의 결과는 여전히 gate이므로 F로 바로 갈 수도 없다. 첫 화면에서는 test(no), 둘째 화면에서는 yes만 가능하다. F에서는 출발 규칙이 없어 경로가 끝난다. Mimram §3.2.4의 일반 β 축약은 여러 redex를 선택할 수 있다. 이 표시판의 합동 규칙은 조건 위치 하나만 열어 두므로 선택지가 겹치지 않는다.

## 독립 실습

[시작 파일](start/Signals.lean)을 TrialSignals.lean으로 복사한다. 먼저 `firstTick`부터 `deterministic`까지 다섯 증명을 채운다. 첫 정리 앞의 고정 정의 머리말은 원문 그대로 둔다.

1. firstTick과 lastTick에서 위 경로를 증거 두 개로 나누자. 안쪽 no의 결론과 바깥 test의 전제가 어떻게 맞물리는지 확인한다.
2. literalStops에서 한 걸음이 있다고 가정하고 그 증거의 마지막 생성자를 검사한다. noShortcut에서도 출발점뿐 아니라 도착점의 모양까지 대조한다.
3. deterministic에는 같은 출발점의 두 증거가 주어진다. 첫 증거가 test이고 둘째도 test일 때 필요한 등식은 무엇인가? 둘째 도착점을 귀납 전에 고정하면 안쪽 유도에 귀납가정을 쓰기 어렵다.
4. `python3 tools/grade.py Signals TrialSignals.lean`을 실행한다. 마지막으로 두 후보를 맞바꾼 (T ? T : F)의 다음 화면을 그리고 그 화면으로 가는 생성자를 적는다.

다음 장에서는 변수 이름을 거리로 바꾸고, 바인더 아래에 들어갈 때 그 거리를 조정한다. 11장에서는 조건을 먼저 평가하는 이 규칙에 함수 적용을 더한다. [단서](hints/signals.md) · [풀이와 변형 문제 검산](solutions/signals.md) · [과정표](curriculum.md#object)

## 확인 문제 채점과 복기

작업본 끝의 `firstTarget` 정리를 완성한다. `python3 tools/grade.py Signals TrialSignals.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/signals.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Signals`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialSignals.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Signals .workbook/browser/TrialSignals.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.

`deterministic`의 목표에는 같은 신호에서 출발하는 두 걸음이 있다. 브라우저의 Lean 검사는 작성한 증명이 선언한 목표를 푸는지 보여 준다. 공식 채점은 정리의 전제와 결론이 원래 실습 명세와 일치하는지도 확인한다.
