# 15. 세 종류의 의존을 켜기

이 모형에서는 정의역과 공역의 분류를 star와 box로 표시한다. `Forms cfg s₁ s₂`는 설정 cfg에서 그 조합의 곱을 만들 수 있다는 판단이다.

**시작 파일을 열기 전에** 한 축만 켠 설정에서 허용되는 형성 규칙을 판별한다. operator만 켰을 때 box에서 box로 가는 곱과 box에서 star로 가는 곱 중 어느 쪽이 가능한가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/26)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

N §6.1–2의 큐브를 따라 어떤 종류의 곱을 만들 수 있는지 판정한다. P §8.1.10은 Π의 도입·제거를 비교할 때 사용한다. [판본과 절](curriculum.md#object)

`operatorOnly`에서 세 스위치 가운데 켜진 것은 두 번째뿐이다. 곱의 입력과 결과가 어느 정렬에 속하는지 확인하면 어떤 규칙을 쓸 수 있는지 결정된다.

## 계산과 유도

쌍의 첫 성분은 인자 타입의 sort, 둘째는 결과 쪽 sort다. star/star는 보통 함수다. box/star는 타입을 받는 항, box/box는 타입을 받는 타입 생성자, star/box는 항을 받는 타입 가족을 허용한다. poly만 켜면 14장의 ∀에 필요한 box/star를 유도하지만 star/box 증거는 만들 수 없다.

## 독립 실습

시작 파일에서 `poly_iff` 앞까지는 제공된 정의·규칙이다. 이 머리말은 그대로 두고 아래의 미완성 증명을 작성한다.

[시작 파일](start/Cube.lean)을 TrialCube.lean으로 복사한다. 세 iff를 양방향으로 증명한다. 왼쪽에서 Forms 증거를 분해해 해당 플래그의 등식을 꺼내고, 오른쪽에서는 그 축의 생성자를 적용한다. (false,true,false) 설정에서 여섯 방향 중 어느 것이 거부를 설명하는지 적는다.

`python3 tools/grade.py Cube TrialCube.lean`으로 확인한다. 세 플래그가 모두 꺼진 설정으로 star/star를 만들 수 있는가? [단서](hints/cube.md) · [풀이](solutions/cube.md)

## 확인 문제 채점과 복기

작업본 끝의 `operatorOnly` 정리를 완성한다. `python3 tools/grade.py Cube TrialCube.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/cube.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Cube`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialCube.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Cube .workbook/browser/TrialCube.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
