# 16. 문맥과 의존 곱

**시작 파일을 열기 전에** 의존 곱의 공역 변수에 실제 인자가 들어가는 위치를 찾는다. 중첩 바인더 아래로 자유 변수 4를 대입하면 그 인덱스가 그대로인가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/31)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

P §8.1.2·6·10과 N §5.2에서 Π 제거 결론에 나타나는 대입을 찾는다. 이제 타입과 항을 한 객체 문법 E에 넣고 문맥의 각 칸에는 그보다 오래된 가정만 참조하도록 한다. [판본과 절](curriculum.md#object)

`dependentApp`에서 함수의 공역은 0번 변수다. 적용 결과의 타입을 얻으려면 그 자리에 실제 인자를 대입해야 한다.

## 계산과 유도

[U0]을 만든 뒤 #0을 타입으로 하는 가정을 추가하면 [#0,U0]이 된다. 새 문맥에서 맨 앞의 값을 조회할 때 저장한 타입 #0은 #1로 이동한다. f : Π A.#0에 a : A를 적용하면 결과 타입은 instantiate #0 a, 곧 a다.

## 독립 실습

시작 파일에서 `sampleCtx` 앞까지는 제공된 정의·규칙이다. 이 머리말은 그대로 두고 아래의 미완성 증명을 작성한다.

[시작 파일](start/Products.lean)을 TrialProducts.lean으로 복사한다. sampleCtx의 두 확장에 필요한 우주 유도를 적는다. identityFamily에서는 정의역과 공역이 각각 U1에 놓임을 보인다. identityTerm에서는 새 문맥의 #0을 조회해 함수를 도입한다. dependentApp은 app의 결론을 계산한다. captureBoundary에서는 Π의 결과로 들어갈 때만 치환을 들어 올린다. Has의 R은 타입을 공통 항으로 줄일 때 쓰는 관계 매개변수다.

`python3 tools/grade.py Products TrialProducts.lean`으로 확인한다. Π U0.#1의 바깥 자유 변수에 #2를 대입할 때 몸에서 보이는 숫자는? [단서](hints/products.md) · [풀이](solutions/products.md)

## 확인 문제 채점과 복기

작업본 끝의 `nestedIndex` 정리를 완성한다. `python3 tools/grade.py Products TrialProducts.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/products.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Products`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialProducts.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Products .workbook/browser/TrialProducts.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
