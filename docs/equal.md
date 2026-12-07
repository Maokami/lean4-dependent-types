# 3. 같은 번호의 두 라벨

**시작 파일을 열기 전에** 변수 두 개에 같은 함수를 두 번 적용한 결과를 비교한다. 입력이 변수일 때 계산만으로 두 결과가 같아지는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/4)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

afterLabel은 원래 번호에 1을 더한다. 출발 번호가 같은 두 라벨은 처리 뒤에도 같은 번호를 가질까? 원서 §6.6.1–2의 등식과 §8.1.4의 정의적 동등성을 함께 읽는다. [원서 위치](sources.md)

`example : afterLabel 2 = 3 := rfl`에서 함수를 펼치고 계산하면 좌우가 같은 값이다. rfl은 이렇게 정의적으로 같은 두 항 사이의 등식을 증명한다. 반면 old와 fresh가 변수이면 두 이름이 같은 수라는 정보는 계산식에 들어 있지 않다. 가설 `h : old = fresh`가 두 이름을 연결한다. `rw [h]`는 목표에서 왼쪽을 오른쪽으로 바꾸고, 같아진 목표를 닫을 수 있다.

`sameLabel`의 두 입력은 임의의 자연수다. 계산만으로 두 입력을 같게 만들 수는 없다. 가설 `h : old = fresh`로 목표 왼쪽의 `old`를 `fresh`로 바꾼다.

## 독립 실습

[시작 파일](start/Equal.lean)을 TrialEqual.lean으로 복사한다. afterLabel과 sameLabel의 이름을 유지한다. 첫 example은 그대로 두고 아래 정리에서 skip을 rfl로 바꿔 실행한다. 상수 2를 사용한 예제와 달라진 점을 진단의 두 식에서 찾는다. 이제 h를 이용해 증명을 고치고 `python3 tools/grade.py Equal TrialEqual.lean`을 실행한다. 이어서 h의 방향을 뒤집은 사본에서 `rw [← h]`를 시험해 어느 이름이 남는지 예측한다. 역방향 기호 `←`는 그대로 복사해도 된다.

다음에는 등식에 필요한 정보를 가설로 받는 대신, 입력을 잘게 나눠 직접 얻는다. 고정 입력 계산을 더 연습하고 싶다면 [쟁반 실험](values.md)을 이용한다. [힌트](hints/equal.md) · [풀이](solutions/equal.md) · [4장](induction.md)

[응용편 1장 시작 파일 · 비공개 저장소](https://github.com/Maokami/lean4-compiler-verification/blob/9d92df64d7bb8a4b24089129962604f9518d2000/pilot/Chapter01/Start.lean)

## 확인 문제 채점과 복기

작업본 끝의 `sameLabelTwice` 정리를 완성한다. `python3 tools/grade.py Equal TrialEqual.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/equal.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Equal`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialEqual.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Equal .workbook/browser/TrialEqual.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
