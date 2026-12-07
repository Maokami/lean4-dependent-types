# 5. 표본의 마지막 칸

**시작 파일을 열기 전에** 확장한 벡터에서 이전 마지막 칸과 새 마지막 칸을 구별한다. 길이가 4가 된 뒤 위치 2를 다시 읽으면 어떤 값인가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/9)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

표본마다 도장을 찍어 번호를 한 줄로 보관한다. 수집기가 표본 하나를 더 붙이면, 새 표본의 위치를 예전 줄에 잘못 적용한 코드를 어디에서 잡아낼 수 있을까?

`previousLast`에서 위치의 번호는 2다. 늘어난 벡터에 쓸 위치를 만들 때에는 새 길이 4를 기준으로 부등식을 증명한다.

## 주교재에서 여기까지

Mimram §6.4.7–8은 Agda의 Vec와 Fin을 생성자로 정의한다. 길이 n이 바뀌면 허용되는 위치의 집합도 바뀐다는 관계를 Lean에서 실험한다. §8.1.10의 Π 타입으로 읽으면 readStamp는 n을 받은 뒤 Vector Nat n과 Fin n을 차례로 받는 함수다. α를 일반화하면 같은 관계가 Vector α n에도 적용된다. [원서 위치](sources.md)

## 보조 읽기 · Pie

원서 5장(108쪽)의 List는 원소 타입을 고정해도 길이가 달라질 수 있다. 6장의 Vec는 원소 타입과 함께 길이까지 지정한다. Lean의 List Nat과 Vector Nat n을 이 순서로 비교해 보자. [판본과 대체 목차](sources.md)

[MIT Press 목차](https://mitpress.ublish.com/book/the-little-typer)의 6장(128쪽)에서는 길이를 타입에 담는 까닭을, 14장(294쪽)에서는 유효한 위치만 받는다는 생각을 읽는다. 같은 질문을 두 표기로 써 보자. 도장 하나가 들어간 줄은 어떤 타입인가?

| Pie | Lean |
| --- | --- |
| `(the (Vec Nat 1) (vec:: 8 vecnil))` | `(#v[8] : Vector Nat 1)` |

두 식 모두 원소 타입 Nat과 길이 1을 명시한다. Lean은 벡터 리터럴만으로도 길이를 알아낸다. 실행 전에 답을 적고 사본에서 `#check #v[8]`을 실행한다. 이어 `#check (#v[8] : Vector Nat 2)`로 기대 길이 하나만 바꾸어 진단을 읽고 그 줄을 지운다. 아래의 배열 기반 Vector, Fin의 증명 필드와 push 실험은 Lean 쪽 확장이다.

## 설명

`List Nat`만 보고는 몇 개를 수집했는지 알 수 없다. 반면 `Vector Nat n`에서 n은 길이를 나타내는 자연수이고 타입의 일부다. 이렇게 값에 따라 달라지는 타입을 의존 타입이라고 한다. 예를 들어 `#v[5, 8]`에는 위치 0과 1이 있다. 위치 1을 `(⟨1, by decide⟩ : Fin 2)`로 쓰면 첫 성분은 위치 번호, 두 번째 성분은 1 < 2의 증명이다. 여기서 by decide는 닫힌 수 비교의 판정 결과를 이용해 증명을 채운다. 이 위치에서 get을 실행하면 두 번째 도장 8을 얻는다.

시작 파일의 readStamp에서 `{n : Nat}`은 Lean이 호출 문맥에서 알아내는 인자다. row가 길이를 정하면 pos의 타입도 같은 n을 써야 한다. 위치 번호를 허용하려면 그 번호가 줄의 길이보다 작다는 증명이 필요하다.

## 실습

1. `cp -n docs/start/Slots.lean TrialSlots.lean`으로 [시작 파일](start/Slots.lean)을 복사한다. 채점에 쓰는 이름은 stamps, readStamp, lastSlot, longer, newLast다. 길이 3인 stamps에서 마지막 위치 번호와 도장 값을 종이에 쓴다. lastSlot 정의의 주석을 풀고 밑줄을 위치 번호로 바꾼다. 사본 끝에 `#check stamps`와 `#check lastSlot`을 적어 두 타입 중 어느 쪽에 길이와 위치의 상한이 나타나는지 확인한다. 평가 줄도 활성화하고 `lean TrialSlots.lean`을 실행한다.
2. lastSlot은 두고, 새 이름으로 위치 번호만 1 큰 Fin 3을 만들어 본다. 같은 명령을 실행해 Lean이 증명하지 못한 부등식을 기록한다. 실패한 정의만 주석 처리한다.
3. `def longer := stamps.push 59`와 `#check longer`를 추가한다. 방금 거절된 위치 번호로 새 줄의 마지막 도장을 읽어 보자. 새 위치 이름은 newLast로 하고 타입의 경계를 직접 써서 정의한 뒤 readStamp로 값을 평가한다.
4. `def stale : Vector Nat 3 := longer`를 추가해 실행한다. 추론된 길이 식과 선언이 요구한 길이를 기록한 뒤 고친다. 변형 문제. 두 줄의 원소 타입은 같은데도 두 줄을 같은 타입의 인자에 건네지 못하는 이유를 한 문장으로 써 보자.

## 스스로 채점하기

마지막 칸 두 개에서 읽은 값이 각 줄에 마지막으로 넣은 도장과 같은가? 두 실패를 따로 설명할 수 있어야 한다. 하나는 위치를 만들 때 필요한 부등식, 다른 하나는 줄 자체의 타입을 맞출 때 생긴다. 빈 줄도 직접 검사한다. 작업 파일에 `def blank : Vector Nat 0 := #v[]`와 `def first : Fin 0 := ⟨0, by decide⟩`를 차례로 넣는다. 빈 벡터 정의와 위치 정의 중 거절된 줄을 찾아 부등식을 기록하고 그 줄만 되돌린다. 마지막으로 `python3 tools/grade.py Slots TrialSlots.lean`을 실행한다. 다음 장에서는 실패를 값으로 돌려준다. [6장](bound.md). [힌트](hints/slots.md) · [실행 후 풀이](solutions/slots.md)

## 확인 문제 채점과 복기

작업본 끝의 `previousLast` 정리를 완성한다. 이 선언은 longer를 정의한 뒤 주석을 푼다. `python3 tools/grade.py Slots TrialSlots.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/slots.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Slots`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialSlots.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Slots .workbook/browser/TrialSlots.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
