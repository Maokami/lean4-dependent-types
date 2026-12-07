# 9. 문맥에서 유도 읽기

**시작 파일을 열기 전에** 함수 적용의 결과 타입을 유도로 확인한다. 객체언어 항 (λx:bit.x) true의 타입을 유도할 때 HasType.app의 두 전제는 무엇인가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/15)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

8장의 Tm과 Ty를 그대로 가져온다. P §4.1.2–5와 N §2.4에서 판단 왼쪽의 문맥이 함수 몸으로 들어갈 때 어떻게 바뀌는지 읽는다. [판본과 절](curriculum.md#object)

`app_inv`의 입력은 적용 항 전체의 타입 유도다. 함수의 정의역이 무엇인지는 결론의 존재 증인에서 알아낸다.

## 손으로 따라가기

리스트의 머리가 가장 가까운 가정이다. 빈 문맥에서 λx:bit.x를 검사하면 몸의 문맥은 [bit]다. 0번 조회가 some bit이므로 var, 이어 lam으로 bit → bit를 얻는다. 반대로 빈 문맥의 #0은 조회가 none이므로 var를 끝 규칙으로 쓸 수 없다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Typing
export LEAN_PATH="$PWD/.workbook/Typing"
cp -n docs/start/Typing.lean TrialTyping.lean
lean TrialTyping.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Typing.lean)로 진행한다. Ctx와 HasType 정의는 그대로 둔다. bitId에는 방금 만든 유도 나무를 적는다. emptyVar는 가능한 마지막 규칙의 조회 등식을 검사한다. app_inv에서는 적용이 타입 B라는 증거에서 숨겨진 입력 타입과 두 전제를 꺼낸다.

저장소 루트에서 `python3 tools/grade.py Typing TrialTyping.lean`을 실행한다. 채점기는 필요한 선행 장을 임시 디렉터리에서 컴파일한다. 입력과 결론 사이에 있는 문맥을 종이에 따로 적어 본다.

(λx:bit.x) true의 유도에서 app_inv가 복원하는 증인은 무엇인가?

10장에서 유도를 다른 문맥으로 운반한다. [단서](hints/typing.md) · [변형 문제 풀이](solutions/typing.md)

## 확인 문제 채점과 복기

작업본 끝의 `applyBitId` 정리를 완성한다. `python3 tools/grade.py Typing TrialTyping.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/typing.md)와 예측을 대조해 결과를 설명한다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
