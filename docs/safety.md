# 11. 실행 중 타입 지키기

**시작 파일을 열기 전에** β 단계 전후의 타입을 보존 정리로 연결한다. 항등 함수에 true를 넣은 뒤 남는 항은 어떤 유도를 물려받는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/19)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

7장의 조건 우선 규칙과 10장의 치환 정리를 결합한다. P §1.4.3·4.1.8, T §8.3·9.3에서 한 걸음 전후 판단의 문맥을 비교한다. [판본과 절](curriculum.md#object)

`safe`는 빈 문맥에서 타입이 있는 항과 그 항에서 시작한 유한 경로를 받는다. 도착점이 값이거나 한 걸음 더 갈 수 있다는 결론은 남은 걸음 수를 알려 주지 않는다.

## 손으로 따라가기

(λx:bit.x) true에서는 함수와 인자가 값이므로 β를 적용한다. 몸 #0에 true를 대입한 결과는 true이며 lit 규칙이 bit를 준다. 열린 #0은 값도 아니고 Step의 출발점도 될 수 없다. 그래서 progress에는 빈 문맥을 요구한다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Safety
export LEAN_PATH="$PWD/.workbook/Safety"
cp -n docs/start/Safety.lean TrialSafety.lean
lean TrialSafety.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Safety.lean)로 진행한다. progressAux의 적용 가지에서 함수가 움직이면 fn을 쓰고, 함수가 값이면 인자를 조사한다. preservation의 β 가지에서는 app과 lam의 유도를 역전한다. reachableType에서 Steps에 귀납하고 safe에서 마지막 도달점에 progress를 적용한다.

저장소 루트에서 `python3 tools/grade.py Safety TrialSafety.lean`을 실행한다. 채점기는 필요한 선행 장을 임시 디렉터리에서 컴파일한다. 입력과 결론 사이에 있는 문맥을 종이에 따로 적어 본다.

람다의 몸 안에 gate가 남아 있으면 실행이 끝난 것인가?

12장에서 타입 유도를 알고리즘의 결과와 연결한다. [단서](hints/safety.md) · [변형 문제 풀이](solutions/safety.md)

## 확인 문제 채점과 복기

작업본 끝의 `betaBit` 정리를 완성한다. `python3 tools/grade.py Safety TrialSafety.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/safety.md)와 예측을 대조해 결과를 설명한다. 리터럴의 생성자로 직접 증명할 수도 있다. 이슈에는 preservation을 적용할 때 출발 항과 도착 항, 필요한 한 걸음의 유도를 적는다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
