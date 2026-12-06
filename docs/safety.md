# 11. 실행 중 타입 지키기

7장의 조건 우선 규칙과 10장의 치환 정리를 결합한다. P §1.4.3·4.1.8, T §8.3·9.3에서 한 걸음 전후 판단의 문맥을 비교한다. [판본과 절](curriculum.md#object)

## 손으로 따라가기

(λx:bit.x) true에서는 함수와 인자가 값이므로 β를 적용한다. 몸 #0에 true를 대입한 결과는 true이며 lit 규칙이 bit를 준다. 열린 #0은 값도 아니고 Step의 출발점도 될 수 없다. 그래서 progress에는 빈 문맥을 요구한다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Safety
export LEAN_PATH="$PWD/.workbook/Safety"
cp docs/start/Safety.lean TrialSafety.lean
lean TrialSafety.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Safety.lean)로 진행한다. progressAux의 적용 가지에서 함수가 움직이면 fn을 쓰고, 함수가 값이면 인자를 조사한다. preservation의 β 가지에서는 app과 lam의 유도를 역전한다. reachableType에서 Steps에 귀납하고 safe에서 마지막 도달점에 progress를 적용한다.

저장소 루트에서 `python3 tools/grade.py Safety TrialSafety.lean`을 실행한다. 채점기는 필요한 선행 장을 임시 디렉터리에서 컴파일한다. 입력과 결론 사이에 있는 문맥을 종이에 따로 적어 본다.

람다의 몸 안에 gate가 남아 있으면 실행이 끝난 것인가?

12장에서 타입 유도를 알고리즘의 결과와 연결한다. [단서](hints/safety.md) · [변형 문제 풀이](solutions/safety.md)

## 예측을 검증하는 추가 실습

β 단계 전후의 타입을 보존 정리로 연결한다. **항등 함수에 true를 넣은 뒤 남는 항은 어떤 유도를 물려받는가?** [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/19)에 예측과 이유를 먼저 한 줄로 적는다.

시작 파일을 복사한 작업본에서 마지막 확인 문제의 주석을 풀고 빈 증명을 완성한다. `python3 tools/grade.py Safety TrialSafety.lean`로 검사한 뒤 첫 진단이나 통과한 식을 기록한다. [풀이](solutions/safety.md)의 근거와 대조해 예측을 유지하거나 고친 이유를 이슈에 남긴다.
