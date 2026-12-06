# 20. 성공 응답에서 유도 복원하기

P §8.1.5–11의 문맥·판단·Π 규칙과 N §9.7–9의 변환 규칙을 앞 장의 프로그램과 대조한다. `inferCore`가 돌려주는 공개 결과에는 타입 구문만 있고 `checkCore`는 성공 표시만 돌려준다. 입력 문맥을 믿지 않고 확인하므로 두 정리 모두 WF를 **결론**으로 돌려줘야 한다. [판본과 절](curriculum.md#object)

## 증거는 어느 가지에서 생겼는가

context는 오래된 가정부터 검사한다. 빈 문맥에서 #0은 조회할 수 없으므로 [#0]은 첫 가정에서 실패한다. 반면 [name0]에서는 name0 : U1이므로 WF 증거가 있다. 이 문맥에서 #0의 타입 name0은 δ로 U0에 도달한다. 기대 타입을 U1로 바꾸면 name0에서 나가는 첫 걸음은 δ뿐이고 U0에서는 멈춘다. U1도 멈추므로 공통 도착점이 없다.

| 실험 | 결과 | 별도로 확인할 명제 |
|---|---|---|
| [#0]에서 U0 추론 | mismatch | badContext가 WF의 부정을 증명 |
| familyCtx에서 familyUse의 결과 타입을 Π U0.#0으로 요청 | mismatch | freeResult는 #0 대입 후 Π U0.#1을 반환함을, rejectCapture는 Π U0.#0으로 검사한 응답을 확인 |
| 빈 문맥에서 U0 : U0 요청 | mismatch | 18장의 noSelf가 선언적 유도의 부정을 증명 |
| [name0]의 #0을 U1로 검사 | mismatch | badConversion이 공통 머리 경로의 부정을 증명 |

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 아래 명령은 자신이 완성한 TrialChecker.lean을 Checker 모듈로 컴파일해 20장에서 불러온다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Soundness --checker TrialChecker.lean
export LEAN_PATH="$PWD/.workbook/Soundness"
cp docs/start/Soundness.lean TrialSoundness.lean
lean TrialSoundness.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Soundness.lean)로 진행한다.

1. inferSound에서 context와 synth의 결과를 각각 분해한다. 오류 가지에서는 성공 가설이 모순이다. 성공한 타입의 증거와 WF를 꺼내라. checkSound에서는 기대 타입 자체도 어느 우주에 놓인다는 증거가 남는다.
2. badContext에서 문맥 확장의 마지막 유도를 뒤집어 빈 문맥의 변수 유도로 줄인다. missing이 conv 가지도 다루는 이유를 설명한다.
3. familyCtx는 머리부터 X : U0, f : Π A:U0.Π z:U0.A를 담는다. f X의 결과는 Π z:U0.X다. 이때 X는 바인더 아래 #1이다. freeResult와 rejectCapture에서 이 두 결과를 각각 확인한다. wrongSubstitution은 16장의 별개 입력이다. 열린 #2를 Π 아래로 대입하면 결과 몸은 #3이므로, #2를 그대로 둔 구문과의 Lean 등식을 부정한다.
4. badConversion에서는 우주가 더 움직일 수 없다는 univNormal을 쓴다. 나머지 세 거부 응답을 계산하고 두 제출을 함께 채점한다. 19장 계약을 먼저 검사한 뒤 같은 제출로 만든 Checker에서 20장의 유도를 확인한다.

```sh
python3 tools/grade.py Soundness TrialSoundness.lean --checker TrialChecker.lean
```

20장만 연습하려면 준비와 채점 명령에서 `--checker TrialChecker.lean`을 생략한다. 이때 두 명령은 기준 Checker를 사용한다고 표시한다.

마지막 계약은 모든 depth와 fuel에서 **성공하면** 선언적 유도가 있다는 한 방향이다. 위 네 거부 예 중 구문 불일치는 항 전체의 선언적 타입 불가능성을 뜻하지 않는다. 소진에는 성공·거부 어느 쪽의 보장도 없다. 전체 CoC나 일반 변환 결정 절차로 범위를 확장하지 않는다. [단서](hints/soundness.md) · [풀이](solutions/soundness.md)

## 예측을 검증하는 추가 실습

검사 성공에서 실제 항의 타입 유도를 꺼낸다. **checkSound의 결론에서 문맥의 적합성과 기대 타입의 분류 증거를 지나면 무엇이 남는가?** [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/38)에 예측과 이유를 먼저 한 줄로 적는다.

시작 파일을 복사한 작업본에서 마지막 확인 문제의 주석을 풀고 빈 증명을 완성한다. `python3 tools/grade.py Soundness TrialSoundness.lean --checker TrialChecker.lean`로 검사한 뒤 첫 진단이나 통과한 식을 기록한다. [풀이](solutions/soundness.md)의 근거와 대조해 예측을 유지하거나 고친 이유를 이슈에 남긴다.
