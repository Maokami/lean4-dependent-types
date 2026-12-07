# 20. 성공 응답에서 유도 복원하기

**시작 파일을 열기 전에** 검사 성공에서 실제 항의 타입 유도를 꺼낸다. checkSound의 결론에서 문맥의 적합성과 기대 타입의 분류 증거를 지나면 무엇이 남는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/38)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

P §8.1.5–11의 문맥·판단·Π 규칙과 N §9.7–9의 변환 규칙을 앞 장의 프로그램과 대조한다. `inferCore`가 돌려주는 공개 결과에는 타입 구문만 있고 `checkCore`는 성공 표시만 돌려준다. 입력 문맥을 믿지 않고 확인하므로 두 정리 모두 WF를 **결론**으로 돌려줘야 한다. [판본과 절](curriculum.md#object)

`checkSound`의 유일한 전제는 지정한 깊이와 연료에서 `checkCore d k Γ t A = .ok ()`라는 등식이다. 여기서 문맥의 적합성, 기대 타입 A가 속하는 우주의 존재, 그리고 t가 A를 갖는다는 유도를 함께 얻는다.

## 증거는 어느 가지에서 생겼는가

context는 오래된 가정부터 검사한다. 빈 문맥에서 #0은 조회할 수 없으므로 [#0]은 첫 가정에서 실패한다. 반면 [name0]에서는 name0 : U1이므로 WF 증거가 있다. 이 문맥에서 #0의 타입 name0은 δ로 U0에 도달한다. 기대 타입을 U1로 바꾸면 name0에서 나가는 첫 걸음은 δ뿐이고 U0에서는 멈춘다. U1도 멈추므로 공통 도착점이 없다.

| 실험 | 결과 | 별도로 확인할 명제 |
|---|---|---|
| [#0]에서 U0 추론 | mismatch | badContext가 WF의 부정을 증명 |
| familyCtx에서 familyUse의 결과 타입을 Π U0.#0으로 요청 | mismatch | freeResult는 #0 대입 후 Π U0.#1을 반환함을, rejectCapture는 Π U0.#0으로 검사한 응답을 확인 |
| 빈 문맥에서 U0 : U0 요청 | mismatch | 18장의 noSelf가 선언적 유도의 부정을 증명 |
| [name0]의 #0을 U1로 검사 | mismatch | badConversion이 공통 머리 경로의 부정을 증명 |

## Lean에서 목표 열기

[19장 학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/37)의 고정판에서 먼저 `TrialChecker.lean`을 완성한다. 두 실습 디렉터리를 같은 상위 폴더에 둔다. 아래 명령은 20장 저장소 루트에서 그 사본을 가져와 Checker 모듈로 컴파일한다. 이미 작성한 파일은 보존한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
cp -n ../lean-study-ch19/TrialChecker.lean TrialChecker.lean &&
python3 tools/prepare.py Soundness --checker TrialChecker.lean &&
export LEAN_PATH="$PWD/.workbook/Soundness" &&
cp -n docs/start/Soundness.lean TrialSoundness.lean &&
lean TrialSoundness.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Soundness.lean)로 진행한다.

1. inferSound에서 context와 synth의 결과를 각각 분해한다. 오류 가지에서는 성공 가설이 모순이다. 성공한 타입의 증거와 WF를 꺼내라. checkSound에서는 기대 타입 자체도 어느 우주에 놓인다는 증거가 남는다.
2. badContext에서 문맥 확장의 마지막 유도를 뒤집어 빈 문맥의 변수 유도로 줄인다. missing이 conv 가지도 다루는 이유를 설명한다.
3. familyCtx는 머리부터 X : U0, f : Π A:U0.Π z:U0.A를 담는다. f X의 결과는 Π z:U0.X다. 이때 X는 바인더 아래 #1이다. freeResult와 rejectCapture에서 이 두 결과를 각각 확인한다. wrongSubstitution은 16장의 별개 입력이다. 열린 #2를 Π 아래로 대입하면 결과 몸은 #3이므로, #2를 그대로 둔 구문과의 Lean 등식을 부정한다.
4. badConversion에서는 우주가 더 움직일 수 없다는 univNormal을 쓴다. 나머지 세 거부 응답을 계산하고 두 제출을 함께 채점한다. 19장 계약을 먼저 검사한 뒤 같은 제출로 만든 Checker에서 20장의 유도를 확인한다.

<a id="grade-pair"></a>

20장 루트에서 실행한다. 첫 명령은 옆 디렉터리에 있는 19장 채점기로 현재 폴더의 `TrialChecker.lean`을 검사한다. 통과하면 두 번째 명령이 바로 그 파일과 `TrialSoundness.lean`을 함께 채점한다.

```sh
python3 ../lean-study-ch19/tools/grade.py Checker TrialChecker.lean &&
python3 tools/grade.py Soundness TrialSoundness.lean --checker TrialChecker.lean
```

19장 사본 없이 20장만 연습할 때는 `python3 tools/prepare.py Soundness`와 `python3 tools/grade.py Soundness TrialSoundness.lean`을 쓴다. 이 모드는 기준 Checker로 20장만 평가한다. 학습 이슈의 두 제출을 완료할 때는 [연속 채점 명령](#grade-pair)을 사용한다.

마지막 계약은 모든 depth와 fuel에서 **성공하면** 선언적 유도가 있다는 한 방향이다. 위 네 거부 예 중 구문 불일치는 항 전체의 선언적 타입 불가능성을 뜻하지 않는다. 예산을 다 썼다는 응답만으로 해당 타입 유도가 있는지 판단할 수 없다. 전체 CoC나 일반 변환 결정 절차로 범위를 확장하지 않는다. [단서](hints/soundness.md) · [풀이](solutions/soundness.md)

## 확인 문제 채점과 복기

작업본 끝의 `checkedTyping` 정리를 완성한다. [위의 연속 채점 명령](#grade-pair)을 다시 실행하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/soundness.md)와 예측을 대조해 결과를 설명한다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
