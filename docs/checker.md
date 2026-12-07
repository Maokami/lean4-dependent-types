# 19. 타입을 추론하는 방향과 확인하는 방향

**시작 파일을 열기 전에** 축약 예산 0에서 머리에서 더 줄일 수 없는 항과 별칭을 구별한다. head의 연료가 0일 때 univ 1과 name 0이 같은 응답을 주는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/37)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

P §4.4.5에서 적용의 함수 자리가 타입을 내놓는 방향과 람다가 기대 타입을 받는 방향을 읽는다. 12장의 람다에는 매개변수 주석이 있었다. 16장의 E.lam에는 몸만 있어서 검사기가 기대하는 Π에서 정의역을 받아야 한다. 여기서 쓰는 문법은 변수, 우주, 등록된 이름 하나, Π, 람다, 적용이다. [판본과 절](curriculum.md#object)

`aliasAccepted`와 `aliasExhausted`의 문맥, 항, 기대 타입, 깊이는 같다. 달라지는 입력은 머리 축약의 연료뿐이다. 성공과 소진을 비교하면 계산 예산이 어떤 판단에 영향을 주는지 알 수 있다.

## 인자가 들어가면 결과 타입도 바뀐다

문맥에 f : Π X:U1.X 하나가 있다고 하자. f의 타입을 조회하면 Π의 몸에 #0이 있다. 인자 U0을 검사할 때 U0 : U1이므로 통과한다. #0을 U0으로 대체하면 f U0의 추론 결과는 U0이다. 이 예는 가정을 포함한 문맥에서 유도하며 f 자체를 빈 문맥에서 만들 필요가 없다.

같은 항도 기대 타입에 따라 경로가 다르다. λ.#0을 추론하려 하면 주석이 없어 mismatch다. Π U0.U0를 주고 검사하면 checks가 문맥 앞에 U0을 넣고 몸 #0을 확인한다. 따라서 mismatch를 유도 불가능의 증거로 사용할 수 없다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Checker
export LEAN_PATH="$PWD/.workbook/Checker"
cp -n docs/start/Checker.lean TrialChecker.lean
lean TrialChecker.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Checker.lean)로 진행한다. tick의 결과에는 다음 항과 Red 증거가 함께 들어 있다.

1. 중간 항과 증거를 함께 반환하는 head를 구현한다. Failure·Result·tick은 제공된 머리말이다. tick이 none이면 남은 연료가 0이어도 빈 경로를 반환한다. 다음 걸음이 있는데 연료가 0이면 exhausted다. 한 걸음 뒤 남은 경로와 첫 증거를 잇는다.
2. compareHeads에서는 두 항의 구문이 같으면 즉시 공통 끝점을 준다. 다르면 각 항의 머리를 계산해 비교한다. 람다 몸이나 Π 내부까지 줄이는 규칙은 추가하지 않는다.
3. synth의 적용 가지에서 함수 타입의 머리가 Π인지 확인하고 checks에 정의역을 건넨다. 성공할 때 공역에 인자를 치환한다. checks의 람다 가지에서는 기대 Π를 열어 몸을 검사한다. 오류 전파와 독립적으로 Has의 생성자를 골라야 성공 결과를 만들 수 있다.
4. aliasAccepted와 aliasExhausted를 비교한다. 문맥 [name0]의 #0은 name0 타입을 갖는다. 기대 타입 U0과 비교하려면 δ 한 걸음이 필요하다. 변환 연료 1이면 성공하고 0이면 소진이다. piResult를 검산하고 `python3 tools/grade.py Checker TrialChecker.lean`을 실행한다.

첫 수 depth는 추론·검사·우주 확인이 서로 호출할 수 있는 깊이, 둘째 fuel은 각 머리 축약의 한도다. exhausted는 둘 중 필요한 예산을 넘겼다는 결과다. 충분한 연료를 자동으로 찾는 정리는 제공하지 않는다. [단서](hints/checker.md) · [풀이](solutions/checker.md) · [20장](soundness.md)

## 확인 문제 채점과 복기

작업본 끝의 `fuelBoundary` 정리를 완성한다. `python3 tools/grade.py Checker TrialChecker.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/checker.md)와 예측을 대조해 결과를 설명한다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
