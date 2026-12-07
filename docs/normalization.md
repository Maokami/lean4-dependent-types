# 13. 값에 도달하는 닫힌 항

**시작 파일을 열기 전에** 닫힌 리터럴에 정규화 정리를 특수화한다. 이미 값인 true에도 정규화 결론이 요구하는 경로가 있는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/22)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

11장의 safe는 실행 중 막힘을 배제한다. 계속 실행할 가능성은 아직 남아 있다. 이제 닫힌 유타입 항에서 값에 이르는 유한 경로가 있음을 보인다. P §4.2.5와 T §12.1에서 타입에 대한 재귀를 찾아본다. [판본과 절](curriculum.md#object)

`normalize`는 빈 문맥에서 `HasType [] t A`가 주어지면 어떤 값 `v`와 거기까지 가는 유한 경로를 준다. 이것이 이 평가 전략에서의 약정규화다. 람다는 몸에 줄일 식이 남아 있어도 값이므로, 결론의 `Value v`를 읽을 때 몸까지 정규형이라고 가정하면 안 된다.

## 계산과 유도

(λx:bit.x) true는 β 한 걸음 뒤 true다. 함수 타입의 항이 값에 도달한다는 사실만 가지고는 그 함수의 적용이 끝날지 알 수 없다. Good은 bit에서는 리터럴 도달, A→B에서는 값 도달과 모든 좋은 A 값에 적용했을 때의 Good B를 함께 요구한다. P §4.2.5의 관계는 닫힌 타입 유도를 조건으로 두고 함수의 입력으로 관계에 속한 모든 항을 받는다. 여기서는 HasType을 fundamental의 전제로 분리한다. 함수 적용에서는 인자가 값에 도달한 뒤 Good을 쓰므로 함수 절은 좋은 값만 받고, 문맥을 채우는 치환 σ에는 각 `Γ[i]? = some T`에 대해 `Good T (σ i)`라는 전제가 필요하다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Normalization
export LEAN_PATH="$PWD/.workbook/Normalization"
cp -n docs/start/Normalization.lean TrialNormalization.lean
lean TrialNormalization.lean
```

## 독립 실습

시작 파일에서 `fundamental` 앞까지는 제공된 정의·규칙이다. 이 머리말은 그대로 두고 아래의 미완성 증명을 작성한다.

위에서 복사한 [시작 파일](start/Normalization.lean)로 진행한다. fundamental에서 임의의 문맥을 좋은 항으로 채우는 σ를 받는다. gate에서는 조건이 도달한 리터럴을 따르고, app에서는 함수와 인자의 유한 경로를 먼저 잇는다. lam에서는 extend로 방금 받은 인자를 0번에 넣고 plug_lift로 β 결과를 맞춘다. normalize에서 빈 문맥에 특수화한다.

`python3 tools/grade.py Normalization TrialNormalization.lean`으로 확인한다. 본문 안에 축약 가능한 식을 가진 람다가 값에 도달하려면 몇 걸음이 필요한가? [단서](hints/normalization.md) · [풀이](solutions/normalization.md)

## 확인 문제 채점과 복기

작업본 끝의 `literalHalts` 정리를 완성한다. `python3 tools/grade.py Normalization TrialNormalization.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/normalization.md)와 예측을 대조해 결과를 설명한다. 길이 0인 경로를 직접 만들 수도 있다. 이슈에는 normalize에 필요한 닫힌 항의 타입 유도와 그 결론의 존재 증인을 각각 적는다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
