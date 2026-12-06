# 13. 값에 도달하는 닫힌 항

11장의 safe는 실행 중 막힘을 배제한다. 몇 걸음을 걸어야 값이 나오는지 알려면 별도의 논증이 필요하다. P §4.2.5와 T §12.1에서 타입에 대한 재귀를 찾아본다. [판본과 절](curriculum.md#object)

## 계산과 유도

(λx:bit.x) true는 β 한 걸음 뒤 true다. 함수 타입의 항이 값에 도달한다는 사실만 가지고는 그 함수의 적용이 끝날지 알 수 없다. Good은 bit에서는 리터럴 도달, A→B에서는 값 도달과 모든 좋은 A 값에 적용했을 때의 Good B를 함께 요구한다. P §4.2.5의 관계는 닫힌 타입 유도를 조건으로 두고 함수의 입력으로 관계에 속한 모든 항을 받는다. 여기서는 HasType을 fundamental의 전제로 분리한다. 함수 적용에서는 인자가 값에 도달한 뒤 Good을 쓰므로 함수 절은 좋은 값만 받고, 문맥을 채우는 σ 자체는 좋은 항이면 된다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Normalization
export LEAN_PATH="$PWD/.workbook/Normalization"
cp docs/start/Normalization.lean TrialNormalization.lean
lean TrialNormalization.lean
```

## 독립 실습

시작 파일에서 `fundamental` 앞까지는 제공된 정의·규칙이다. 이 머리말은 그대로 두고 아래의 미완성 증명을 작성한다.

위에서 복사한 [시작 파일](start/Normalization.lean)로 진행한다. fundamental에서 임의의 문맥을 좋은 항으로 채우는 σ를 받는다. gate에서는 조건이 도달한 리터럴을 따르고, app에서는 함수와 인자의 유한 경로를 먼저 잇는다. lam에서는 extend로 방금 받은 인자를 0번에 넣고 plug_lift로 β 결과를 맞춘다. normalize에서 빈 문맥에 특수화한다.

`python3 tools/grade.py Normalization TrialNormalization.lean`으로 확인한다. 본문 안에 축약 가능한 식을 가진 람다가 값에 도달하려면 몇 걸음이 필요한가? [단서](hints/normalization.md) · [풀이](solutions/normalization.md)

## 예측을 검증하는 추가 실습

닫힌 리터럴에 정규화 정리를 특수화한다. **이미 값인 true에도 정규화 결론이 요구하는 경로가 있는가?** [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/22)에 예측과 이유를 먼저 한 줄로 적는다.

시작 파일을 복사한 작업본에서 마지막 확인 문제의 주석을 풀고 빈 증명을 완성한다. `python3 tools/grade.py Normalization TrialNormalization.lean`로 검사한 뒤 첫 진단이나 통과한 식을 기록한다. [풀이](solutions/normalization.md)의 근거와 대조해 예측을 유지하거나 고친 이유를 이슈에 남긴다.
