# 17. β와 δ로 타입 바꾸기

**시작 파일을 열기 전에** 별칭을 β와 δ로 풀어 공통 도착점의 증거를 만든다. 함수 적용식과 univ 0이 합류할 때 오른쪽에서도 축약이 필요한가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/32)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

P §8.1.4·7과 N §9.5–7을 대조한다. 이 코어에서 등록된 이름은 0 하나이고 그 본문은 U0다. Red.fn은 적용의 함수 자리를 열며 람다 몸과 Π 내부, 적용의 인자 자리는 열지 않는다. 원서의 합동 변환은 이런 자리에서도 부분항을 비교하므로 여기서 정의한 머리 경로보다 넓다. [판본과 절](curriculum.md#object)

`changeType`은 먼저 항이 별칭 타입을 가진다는 유도를 받는다. 변환 규칙으로 바뀌는 것은 유도의 타입 자리이고, 항 자체는 그대로다.

## 계산과 유도

(λ.#0) name0 → name0 → U0에서 첫 걸음은 β, 둘째는 δ다. name0과 U0는 서로 다른 구문 트리라서 Lean의 E에 대한 등식으로는 다르다. 하지만 한쪽은 δ로, 다른 쪽은 빈 경로로 U0에 도달한다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Conversion
export LEAN_PATH="$PWD/.workbook/Conversion"
cp -n docs/start/Conversion.lean TrialConversion.lean
lean TrialConversion.lean
```

## 독립 실습

시작 파일에서 `aliasBeta` 앞까지는 제공된 정의·규칙이다. 이 머리말은 그대로 두고 아래의 미완성 증명을 작성한다.

위에서 복사한 [시작 파일](start/Conversion.lean)로 진행한다. aliasBeta는 두 증거를 Path.cons로 잇는다. opaqueName에서는 등록되지 않은 name1을 출발점으로 하는 Red의 생성자를 찾는다. changeType에서 공통 도착점을 제시하고 syntaxDiffers는 구문에 대한 부정을 증명한다.

`python3 tools/grade.py Conversion TrialConversion.lean`으로 확인한다. 명제적 동등성을 가진 이론에서 p : Id A x y라는 판단은 p라는 항을 요구한다. 이 실습의 conv는 동일한 t에 붙이는 타입을 바꾸는 유도 규칙이며 p를 결과로 내지 않는다. Lean의 E.name 0 = E.univ 0은 또 다른 층위에서 두 구문 나무를 비교하는 명제다. changeType에서 항 t에도 δ 걸음이 필요할까? [단서](hints/conversion.md) · [풀이](solutions/conversion.md)

## 확인 문제 채점과 복기

작업본 끝의 `betaJoin` 정리를 완성한다. `python3 tools/grade.py Conversion TrialConversion.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/conversion.md)와 예측을 대조해 결과를 설명한다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
