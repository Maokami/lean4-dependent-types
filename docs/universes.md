# 18. 자기 타입화를 배제하는 우주

**시작 파일을 열기 전에** 서로 다른 두 우주의 합류 가정을 반박한다. univ 1과 univ 2 사이에 공통 축약 결과가 있다면 어떤 자연수 등식이 필요한가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/33)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

P §8.2.1·3–4에서 계층의 역할을 읽는다. N §4.2는 두 sort의 규칙을 비교하는 자료다. Level은 Lean의 Nat을 빌려 객체언어 안에 표현한다. [판본과 절](curriculum.md#object)

`noSelf`는 임의의 문맥과 수준에서 같은 우주가 자기 자신의 타입이라는 유도를 배제한다. 우주가 다음 수준의 우주에 속한다는 유도와는 결론이 다르다.

## 계산과 유도

U0를 분류하는 직접 규칙은 U1을 돌려준다. 마지막 규칙이 conv일 수도 있으므로 sort만 뒤집어서는 U0 : U0를 배제할 수 없다. 같은 출발점의 두 결정적 머리 축약 경로는 한쪽이 다른 쪽의 접두 경로다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Universes
export LEAN_PATH="$PWD/.workbook/Universes"
cp -n docs/start/Universes.lean TrialUniverses.lean
lean TrialUniverses.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Universes.lean)로 진행한다. univNormal에서 우주로부터의 비어 있지 않은 경로를 제거한다. apart에서 두 우주 경로의 공통 끝을 이용한다. sortClass는 유도에 귀납해 분류 타입이 U(i+1)로 가는 경로를 얻는다. noSelf에서 우주 숫자가 자기 후속자와 같아지는 모순을 낸다.

`python3 tools/grade.py Universes TrialUniverses.lean`으로 확인한다. U2와 U3에서 시작하는 경로가 같은 항에 도달할 수 있는가? [단서](hints/universes.md) · [풀이](solutions/universes.md)

## 확인 문제 채점과 복기

작업본 끝의 `apartOneTwo` 정리를 완성한다. `python3 tools/grade.py Universes TrialUniverses.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/universes.md)와 예측을 대조해 결과를 설명한다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
