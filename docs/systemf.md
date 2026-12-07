# 14. 타입을 받는 항등 함수

**시작 파일을 열기 전에** 형식 인자에 화살표 타입을 넣어 다형 항등 함수를 특수화한다. bit 대신 bit → bit를 대입하면 결과 함수의 정의역과 공역은 무엇인가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/24)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

14장의 두 바인더를 구분하자. T §23.3과 N §3.1–5가 명시적 타입 추상화·적용의 직접 자료다. P §8.1.10의 의존 함수 예와 결과 타입을 비교할 수 있다. [판본과 절](curriculum.md#object)

`unbound`의 타입 적용에서는 타입 문맥의 길이가 0인데 인자로 0번 타입 변수를 썼다. 타입 변수의 범위와 항 변수의 범위를 따로 확인하자.

## 계산과 유도

Λα.λx:α.x의 몸에는 숫자 0이 두 번 나온다. lam의 주석 .var 0은 α, 몸의 .var 0은 x다. 바깥 타입은 ∀α.α→α이고 bit를 공급하면 inst가 화살표 양쪽을 bit로 바꾼다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py SystemF
export LEAN_PATH="$PWD/.workbook/SystemF"
cp -n docs/start/SystemF.lean TrialSystemF.lean
lean TrialSystemF.lean
```

## 독립 실습

시작 파일에서 `universal` 앞까지는 제공된 정의·규칙이다. 이 머리말은 그대로 두고 아래의 미완성 증명을 작성한다.

위에서 복사한 [시작 파일](start/SystemF.lean)로 진행한다. universal에서 tabs로 타입 문맥 깊이를 1 늘린다. lam의 Scoped와 var의 문맥 조회를 따로 증명한다. specialized는 tapp의 두 전제를 채운다. unbound에서는 빈 타입 문맥의 #0에 대한 Scoped 전제가 어떤 수식인지 계산한다.

`python3 tools/grade.py SystemF TrialSystemF.lean`으로 확인한다. 타입 인자 자리에 참 리터럴을 넣어 보자. Poly.Tm.tapp로 구문을 만드는 단계와 Poly.Has.tapp로 유도를 만드는 단계 중 어디에서 막히는가? [단서](hints/systemf.md) · [풀이](solutions/systemf.md)

## 확인 문제 채점과 복기

작업본 끝의 `arrowSpecialization` 정리를 완성한다. `python3 tools/grade.py SystemF TrialSystemF.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/systemf.md)와 예측을 대조해 결과를 설명한다.

이 장은 선행 Lean 모듈을 불러온다. 위의 **Lean에서 목표 열기**와 채점 명령으로 로컬에서 진행한다.
