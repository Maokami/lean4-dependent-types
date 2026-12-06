# 12. 타입 주석으로 단순 타입 추론하기

9장에서 유도를 손으로 쌓았다. P §4.1.6, N §2.7–8을 읽고 주석 있는 람다의 타입을 계산하는 함수를 만든다. [판본과 절](curriculum.md#object)

## 손으로 따라가기

λx:bit.x의 몸을 [bit]에서 계산하면 some bit다. 함수 타입을 씌우면 some (bit → bit)다. true false는 함수 자리에 bit가 나와 실패한다. 조건이 참이라도 두 후보의 타입이 다르면 gate의 유도를 만들 수 없어 실패한다.

## Lean에서 목표 열기

저장소 루트에서 다음 명령을 실행한다. 준비 명령은 선행 장만 컴파일한다. 마지막 명령의 미해결 목표를 보면서 사본을 편집한다. 같은 셸에서 Lean 편집기를 시작하면 아래 모듈 경로도 이어받는다.

```sh
python3 tools/prepare.py Inference
export LEAN_PATH="$PWD/.workbook/Inference"
cp docs/start/Inference.lean TrialInference.lean
lean TrialInference.lean
```

## 독립 실습

위에서 복사한 [시작 파일](start/Inference.lean)로 진행한다. infer의 람다 가지에서는 주석을 문맥 앞에 둔다. 적용에서는 함수의 정의역과 인자 결과를 비교한다. infer_complete는 유도에 귀납하고 infer_sound는 항에 귀납해 성공한 하위 계산을 유도로 바꾼다. 마지막에 두 방향을 묶는다.

저장소 루트에서 `python3 tools/grade.py Inference TrialInference.lean`을 실행한다. 채점기는 필요한 선행 장을 임시 디렉터리에서 컴파일한다. 입력과 결론 사이에 있는 문맥을 종이에 따로 적어 본다.

gate true false (λx:bit.x)를 실행하면 false에 도달한다. 타입 추론 결과도 성공하는가?

13장에서는 닫힌 유도로부터 실행의 값 도달을 얻는다. [단서](hints/inference.md) · [변형 문제 풀이](solutions/inference.md)

## 예측을 검증하는 추가 실습

조건문의 가지 타입이 달라질 때 추론 결과를 구별한다. **거짓 조건의 선택되지 않는 가지에 함수를 넣으면 추론은 성공하는가?** [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/21)에 예측과 이유를 먼저 한 줄로 적는다.

시작 파일을 복사한 작업본에서 마지막 확인 문제의 주석을 풀고 빈 증명을 완성한다. `python3 tools/grade.py Inference TrialInference.lean`로 검사한 뒤 첫 진단이나 통과한 식을 기록한다. [풀이](solutions/inference.md)의 근거와 대조해 예측을 유지하거나 고친 이유를 이슈에 남긴다.
