# 8. 바인더 아래의 거리

P §3.1.4·3.6.2, T §6.1–2와 N §1.4–6에서 자유 변수와 대입을 확인한다. 7장의 조건식에 변수, 함수, 적용을 더한다. 이름이 같은 두 변수를 구별하기 위해 가장 가까운 바인더부터 0, 1, …로 센다. [판본과 절](curriculum.md#object)

## 손으로 따라가기

λx.λy.x의 몸은 #1이다. 안쪽 함수 λy.#1에 바깥 x 대신 열린 #0을 넣는다고 하자. 바인더를 하나 지나므로 대입할 항은 #1이 된다. 결과 λy.#1은 여전히 바깥을 본다. λy.#0을 얻었다면 y가 들어온 변수를 가로챘다.

## 독립 실습

[시작 파일](start/Binding.lean)을 TrialBinding.lean으로 복사한다. Ty와 Tm의 고정 머리말을 보존한다. liftRen의 0과 후속자 가지를 작성한다. 0은 새 바인더가 소유한다. liftSub에서는 바깥에서 들고 온 항 전체에 rename Nat.succ를 적용한다. rename_id는 항의 구조에 귀납하고, free_stays_free는 계산으로 확인한다.

저장소 루트에서 `python3 tools/grade.py Binding TrialBinding.lean`을 실행한다. 채점기는 필요한 선행 장을 임시 디렉터리에서 컴파일한다. 입력과 결론 사이에 있는 문맥을 종이에 따로 적어 본다.

σ가 #0을 #2로 보낸다면 λ.#1의 몸은 얼마가 되는가?

9장에서 이 인덱스로 문맥의 타입을 조회한다. [단서](hints/binding.md) · [변형 문제 풀이](solutions/binding.md)

## 예측을 검증하는 추가 실습

람다 아래에서 묶인 변수와 자유 변수의 이동량을 비교한다. **rename Nat.succ가 람다 본문의 인덱스 0과 1을 각각 어디로 보내는가?** [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/12)에 예측과 이유를 먼저 한 줄로 적는다.

시작 파일을 복사한 작업본에서 마지막 확인 문제의 주석을 풀고 빈 증명을 완성한다. `python3 tools/grade.py Binding TrialBinding.lean`로 검사한 뒤 첫 진단이나 통과한 식을 기록한다. [풀이](solutions/binding.md)의 근거와 대조해 예측을 유지하거나 고친 이유를 이슈에 남긴다.
