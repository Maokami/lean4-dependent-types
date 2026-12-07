# 4. 두 묶음을 이어도 개수는 보존될까?

**시작 파일을 열기 전에** 목록 끝에 라벨 하나를 붙일 때 개수의 변화를 증명한다. 새 라벨의 숫자를 0으로 바꾸면 증가량도 바뀌는가? [학습 이슈](https://github.com/Maokami/lean4-dependent-types/issues/5)에 예측과 근거를 한 줄 적은 뒤 아래 실습을 시작한다.

도장 번호 목록을 세는 labels는 같은 번호도 매번 한 장으로 센다. 두 묶음을 이은 뒤 센 수가 따로 센 수의 합이라는 계약을 증명하자. 원서 §6.4.3은 재귀 호출과 귀납가정이 같은 작은 입력을 참조하는 이유를 설명한다. §6.4.5에서 목록의 두 생성자를 확인한다. [원서 위치](sources.md)

빈 목록의 개수는 0이다. `x :: tail`에서는 x의 값과 무관하게 꼬리의 개수에 1을 더한다. 따라서 [80, 80, 0]을 세는 과정은 빈 꼬리에서 0을 돌려준 뒤 세 번 증가해 3에서 끝난다. `xs ++ ys` 역시 왼쪽 목록을 따라 재귀하므로 왼쪽을 기준으로 나누면 두 재귀가 같은 방향으로 진행된다.

`labels_join`은 임의의 두 목록에 대한 등식이다. 두 번째 목록을 그대로 둔 채 첫 번째 목록의 꼬리에서 얻은 등식을 사용한다.

## 독립 실습

[시작 파일](start/Induction.lean)을 TrialInduction.lean으로 복사한다. labels와 labels_join의 이름을 유지한다. 두 계산식을 채운 뒤 #eval의 출력을 예측한다. labels_join을 rfl 하나로 풀어 본다. 임의의 xs를 보는 동안에는 빈 목록 식과 cons 식 중 어느 것을 펼쳐야 하는지 알 수 없다.

`induction xs with`로 나누면 두 가지가 생긴다. `| nil => ...`과 `| cons x tail ih => ...`의 점 세 개를 각각 채워 보자. 수식에서 `(x :: tail) ++ ys`는 왼쪽 목록에 머리를 붙인 뒤 ys를 잇는 식이다.

| 시점 | Lean이 요구하는 등식 | 다음에 쓸 근거 |
| --- | --- | --- |
| nil 직후 | `labels ([] ++ ys) = labels [] + labels ys` | 왼쪽 빈 목록의 append와 labels를 펼치면 `labels ys = 0 + labels ys`다. 변수에 대한 왼쪽 0은 `Nat.zero_add`로 정리한다. |
| cons 직후 | `labels ((x :: tail) ++ ys) = labels (x :: tail) + labels ys` | 이 시점에는 ih의 왼쪽이 보이지 않는다. `List.cons_append`와 labels의 cons 식을 펼친다. |
| 펼친 뒤 | `(labels (tail ++ ys)).succ = (labels tail).succ + labels ys` | 이제 ih가 꼬리의 개수를 두 묶음의 합으로 다시 쓴다. |
| ih 적용 뒤 | `(labels tail + labels ys).succ = (labels tail).succ + labels ys` | 오른쪽 덧셈에 `Nat.succ_add`를 적용해 양변을 같은 모양으로 만든다. |

표는 cons의 계산식을 `(labels tail).succ`로 쓴 경우다. `labels tail + 1`로 정의했다면 펼친 직후 목표는 `labels (tail ++ ys) + 1 = (labels tail + 1) + labels ys`다. ih로 다시 쓰면 왼쪽은 `(labels tail + labels ys) + 1`이 된다. 자연수에서 `k + 1`은 `k.succ`로 계산되므로 마지막 줄에서도 같은 `Nat.succ_add`를 쓸 수 있다.

`simp only [규칙1, 규칙2]`는 나열한 규칙으로 식을 정리한다. 각 시점에 한 규칙씩 적용하고 남은 목표를 살펴보자. `python3 tools/grade.py Induction TrialInduction.lean`으로 검사한다. 변형 문제로 정의에서 머리 한 장을 세지 않게 바꾸고, 합 정리는 여전히 참일 수 있는데도 구체 사례 검사에서 걸리는 이유를 설명한다.

[힌트](hints/induction.md) · [풀이](solutions/induction.md) · [5장](slots.md)

[응용편 3장 시작 파일 · 비공개 저장소](https://github.com/Maokami/lean4-compiler-verification/blob/9d92df64d7bb8a4b24089129962604f9518d2000/pilot/Chapter03/Start.lean)

## 확인 문제 채점과 복기

작업본 끝의 `labelsSnoc` 정리를 완성한다. `python3 tools/grade.py Induction TrialInduction.lean`로 채점하고 첫 진단이나 통과 근거를 기록한다. [분리 풀이](solutions/induction.md)와 예측을 대조해 결과를 설명한다.

## 브라우저에서 실습하기

저장소 루트에서 `python3 tools/browser_lab.py Induction`을 실행한다. 열린 브라우저에서 시작 파일을 편집하고 **저장하고 Lean 검사**를 누르면 이 컴퓨터의 Lean 진단이 표시된다. 다시 실행하면 `.workbook/browser/TrialInduction.lean`에 저장한 사본에서 이어간다.

**저장하고 공식 채점**을 누르면 바로 이 사본을 검사한다. 터미널에서는 `python3 tools/grade.py Induction .workbook/browser/TrialInduction.lean`으로 같은 결과를 확인한다. **편집본 .lean 내려받기**는 저장 전 수정도 포함한다.
