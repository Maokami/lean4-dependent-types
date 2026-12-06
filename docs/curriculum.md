# 학습 과정표

선독의 §는 모두 Samuel Mimram의 *Program = Proof* 절 번호다. 아래 실습집은 여섯 장 순서로 진행한다. 첫날에는 1장 하나를 끝내고 출고 증빙을 직접 만들어 본다. 원서 없이 먼저 실행해도 된다. [원서 판본과 쪽별 링크](sources.md)

| 장 · 본문 | 원서 선독 | 혼자 설명할 수 있어야 하는 것 | 시작 파일 · 검사 이름 | 막힐 때 · 마친 뒤 |
| --- | --- | --- | --- | --- |
| [1. 함수와 함의](first.md) | §0.2, §2.2.4, §4.1.4·7 | 두 규칙을 명제로 적고 합성 증명 항과 전술을 쓴다. | [FirstProof](start/FirstProof.lean) | [힌트](hints/first.md) · [풀이](solutions/first.md) |
| [2. 도입과 제거](cases.md) | §2.2.3–5 | 접수 경로를 나눠 논리곱을 만들고 누락 분기의 오류를 읽는다. | [Cases](start/Cases.lean) | [힌트](hints/cases.md) · [풀이](solutions/cases.md) |
| [3. 계산과 동등성](equal.md) | §6.6.1–2, §8.1.4 | 계산으로 닫히는 목표와 가설로 다시 써야 하는 목표를 구별한다. | [Equal](start/Equal.lean) | [힌트](hints/equal.md) · [풀이](solutions/equal.md) |
| [4. 귀납과 재귀](induction.md) | §6.4.3, §6.4.5 | 묶음의 개수를 정의하고 이어 붙이기에 대한 정리에 귀납가설을 적용한다. | [Induction](start/Induction.lean) | [힌트](hints/induction.md) · [풀이](solutions/induction.md) |
| [5. 길이와 위치](slots.md) | §6.4.7–8, §8.1.10 | Vector의 길이와 Fin의 상한을 연결하고 빈 입력을 설명한다. | [Slots](start/Slots.lean) | [힌트](hints/slots.md) · [풀이](solutions/slots.md) |
| [6. 검사를 거친 조회](bound.md) | §6.4.6–8, §8.1.10 | 검사기를 구현하고 검사기의 세 성질과 성공한 위치의 조회 합성 정리를 증명한다. | [Bound](start/Bound.lean) | [힌트](hints/bound.md) · [풀이](solutions/bound.md) |

## 실습과 상태 확인

각 장 첫 실습에 적힌 이름으로 시작 파일을 복사해 편집한다. 1장은 Trial.lean, 2장부터는 TrialCases.lean처럼 장마다 사본을 따로 둔다. `python3 tools/grade.py 검사이름 사본경로`을 실행하면 풀이를 열지 않고 공개 명세를 확인할 수 있다. 시작 파일의 선언 이름을 유지한다. 미완성 증명(sorry)이나 새 공리에 의존하면 채점이 실패한다. 표준 기초 공리 propext, Classical.choice, Quot.sound를 이용하는 증명은 허용한다. Lean 4.36에서 native_decide는 계산 결과를 새 공리로 추가하므로 이 실습의 닫힌 수 비교에는 decide를 쓴다. 일반 Lean 경고는 출력되며 타입과 증명 검사를 통과하면 채점 결과는 통과다. 어떤 명제를 입력받았고 어떤 가설로 닫았는지 말로도 설명한다. 5장 시작 파일은 정상 실행되는 실험 뼈대이고, 나머지는 처음부터 채울 구멍이 있다.

여섯 장은 원고와 기준 풀이를 작성하고 pod에서 Lean 4.36.0으로 검산한 상태다. 자동 검사는 각 완성본의 타입 계약, 미작성 시작본의 채점 거절, 단원별 반례를 확인한다. caa45b7 판본은 여섯 장 독립 풀이를 마쳤다. 이 교정판에는 그 검토에서 확인한 누락 과제와 채점 검사를 추가했다. 저장소의 각 버전에서 같은 검사를 반복하는 방법은 `python3 tools/check.py`다.

## 별도 응용편을 읽는 시점

*Lean 4로 컴파일러 검증하기*는 자체 시작 파일과 실행 순서를 가진 별도의 1–6장 과정이다. 같은 장 번호라도 학습 목표가 다르다. 여기서는 다음 위치에서 이어 볼 수 있다.

- 3장을 푼 뒤 응용편 1장의 computed에서 구체 행렬의 전치 후 모양을 계산하는 등식을 찾는다. 변수의 등식을 다룬 이번 장의 증명과 비교한다. [응용편 1장 시작 파일](https://github.com/Maokami/lean4-compiler-verification/blob/9d92df64d7bb8a4b24089129962604f9518d2000/pilot/Chapter01/Start.lean)
- 4장을 푼 뒤 응용편 3장의 sampleTree와 duplicateAtRoot를 읽는다. 단일 꼬리를 가진 목록에서 두 자식을 가질 수 있는 식 트리로 입력이 바뀐다. [응용편 3장 시작 파일](https://github.com/Maokami/lean4-compiler-verification/blob/9d92df64d7bb8a4b24089129962604f9518d2000/pilot/Chapter03/Start.lean)
- 6장을 푼 뒤 응용편 5장의 pairLoads와 6장의 rightFirst를 찾아본다. 자료 한 칸 조회의 계약에서 명령열 실행 결과 보존으로 질문이 커진다. 실행은 응용편 README의 첫 세션부터 시작한다. [응용편 5장](https://github.com/Maokami/lean4-compiler-verification/blob/9d92df64d7bb8a4b24089129962604f9518d2000/pilot/Chapter05/Start.lean) · [응용편 6장](https://github.com/Maokami/lean4-compiler-verification/blob/9d92df64d7bb8a4b24089129962604f9518d2000/pilot/Chapter06/Start.lean) · [응용편 README](https://github.com/Maokami/lean4-compiler-verification/blob/9d92df64d7bb8a4b24089129962604f9518d2000/pilot/README.md)
