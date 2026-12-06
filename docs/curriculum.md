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

<a id="object"></a>

## 객체언어와 의존 타입 이론

장 번호는 이 실습집 기준이다. 표의 P는 Mimram의 2026-12-03 편집본, T는 Pierce의 MIT Press 2002년판, N은 Nederpelt·Geuvers의 Cambridge 2014년판이다. P의 저자 PDF와 목차, T의 출판사 목차와 §12.1, N의 출판사 앞부분 목차에서 절의 범위를 대조했다. N의 ISBN은 9781107036505이며 DOI는 10.1017/CBO9781139567725다. N의 판권면은 법정 예외·라이선스 외 복제에 서면 허가를 요구한다. T에는 MIT Press의 전재·번역권 절차가 적용된다. P의 무료 열람본에는 번역·재배포에 대한 포괄 허가를 확인하지 못했다. 실습의 항, 유도 문제와 Lean 답안은 직접 작성한다. [P의 판본 기록](sources.md) · [T 출판사 목차](https://mitpress.ublish.com/book/types-and-programming-languages) · [N 출판사 목차와 판권](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf)

`⊢` 오른쪽은 실습 언어의 판단이며 Lean의 `Prop` 안에 그 판단의 유도 나무를 정의한다. #0은 가장 가까운 바인더를 가리킨다. 표의 화살표 뒤 숫자는 해당 정의를 다시 쓸 장이다.

| 장 · 선수 | 판본·절 | 공유할 정의 → 사용처 | 성공 예와 경계 사례 | Lean에서 제출할 증명 · 상태 |
|---|---|---|---|---|
| [7 한 걸음 평가](signals.md) · 4,6 | P §3.2.3–5, T §3.5 | Bool 항과 Step → 11의 조건식 규칙 | 중첩 조건의 조건만 한 걸음 줄임 / 두 걸음을 한 걸음으로 유도할 수 없음 | 같은 출발점의 두 Step 도착점이 같다 · 본문·실습·답안 작성 |
| [8 바인딩](binding.md) · 7 | P §3.1.4, N §1.4–6 | Tm, rename, subst → 9–13 | λ.#1에 열린 #0을 대입하면 λ.#1 / λ.#0이면 포획 | 바인더 아래 확장과 항등 renaming, 치환 계산 · 본문·실습·답안 작성 |
| [9 단순 타입](typing.md) · 8 | P §4.1.2–5, N §2.4 | Ty, 문맥, HasType → 10–13 | 빈 문맥의 Bool 항등 함수 / 빈 문맥 #0 | 적용 유도에서 함수와 인자 전제 복원 · 본문·실습·답안 작성 |
| [10 문맥 확장](transport.md) · 9 | P §4.1.5, N §2.10 | 타입 보존 renaming·동시 치환 → 11,13 | Bool 가정 앞에 가정을 추가하면 #0이 #1 / 그대로면 다른 타입 참조 | 가정별 타입 보존에서 항 전체의 약화·치환 도출 · 본문·실습·답안 작성 |
| [11 안전성](safety.md) · 7,10 | P §4.1.8, T §8.3 | 값, 값 우선 Step, Steps → 13 | 항등 함수를 참에 적용하면 참 / 열린 #0은 멈춤 | 닫힌 유도의 progress, 한 걸음 preservation, 도달점의 안전성 · 본문·실습·답안 작성 |
| [12 주석 기반 추론](inference.md) · 9–11 | P §4.1.6, N §2.8 | infer와 HasType → 19의 비교 기준 | Bool 항등 함수의 타입 반환 / 참을 함수로 적용하면 none | infer Γ t = some A ↔ HasType Γ t A · 본문·실습·답안 작성 |
| 13 값 도달 · 10–12 | P §4.2.5, T §12.1 | 타입별 논리관계, 닫는 치환 → 14의 확장 전 기준 | 닫힌 항등 함수 적용은 값에 도달 / 열린 변수는 전제 밖 | 기본 정리와 닫힌 항의 ∃ v, Steps t v ∧ Value v · 계획 |
| 14 System F · 8,9,13 | P §4.1.4, N §3.1–5 | 타입 바인더·타입 치환 → 15 | 다형 항등 함수에 Bool 타입 적용 / 항 true를 타입 인자로 쓸 수 없음 | 타입 추상화와 명시적 타입 적용 유도, 결과 타입 계산 · 계획 |
| 15 람다 큐브 · 14 | P §8.1.9–10, N §6.1–2 | sort 쌍별 곱 형성 관계 → 16 | 항의 타입 의존, 타입의 타입 의존, 타입의 항 의존을 각각 켜면 해당 곱 형성 / 끄면 같은 쌍 거부 | 세 선택 축 각각의 허용 유도와 부정 · 계획 |
| 16 의존 곱 · 8,15 | P §8.1.2·6·10, N §5.2 | WF, Π, 타입 판단 → 17–20 | f : Πx:A.B x이면 f a : B a / 인자를 바꾸지 않은 B #0은 빈 문맥에서 범위 밖 | 문맥 확장, 형성·도입·제거 유도와 결과 치환 · 계획 |
| 17 변환 · 16 | P §8.1.4·7, N §9.5–7 | βδ 변환 증거 → 19,20 | 정의 별칭을 펼치고 항등 함수를 적용하면 인자 / 미등록 이름은 펼칠 수 없음 | 변환에 의한 타입 교체, 명제적 등식 증거와의 구별 · 계획 |
| 18 우주 · 16,17 | P §8.2.1·4, N §4.2 | U i와 Π의 레벨 규칙 → 19,20 | U 0 : U 1 / U 0 : U 0 거부 | 우주 규칙 역전과 자기 타입화 반례 · 계획 |
| 19 양방향 검사 · 12,16–18 | P §4.4.5·8.1.10, N §2.8 | infer/check, 연료 제한 변환 → 20 | 충분한 연료로 별칭을 펼쳐 검사 / 연료 부족은 소진, 다른 우주는 불일치 | 성공·거부·소진 계산 예와 Π 제거 결과 치환 · 계획 |
| 20 검사 건전성 · 19 | P §8.1.5–11, N §9.7–9 | 선언적 유도와 검사 계약 → 최종 종합 | 의존 적용 성공 / 범위 밖 문맥, 포획 치환, 자기 우주, 변환 불일치 | 성공한 추론·검사에서 적형 문맥의 유도 복원 및 네 반례 · 계획 |

실습은 7–12, 13–18, 19–20장 순서로 제공한다. 마지막 정리의 범위는 위 문법의 검사 성공 경로다. 일반적인 의존 타입 이론의 결정가능성이나 CoC 전체 구현은 다루지 않는다.
