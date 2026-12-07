# Lean 4 의존 타입 실습집 과정표

Verso 이전을 마친 21개 장의 구성을 정리한 편집자용 문서다. 독자용 안내가 아니다. 장 제목은 한국어판 `verso/DTBook/Translations/ChNN.lean`의 제목이고, Lean 선언 이름은 영어 정본 `verso/DTBook/ChNN.lean`의 해답 절에서 가져왔다. 둘이 어긋나면 Lean 파일이 정본이다.

## 1. 조건

- 독자는 증명 경험이 적은 엔지니어이고 혼자 공부한다. 발표자, 모임, 회차 길이는 없다.
- 영어 정본과 한국어 번역 두 판을 둔다. 두 판은 같은 장 구조와 같은 Lean 선언을 가진다.
- 모든 Lean 코드는 Verso 빌드에서 검사된다. 검사를 거치지 않는 코드 블록을 본문 정리에 쓰지 않는다.
- Lean은 v4.36.0이다.

## 2. 과정의 주장

독자는 먼저 명세를 Lean 명제로 쓰고 증명하는 법을 익힌다(1–6장). 다음으로 작은 객체언어를 정의하고 그 언어의 평가, 바인딩, 타입 규칙 위에서 메타이론을 증명한다(7–14장). 마지막으로 의존 타입을 가진 작은 코어 언어의 검사기가 건전하다는 것, 곧 검사기가 성공을 돌려주면 선언적 타입 유도를 복원할 수 있음을 증명한다(15–20장). 21장은 Pie식 `claim`/`define`과 Lean 선언을 견주는 보충이다.

## 3. 구성 원리

- **Lean 모듈 사슬.** 장 사이의 의존은 `import DTBook.ChMM`으로 표현한다. 8→9→10→11→13, 9→12, 8→14, 16→17→18→19→20이 사슬이다. 1–6장, 7장, 15장, 21장은 어느 장도 가져오지 않는다. 7장은 Lean 모듈로는 독립이며, 8장 이후의 평가 전략을 읽기 위한 배경이다.
- **기준 풀이의 재사용.** 뒤 장은 앞 장의 기준 풀이를 가져와 쓴다. 예를 들어 9장은 8장의 치환 정의를, 11장은 10장의 약화·치환 정리를, 20장은 19장의 검사기를 쓴다. 따라서 앞 장의 해답 이름과 진술을 바꾸면 뒤 장의 빌드가 깨진다.
- **네임스페이스.** 7장은 `Booleans`, 8–13장은 `STLC`, 14장은 `SystemF`, 15장은 `Cube`, 16–20장은 `Core`를 쓴다. 1–6장과 21장은 `ChNN`을 쓴다.
- **범위의 한계를 장마다 적는다.** 검사기와 정규화처럼 오해하기 쉬운 장은 무엇을 보장하지 않는지 표에 적는다.

## 4. 장 표

원서 열의 약어는 다음과 같다. P는 Mimram, *Program = Proof*(2026-12-03 편집본), T는 Pierce, *Types and Programming Languages*, N은 Nederpelt–Geuvers, *Type Theory and Formal Proof*, LT는 *The Little Typer*다. 절 번호는 각 장의 "Sources and Formalization" 절에서 옮겼다. 선수 장은 `import`로 가져오는 장이며, 없으면 `-`로 적는다.

### 1부 Lean으로 쓰는 명세와 증명 (1–6장)

| 장 | 제목 | 선수 장 | 대표 정리·연습 | 원서 절 | 범위의 한계 |
|---|---|---|---|---|---|
| 1 | 함수와 함의 | - | `composeTerm`, `composeTactic`, `composeThree` | P §0.2, §2.2.4, §4.1.4·7. N §2.4 | 증명 항과 전술의 대응까지. 연습은 직접 작성 |
| 2 | 도입과 제거 | - | `collapseOr`, `collapseOrRight` | P §2.2.4. Thompson 4장(규칙 대조용) | 논리곱·논리합의 도입·제거 규칙. 누락 분기의 오류 읽기 |
| 3 | 계산과 동등성 | - | `transport`, `addOne_congr`, `addOne_congr_symm`, `addOne_twice_congr` | P §6.6.1–2, §8.1.4 | 계산으로 닫히는 목표와 가설로 다시 써야 하는 목표의 구별 |
| 4 | 귀납과 재귀 | - | `len_eq_length`, `len_append`, `len_snoc` | P §6.4.3, §6.4.5 | `List Nat`에 한정. 일반 귀납 원리는 다루지 않음 |
| 5 | 길이와 위치 | - | `last3`, `last4`, `oldLast` | P §6.4.7–8, §8.1.10. LT 6장, 14장 | 실험 중심. 배열 기반 `Vector`와 `Fin`의 증명 필드는 Lean 고유 |
| 6 | 검사를 거친 조회 | - | `checkIndex_val`, `checkIndex_exists`, `checkIndex_none`, `getChecked_some`, `getChecked_none`, `getChecked_zero` | P §6.4.6–8, §8.1.10 | 검사기와 조회의 명세는 이 책이 정함. 원서 정리의 번역이 아님 |

### 2부 객체언어의 평가·바인딩·타입 (7–14장)

| 장 | 제목 | 선수 장 | 대표 정리·연습 | 원서 절 | 범위의 한계 |
|---|---|---|---|---|---|
| 7 | 불 조건식의 한 걸음 축약 | - | `Booleans.stepNested`, `noDirectStep`, `deterministic`, `onlyStep` | P §1.4.3. T §3.5 | 불리언과 조건식 조각만. 두 걸음을 한 걸음으로 유도할 수 없음을 보임 |
| 8 | 변수, 바인더, de Bruijn 인덱스 | - | `STLC.rename_id`, `free_stays_free`, `renameAcrossBinder` | P §3.1.4, §3.6.2, §4.1. T §6.1–2 | 동시 치환 방식. 이름 있는 치환은 비교용으로만 언급 |
| 9 | 문맥과 타입 유도 | 8 | `STLC.boolId`, `emptyVar`, `app_inv`, `applyBoolId` | P §4.1.2–4. N §2.4. T §9.2 | 주석 있는(Church식) 단순 타입 람다. 타입 추론은 12장 |
| 10 | 약화와 치환 | 9 | `STLC.renames`, `weaken`, `substitutes`, `betaType` | P §4.1.5. N §2.10. T §9.3 | 타입을 유지하는 renaming과 치환까지. 평가는 다루지 않음 |
| 11 | 타입 안전성: 진행과 보존 | 10 | `STLC.progress`, `preservation`, `reachableType`, `safe` | P §1.4.3, §4.1.8. T §8.3, §9.3 | 값 호출, 닫힌 항에 한정. 진행은 열린 항에 성립하지 않음 |
| 12 | 주석 있는 항의 타입 추론 | 9 | `STLC.infer`, `infer_sound`, `infer_complete`, `infer_iff` | P §4.1.6. N §2.7–8 | 주석이 있는 항만. 주석 없는 항의 단일화 추론은 다루지 않음 |
| 13 | 논리 관계에 의한 정규화 | 11 | `STLC.fundamental`, `normalize`, `literalHalts` | P §4.2.5. T §12.1 | 약한 정규화(값에 도달함). 모든 평가 경로의 종료는 아님 |
| 14 | System F: 타입에 대한 추상화 | 8 | `SystemF.universal`, `specialized`, `unbound`, `arrowSpecialization` | T §23.3. N §3.1–5. P §8.1.10 | 타입 유도까지. 안전성과 정규화는 증명하지 않음 |

### 3부 의존 타입과 작은 코어 검사기 (15–20장)

| 장 | 제목 | 선수 장 | 대표 정리·연습 | 원서 절 | 범위의 한계 |
|---|---|---|---|---|---|
| 15 | 의존의 세 축: 람다 큐브 | - | `Cube.poly_iff`, `operator_iff`, `family_iff`, `operatorOnly` | N §6.1–2. T §23.3, §30.1. P §8.1.10 | sort 쌍의 형성 규칙만. 각 체계의 메타이론은 다루지 않음 |
| 16 | 문맥과 의존 곱 | - | `Core.sampleCtx`, `identityFamily`, `identityTerm`, `dependentApp`, `captureBoundary`, `nestedIndex` | P §8.1.2·3·6·10. N §5.2. T §30.5 | Π 중심의 작은 코어. 치환 포획 경계를 반례로 보임 |
| 17 | 변환: 타입 안의 계산 | 16 | `Core.aliasBeta`, `opaqueName`, `changeType`, `betaJoin`, `syntaxDiffers` | P §8.1.4·7, §6.6. N §9.5–7 | 머리 βδ 축약 경로의 공통 도착점. 합동 닫힘인 정의적 동등성보다 작음 |
| 18 | 자기 자신을 담지 않는 우주 | 17 | `Core.univNormal`, `apart`, `noSelf`, `apartOneTwo` | P §8.2.1·3·4. N §4.2 | `U i : U i` 거부는 이 코어의 규칙에 한함. 일반적인 모순 증명(Girard)은 다루지 않음 |
| 19 | 양방향 타입 검사기 | 18 | `Core.inferCore`, `checkCore`, `aliasAccepted`, `aliasExhausted`, `piResult`, `fuelBoundary` | P §4.4.5, §8.1.10. N §2.8 | 깊이와 연료를 제한한 알고리즘. 소진은 시간 초과이며 유도 불가능의 증거가 아님 |
| 20 | 검사기의 건전성 | 19 | `Core.inferSound`, `checkSound`, `checkedTyping`, `badContext`, `wrongSubstitution`, `badConversion` | P §8.1.5·6·10·11. N §9.7–9 | 성공 결과만 보장한다. `mismatch`와 `exhausted`는 유도 불가능을 뜻하지 않음. 완전성, 결정가능성, CoC 전체는 범위 밖 |

### 보충

| 장 | 제목 | 선수 장 | 대표 정리·연습 | 원서 절 | 범위의 한계 |
|---|---|---|---|---|---|
| 21 | 보충: 값과 타입 | - | `plusTwo`, `fitsTwoMore`, `tally` | LT 1–2장 | 읽기 보조. 이후 장이 가져오지 않음 |

## 5. 원서 판본과 이용 조건

세부 판본과 쪽 링크는 교재 부록 `verso/DTBook/Sources.lean`이 정본이고, 아래는 요약이다.

- P는 저자 강의 사이트의 전체 PDF다. 2026-12-07에 대조한 파일은 §0.10에 2026-12-03 편집본으로 적혀 있고 527쪽이며, SHA-256은 `65a2e7e065e4150dfb56f7c7bc3e0219b0bb31a87623537b4d08c5b446fa5d7e`다. 무료 열람은 확인했으나 본문 번역·재배포를 포괄 허용하는 조건은 찾지 못했다. 이 책은 절 번호와 쪽 링크로 가리키기만 한다.
- T는 MIT Press 2002년판이다. 확인한 페이지에 전문 재배포 허가는 없고, 전재·번역은 출판사 절차를 따라야 한다.
- N은 Cambridge University Press 2014년판이다(ISBN 9781107036505, DOI 10.1017/CBO9781139567725). 판권면은 법정 예외와 단체 이용허락 범위 밖의 복제에 서면 허가를 요구한다.
- LT는 MIT Press 책이다. 자유 재이용 허가를 확인하지 못했다. Thompson의 *Type Theory and Functional Programming*은 저자가 원판 PDF를 무료로 배포하지만 번역·재배포 조건은 확인하지 못했다.
- 실습, 정리 진술, 증명, Lean 답안은 이 책이 직접 작성했고 원서의 코드와 연습문제를 옮겨 싣지 않았다. 원서에 있는 정리와 대응하는 경우는 장 끝의 "Sources and Formalization" 절에 정리 번호별로 적는다.
