# 영한 용어집

영어로 규칙을 읽다가 한국어 표현이 낯설면 아래의 정의 위치에서 같은 개념이 쓰이는 예를 확인하자. PL의 절 번호는 [한국어 용어집](https://github.com/Maokami/programming-languages/blob/2ae8cd2822a6d771c21c3b94ec007f09f8c01009/verso/PLBook/Ko/Glossary.lean)을 따른다. 표기 선택의 근거와 대학 교재 출처는 같은 판본의 [용어별 근거](https://github.com/Maokami/programming-languages/blob/2ae8cd2822a6d771c21c3b94ec007f09f8c01009/verso/term-evidence.json)에서 확인할 수 있다.

| 영어 | 한국어 | PL 정의 위치 | 이 실습에서의 뜻 | 피할 표기 |
| --- | --- | --- | --- | --- |
| constructor | 생성자 | A.1 | [2장](cases.md)에서 논리합의 왼쪽이나 오른쪽 증거를 담는 `Or.inl`과 `Or.inr` | 구성자 |
| structural recursion | 구조적 재귀 | A.3 | [4장](induction.md)의 개수 함수가 목록의 꼬리에 자신을 적용하는 방식 | 구조 재귀 |
| structural induction | 구조적 귀납법 | A.3 | [4장](induction.md)에서 빈 목록과 머리·꼬리가 있는 목록으로 나누어 증명하는 원리 | 구조 귀납법 |
| induction hypothesis | 귀납가정 | §3.2 | [7장](signals.md)에서 더 작은 유도에 대해 이미 얻은 명제 | 귀납 가설, 귀납가설, 귀납 가정 |
| judgment | 판단 | A.3 | [9장](typing.md)의 `HasType Γ e A`처럼 문맥과 항, 타입 사이에 진술한 관계 | 판정식 |
| inference rule | 추론 규칙 | A.3 | [9장](typing.md)에서 부분 항의 타입 유도로부터 적용 항의 타입 유도를 만드는 규칙 | 추리 규칙 |
| derivation | 유도 | A.3 | [9장](typing.md)에서 특정 타입 판단을 얻기까지 적용한 규칙을 전제부터 쌓은 증거 | 도출 트리 |
| inversion | 역전 | A.3 | [11장](safety.md)에서 주어진 유도의 마지막 규칙을 분석해 전제를 알아내는 방법 | 반전 추론 |
| soundness | 건전성 | A.3 | [20장](soundness.md)에서는 검사기의 성공 결과에서 선언적 타입 유도를 복원하는 방향 | — |
| completeness | 완전성 | A.3 | [12장](inference.md)에서는 타입 유도에서 추론 함수의 성공을 보이는 방향 | — |

`constructor`는 Lean 전술 이름으로도 쓰인다. 명령을 입력하는 자리에서는 영어 철자를 그대로 쓴다. 판단은 명제이고 유도는 그 판단의 증거다. 건전성과 완전성을 말할 때는 어느 계산과 어느 판단을 연결하는지 함께 적는다.
