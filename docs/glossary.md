# 영한 용어집

영어로 규칙을 읽다가 한국어 표현이 낯설면 아래의 정의 위치에서 같은 개념이 쓰이는 예를 확인하자. 표는 [운영 영한 용어집](https://maokami.github.io/programming-languages/glossary/index.html)의 정의 위치를 연결한다. 초기 수업 예시는 [한국어 초안](https://github.com/Maokami/programming-languages/blob/2ae8cd2822a6d771c21c3b94ec007f09f8c01009/verso/PLBook/Ko/Glossary.lean)을 따른다. 표기 선택의 근거와 대학 교재 출처는 같은 판본의 [용어별 근거](https://github.com/Maokami/programming-languages/blob/2ae8cd2822a6d771c21c3b94ec007f09f8c01009/verso/term-evidence.json)에서 확인할 수 있다.

| 영어 | 한국어 | PL 정의 위치 | 이 실습에서의 뜻 | 피할 표기 |
| --- | --- | --- | --- | --- |
| constructor | 생성자 | [§1.1](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s1) | [2장](cases.md)에서 논리합의 왼쪽이나 오른쪽 증거를 담는 `Or.inl`과 `Or.inr` | 구성자 |
| structural recursion | 구조적 재귀 | [§1.2](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s2) | [4장](induction.md)의 개수 함수가 목록의 꼬리에 자신을 적용하는 방식 | 구조 재귀 |
| structural induction | 구조적 귀납법 | [§1.1](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s1) | [4장](induction.md)에서 빈 목록과 머리·꼬리가 있는 목록으로 나누고, 꼬리에 대한 귀납가정으로 머리를 붙인 목록의 명제를 증명하는 원리 | 구조 귀납법 |
| induction hypothesis | 귀납가정 | [§1.1](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s1) | [7장](signals.md)에서 더 작은 유도에 대해 이미 얻은 명제 | 귀납 가설, 귀납가설, 귀납 가정 |
| judgment | 판단 | [§1.3](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s4) | [9장](typing.md)의 `HasType Γ e A`처럼 문맥과 항, 타입 사이에 진술한 관계 | 판정식 |
| inference rule | 추론 규칙 | [§1.3](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s4) | [9장](typing.md)에서 부분 항의 타입 유도로부터 적용 항의 타입 유도를 만드는 규칙 | 추리 규칙 |
| derivation | 유도 | [§1.3](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s4) | [9장](typing.md)에서 특정 타입 판단을 얻기까지 적용한 규칙을 전제부터 쌓은 증거 | 도출 트리 |
| inversion | 역전 | [§1.3](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s4) | [11장](safety.md)에서 주어진 유도의 마지막 규칙을 분석해 전제를 알아내는 방법 | 반전 추론 |
| soundness | 건전성 | [§1.4](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s5) | [20장](soundness.md)에서는 검사기의 성공 결과에서 선언적 타입 유도를 복원하는 방향 | — |
| completeness (evaluation rules) | 완전성 | [§1.4](https://maokami.github.io/programming-languages/chapter-01/index.html#ch01-s5) | [12장](inference.md)에서는 타입 유도에서 추론 함수의 성공을 보이는 방향 | — |

`constructor`는 Lean 전술 이름으로도 쓰인다. 명령을 입력하는 자리에서는 영어 철자를 그대로 쓴다. 판단은 명제이고 유도는 그 판단의 증거다. 건전성과 완전성을 말할 때는 어느 계산과 어느 판단을 연결하는지 함께 적는다.

오학주 『프로그래밍 언어의 원리』에서 생성자는 §2.1(56쪽), 구조적 귀납법과 귀납가정은 §1.3(25–26쪽), 추론 규칙은 §3.2.2(95–96쪽)에 용례가 있다. 문헌에는 귀납 가정과 귀납가정이 모두 쓰이며 이 실습집은 PL의 붙여쓰기를 따른다. 나머지 여섯 항목은 PL 용어집의 선택을 따른다. [대학 교재](https://prl.korea.ac.kr/courses/cose212/2025/pl-book.pdf)

운영판에서 완전성의 표제어는 평가 규칙의 완전성이다. 이 실습집은 12장 타입 추론에 같은 개념을 적용해 타입 유도가 있으면 추론이 성공하는 방향을 증명한다. 판단을 뜻할 때 판정식을 피한다. 참·거짓을 계산하는 식을 가리키는 판정식은 허용한다.

자동 검사는 타입·평가 판정식처럼 판단을 직접 지칭하거나 판정식을 유도한다고 쓴 문장을 표시한다. 그 밖의 모호한 용례는 편집자가 원문에서 계산식인지 유도할 판단인지 대조한다.
