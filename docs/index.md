# Lean 4로 읽는 The Little Typer

*Reading The Little Typer with Lean 4*  
**Pie에서 Lean으로 옮겨 배우는 의존 타입**

Daniel P. Friedman과 David Thrane Christiansen의 원서를 곁에 두고 공부하는 개인 학습용 독립 교재다. 예제와 실습은 이 교재를 위해 작성했다. 장 제목과 쪽수는 [MIT Press 공식 목차](https://mitpress.ublish.com/book/the-little-typer)에서 확인할 수 있다.

| 원서에서 읽을 곳 | Lean에서 직접 열 파일 |
| --- | --- |
| 1장 *The More Things Change, the More They Stay the Same* (2쪽), 2장 *Doin’ What Comes Naturally* (32쪽) · 식의 타입과 자연수 | [값을 예측하는 시작 파일](start/Values.lean) |
| 6장 *Precisely How Many?* (128쪽), 14장 *There’s Safety in Numbers* (294쪽) · 길이에 맞는 위치 | [길이를 바꾸는 시작 파일](start/Slots.lean) |

식의 값을 구해 본 프로그래머를 위한 두 번의 실험이다. 먼저 식 하나가 내놓는 값과 그 식에 붙는 타입을 따로 기록한다. 이어서 길이라는 값이 함수의 인자 타입 안에 나타날 때, 허용되는 호출이 어떻게 달라지는지 본다. 증명 경험은 필요 없다.

## 원서와 함께 읽기

Daniel P. Friedman과 David Thrane Christiansen의 *The Little Typer*를 옆에 두었다면 아래 쪽에서 시작한다. 쪽수는 출판사가 표시한 각 장의 시작 쪽이다. 순서대로 완독하지 않아도 실습을 진행할 수 있다. [MIT Press 공식 목차](https://mitpress.ublish.com/book/the-little-typer)

| 원서 위치 | 여기서 해 볼 질문 | Pie에서 Lean으로 |
| --- | --- | --- |
| 1장, 2쪽 · 2장, 32쪽 | [1단원](values.md)에서 계산 전후에 무엇이 유지되는가? | Pie의 claim과 define은 이름에 기대하는 타입과 그 이름의 내용을 나누어 적는다. Lean에서는 두 정보를 한 def 안에 적고, #check로 타입을, #eval로 실행 결과를 따로 관찰한다. |
| 5장, 108쪽 · 6장, 128쪽 | [2단원](slots.md)에서 항목을 한 개 추가하면 컨테이너 타입에 그 변화가 보이는가? | Pie의 List와 Vec를 구분하는 질문을 Lean의 List와 Vector에 옮긴다. Lean의 Vector는 배열과 크기에 대한 증명을 묶는다. Pie의 벡터 생성자를 그대로 옮길 필요는 없다. |
| 14장, 294쪽 | 2단원 뒤에 다시 읽기. 위치를 만드는 순간 어떤 사실이 확보되는가? | 원서에서 유한한 선택을 길이에 맞추는 생각을 따라간다. Lean의 Fin n은 자연수와 그 수가 n보다 작다는 증명을 한 값에 넣는다. |

## 실행 준비

체크아웃 루트에서 모든 명령을 실행한다. [elan](https://github.com/leanprover/elan) 설치 후 `lean --version`이 4.36.0인지 확인한다. elan은 루트의 lean-toolchain을 읽는다. 별도 Lean 패키지는 필요 없다. 터미널과 편집기만 열고 [첫 실험](values.md)부터 시작한다.
