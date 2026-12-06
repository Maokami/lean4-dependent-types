# 15. 세 종류의 의존을 켜기

N §6.1–2의 큐브를 따라 어떤 종류의 곱을 만들 수 있는지 판정한다. P §8.1.10은 Π의 도입·제거를 비교할 때 사용한다. [판본과 절](curriculum.md#object)

## 계산과 유도

쌍의 첫 성분은 인자 타입의 sort, 둘째는 결과 쪽 sort다. star/star는 보통 함수다. box/star는 타입을 받는 항, box/box는 타입을 받는 타입 생성자, star/box는 항을 받는 타입 가족을 허용한다. poly만 켜면 14장의 ∀에 필요한 box/star를 유도하지만 star/box 증거는 만들 수 없다.

## 독립 실습

시작 파일에서 `poly_iff` 앞까지는 제공된 정의·규칙이다. 이 머리말은 그대로 두고 아래의 미완성 증명을 작성한다.

[시작 파일](start/Cube.lean)을 TrialCube.lean으로 복사한다. 세 iff를 양방향으로 증명한다. 왼쪽에서 Forms 증거를 분해해 해당 플래그의 등식을 꺼내고, 오른쪽에서는 그 축의 생성자를 적용한다. (false,true,false) 설정에서 여섯 방향 중 어느 것이 거부를 설명하는지 적는다.

`python3 tools/grade.py Cube TrialCube.lean`으로 확인한다. 세 플래그가 모두 꺼진 설정으로 star/star를 만들 수 있는가? [단서](hints/cube.md) · [풀이](solutions/cube.md)
