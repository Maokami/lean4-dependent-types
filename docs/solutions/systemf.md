# 14장 풀이

참 리터럴은 Poly.Tm이어서 Poly.Tm.tapp의 두 번째 인자가 요구하는 Poly.Ty 자리에 들어가지 않는다. 이 경우 Poly.Has.tapp의 전제를 검사하기 전에 Lean이 구문 생성을 거부한다. 타입 문법 안에서 표현 가능한 잘못된 인자인 Ty.var 0도 깊이 0에서 거부된다. 다음 장은 타입에 의존하는 항을 한 축으로 본다. [전체 Lean 답안](./SystemF.lean)

## 확인 문제 복기

bit 대신 bit → bit를 대입하면 결과 함수의 정의역과 공역은 무엇인가?

전칭 본문의 두 변수 자리에 같은 화살표 타입이 들어간다. 타입 인자의 양쪽 bit는 빈 타입 문맥에서도 범위 안에 있다.

```lean
theorem arrowSpecialization : Has 0 [] (.tapp polyId (.arr .bit .bit)) (.arr (.arr .bit .bit) (.arr .bit .bit)) :=
  Has.tapp universal ⟨trivial, trivial⟩
```
