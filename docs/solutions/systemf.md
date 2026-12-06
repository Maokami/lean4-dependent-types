# 14장 풀이

참 리터럴은 Poly.Tm이어서 Poly.Tm.tapp의 두 번째 인자가 요구하는 Poly.Ty 자리에 들어가지 않는다. 이 경우 Poly.Has.tapp의 전제를 검사하기 전에 Lean이 구문 생성을 거부한다. 타입 문법 안에서 표현 가능한 잘못된 인자인 Ty.var 0도 깊이 0에서 거부된다. 다음 장은 타입에 의존하는 항을 한 축으로 본다. [전체 Lean 답안](./SystemF.lean)
