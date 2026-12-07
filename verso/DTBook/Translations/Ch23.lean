-- English SHA-256: 5d0620d95b7b23a3e40e246eb71e273eef0701d205451c63917be04ce6ac136f
-- Terminology SHA-256: 061303fd80ab35df88369bc175b8fdb984e18afff74ef7a94b6836cdd69cf07f
import VersoManual
import DTBook.Lang.SimpleMeta
import DTBook.Demo.Ch23
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "함수와 치환" =>
%%%
tag := "ch23"
file := "chapter-23"
number := false
%%%

1장의 조건식이 입력선을 납땜해 둔 회로라면, 람다는 입력 단자를 비워 둔 회로다. 같은 회로에 여러 신호를 물릴 수 있다. 1장의 $`m`도 그중 하나다. 항을 함수의 입력 단자에 연결하는 일이 치환이다. 입력선이 안쪽 함수를 지날 때는 조심해야 한다. 안쪽 함수에도 자기 입력 단자가 있으므로 두 입력을 구별해야 한다. 이 장에서는 같은 호출을 두 관점에서 본다. 먼저 한 걸음씩 실행하고, 그 뒤에 타입 유도를 따로 그린다. 바인딩과 실행 순서, 단순 타입은 Benjamin C. Pierce의 _Types and Programming Languages_ [§§5.1, 5.3, 6.1–6.3, 9.1–9.3](https://www.cis.upenn.edu/~bcpierce/tapl/)을 따른다. 여기서는 동시 치환을 쓰고 항에는 매개변수의 타입을 적지 않는다. 타입 유도 트리와 한 걸음 실행을 제시하는 방식은 _The Hitchhiker's Guide to Logical Verification_ [§1.3, 6–7쪽](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=16)과 [§9.5, 137–138쪽](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=147)을 참고했다.

# 2.1 입력선에 이름 주기
%%%
tag := "ch23-s1"
number := false
%%%

1장에서 쓴 신호는 $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`이다. 이 신호는 한 걸음에 $`\mathsf{true}`로 간다. 이 신호를 조건으로 삼고 참이면 거짓, 거짓이면 참을 내는 조건식을 만들 수 있다. 지금 상태에서는 입력과 응답 방식이 모두 식에 들어 있다. 다른 입력에도 같은 응답 방식을 쓰려면 조건 자리를 비워 이름을 붙인다. 이렇게 만든 항이 *추상화*다. $`\lambda x.\,b`는 “매개변수가 $`x`이고 몸이 $`b`인 함수”로 읽는다. 점 다음부터 매개변수의 범위가 시작된다. 회로를 재사용할 수 있도록 만든 함수는 다음과 같다.

$$`\mathsf{flip}=\lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}.`

추상화도 항이다. 리터럴이나 조건식을 쓸 수 있는 자리에 추상화를 놓을 수 있고, *적용*의 왼쪽에도 놓을 수 있다. $`f\ a`는 함수 $`f`에 입력 $`a`를 주어 호출한다는 뜻이다. 적용은 왼쪽부터 묶이므로 $`f\ a\ b`는 $`(f\ a)\ b`를 뜻한다. 첫 호출의 결과가 다시 호출할 수 있는 항이어야 한다. 람다의 몸은 식의 범위가 허락하는 한 오른쪽 끝까지 이어진다. 따라서 $`\lambda x.\,f\ x`는 몸이 적용인 추상화다. $`(\lambda x.\,f\ x)\ a`에서는 괄호가 몸의 끝을 표시한다. 새로 생긴 항의 모양은 변수, 추상화, 적용 세 가지다. 트리로 그리면 변수에는 자식이 없고, 추상화에는 자식이 하나, 적용에는 둘이다.

어떤 변수의 출현을 둘러싼 바인더 중 이름이 같은 것이 있으면 그 출현은 *묶인다*. 같은 이름이 여럿이면 가장 가까운 바인더를 따른다. 지금 보는 식 안에 해당 바인더가 없으면 그 출현은 *자유롭다*. 예를 들어 $`x`는 $`\mathsf{flip}`의 몸만 떼어 보면 자유롭고, 추상화 전체에서는 묶인다. 자유로운 출현이 없는 항은 *닫힌 항*이다. $`m`과 $`\mathsf{flip}`은 둘 다 닫혀 있어서 둘을 적용하면 닫힌 식을 실행하게 된다. 치환은 열린 식에도 필요하다. 매개변수가 겹겹이 둘러싸는 함수의 몸만 떼어 내면, 그 몸은 두 매개변수를 바깥에서 받는 열린 식이다. 바깥 매개변수에 값을 넣는 치환도 이 몸 안에서 제대로 작동해야 한다.

$`z`가 바깥에서 주어지는 범위에서 $`(\lambda x.\,\lambda y.\,x)\ z`를 보자. 바깥 함수의 몸은 또 하나의 함수다. 이 함수는 자기 매개변수 $`y`를 쓰지 않는다. 나중에 호출해도 처음 $`x`에 공급한 값을 내야 하므로 결과 함수 안에는 $`z`를 가리키는 참조가 남아야 한다. 안쪽 매개변수의 이름을 바꿔도 이 요구는 같다. 구문 트리에서 두 입력을 명확히 구별하기 위해 변수에서 바인더까지의 거리를 기록한다.

# 2.2 이름 없는 변수
%%%
tag := "ch23-s2"
number := false
%%%

*de Bruijn 인덱스* $`\#i`는 “가장 안쪽에서 바깥으로 세어 $`i`번째인 바인더”로 읽는다. 번호는 0부터 센다. $`\lambda x.\,\lambda y.\,x`의 몸에서 가까운 바인더부터 적으면 $`y`, $`x` 순서다. 따라서 이 항은 $`\lambda.\,\lambda.\,\#1`다. $`\lambda.\,\lambda.\,\#0`은 안쪽 입력을 가리키는 항이다. 조건식과 적용은 새 바인더를 만들지 않는다. 가령 람다 몸 안에 조건식이 있으면 세 자식 모두 같은 자리부터 센다. 몸에 $`(\lambda.\,\#1)\ \#0`가 들어 있으면 두 변수의 번호는 다르지만, 각자 자리에서 바인더를 세었을 때 같은 바깥 입력을 가리킬 수 있다.

열린 항에도 같은 번호를 쓴다. 바깥에서 공급하는 변수의 목록에 순서를 정해 두자. 바깥 범위가 $`z`일 때 항의 뿌리에서 $`z`를 가리키는 표기는 $`\#0`이다. 중간에 람다 하나를 지나 그 몸으로 들어가면 0번은 방금 지나온 람다의 몫이다. 바깥 변수는 이제 $`\#1`이다. 일반적으로 항 내부의 바인더 $`d`개 아래에서 $`d`보다 작은 인덱스는 그 바인더 중 하나를 가리킨다. $`d+i`는 바깥 목록의 $`i`번을 가리킨다. 그 자리에 항목이 없어도 구문 트리를 만들 수는 있다. 다만 변수의 타입을 유도할 때는 그 자리를 조회할 수 없다.

이름이 붙은 식에서 인덱스를 구하려면 뿌리에서 변수 잎까지 내려간다. 바인더의 몸으로 들어갈 때마다 새 이름을 목록의 맨 앞에 놓는다. 변수 잎에서는 처음으로 이름이 일치하는 위치를 읽는다. $`\lambda x.\,\lambda x.\,x`에서는 안쪽 바인딩이 바깥 바인딩을 가리므로 0번을 택한다. 안쪽 이름과 그 이름이 묶는 출현을 모두 새 이름으로 바꿔도 같은 트리가 나온다. 이렇게 묶인 이름만 일관되게 바꾼 항을 같게 보는 관계를 *α 동치*라고 한다. 인덱스를 쓰면 그런 이름 변경에 별도의 등식 규칙이 필요 없다. 열린 트리를 해석할 때는 바깥 변수의 순서도 함께 알아야 한다. 인덱스를 두고 바깥 변수의 순서만 바꾸면 트리의 뜻이 달라질 수 있다.

이 표기로 관통 예제의 함수를 다시 적어 보자. 입력이 쓰이는 자리는 몸의 조건 자리다. 그 자리에서부터 바인더를 센다.

$$`\mathsf{flip}=\lambda.\,\mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`


# 2.3 이름 바꾸기와 치환
%%%
tag := "ch23-s3"
number := false
%%%

*이름 바꾸기* $`\rho`는 인덱스를 인덱스로 보낸다. 항 $`t`의 자유 참조를 이 대응으로 바꾼 결과를 $`\operatorname{ren}\rho\,t`로 쓴다. $`t` 안의 바인더 아래에 놓이지 않은 변수 잎에서는 $`\#i`를 $`\#(\rho(i))`로 바꾼다. 리터럴은 그대로 두고, 조건식의 세 자식과 적용의 두 자식에는 재귀적으로 같은 일을 한다. 람다에서는 바인더를 그대로 두고 올린 대응 $`\operatorname{up}(\rho)`로 몸의 이름을 바꾼다. 새로 들어온 입력은 여전히 0번이다. 바인더 밖에서 $`i`번을 $`\rho(i)`번으로 보냈다면, 몸 안에서는 $`i+1`번을 $`\rho(i)+1`번으로 보낸다.

$$`\begin{aligned}\operatorname{up}(\rho)(0)&=0,&\operatorname{up}(\rho)(i+1)&=\rho(i)+1,\\\operatorname{ren}\rho\,(\lambda.\,b)&=\lambda.\,\operatorname{ren}(\operatorname{up}(\rho))\,b.\end{aligned}`

후속자 대응 $`\mathsf{succ}(i)=i+1`는 바깥 목록 맨 앞에 자리를 하나 더 만든다는 뜻이다. 이 대응으로 $`\lambda.\,\#0`의 이름을 바꿔도 그 항은 그대로다. 트리 안쪽의 바인더가 변수를 묶기 때문이다. 반면 $`\lambda.\,\#1`에 적용하면 $`\lambda.\,\#2`이 된다. $`\operatorname{up}(\mathsf{succ})(1)=2`이기 때문이다. 따라서 트리의 인덱스를 밀어 올리려면 트리를 따라 내려가며 바인더를 확인해야 한다. 적혀 있는 수를 모두 하나씩 늘리면 트리 안에서 묶인 출현까지 옮기게 된다.

*정의 2.1 (바인더 아래 동시 치환).* 치환 $`\sigma`는 인덱스마다 항 $`\sigma(i)`를 정한다. 이때 $`i`가 그 인덱스다. $`t[\sigma]`는 $`t`에 동시 치환을 적용한 결과다. 리터럴은 그대로 두고, 조건식과 적용에서는 각 자식에 치환을 적용한다. 변수 $`\#i`는 $`\sigma(i)`로 바꾼다. 람다 아래로 들어갈 때는 다음 두 식으로 정한 올린 치환 $`\operatorname{lift}(\sigma)`를 쓴다.

$$`\begin{aligned}\operatorname{lift}(\sigma)(0)&=\#0,&\operatorname{lift}(\sigma)(i+1)&=\operatorname{ren}\mathsf{succ}\,(\sigma(i)),\\(\lambda.\,b)[\sigma]&=\lambda.\,(b[\operatorname{lift}(\sigma)]).\end{aligned}`

첫 식은 람다 자신의 변수를 지킨다. 두 번째 식의 $`i+1`번은 원래 바인더에 들어가기 전 $`i`번이었다. 먼저 원래 치환에서 그 자리에 넣을 항을 찾는다. 다음으로 그 항의 자유 참조를 밀어 올려 도착 쪽 바인더의 자리를 비운다. 밀어 올릴 대상은 찾아낸 *항의 트리*다. 조회할 번호만 올리면 치환의 다른 항목을 고를 뿐, 찾아낸 항 속의 참조가 옮겨지지 않는다. ‘동시’라는 말은 넣을 항을 한 번 고른 뒤에 그 항에 원래 치환을 또 적용하지 않는다는 뜻이다. $`\sigma(0)=\#1`이고 $`\sigma(1)=\mathsf{false}`일 때 $`\#0`에 치환하면 도착 쪽의 $`\#1`가 나온다. $`\sigma`가 출발 쪽 1번을 리터럴로 보내더라도 이 결과는 그대로다.

함수 호출에 쓰는 동시 치환을 따로 정해 두자. 몸 $`b`의 바깥 범위에는 0번 자리에 매개변수가 있다. 인자 $`a`는 호출 자리의 바깥 범위에서 해석한다. $`\operatorname{single}(a)(0)=a`와 $`\operatorname{single}(a)(i+1)=\#i`으로 정한다. 몸에 이 치환을 적용한 결과는 $`\operatorname{inst}(b,a)=b[\operatorname{single}(a)]`라고 쓴다. 이름을 쓸 때는 $`b[a/x]`다. 두 번째 식은 매개변수 자리가 사라진 것을 반영한다. 가령 $`\#1`에 어떤 인자를 넣어도 $`\#0`이 된다. 예전에는 매개변수를 지나 참조했지만, 새 범위에는 그 자리가 없다. 그 출현이 람다 하나를 더 지난 곳에 있다면, 치환을 올려 호출의 매개변수는 지우고 안쪽 람다의 매개변수는 남긴다.

$`(\lambda x.\,\lambda y.\,x)\ z`에서 치환 부분을 계산해 보자. 바깥 변수는 $`z` 하나다. 호출 자리의 인자는 $`\#0`이고, 바깥 람다의 몸은 $`\lambda.\,\#1`이다. 계산에서 이 몸의 바인더는 남는다. 인자가 그 바인더를 지나는 마지막 줄에서 인덱스가 하나 올라간다.

$$`\begin{aligned}\operatorname{inst}(\lambda.\,\#1,\#0)&=(\lambda.\,\#1)[\operatorname{single}(\#0)]\\&=\lambda.\,(\#1[\operatorname{lift}(\operatorname{single}(\#0))])\\&=\lambda.\,\operatorname{ren}\mathsf{succ}\,(\operatorname{single}(\#0)(0))\\&=\lambda.\,\operatorname{ren}\mathsf{succ}\,(\#0)\\&=\lambda.\,\#1.\end{aligned}`

식의 처음과 끝에 나오는 $`\lambda.\,\#1`는 서로 다른 범위에서 읽어야 한다. 입력으로 준 몸에서는 그 자유 참조가 매개변수 $`x`를 가리킨다. 결과에서는 같은 번호가 $`z`를 가리킨다. 이름을 적으면 결과는 $`\lambda y.\,z`다. 여기서는 치환을 계산했으므로 어떤 항이든 인자로 받을 수 있다. 변수 인자로 이루어진 적용 전체가 실제로 한 걸음 갈 수 있는지는 실행 규칙이 정한다.

# 2.4 값 호출 β
%%%
tag := "ch23-s4"
number := false
%%%

$`t\to_v u`는 “$`t`을 값 호출로 한 걸음 계산하면 $`u`가 된다”로 읽는다. 정의 1.1은 조건식 규칙 세 개를 주었고, 그 조각에서는 리터럴만 값이었다. 여기서 값은 리터럴 또는 람다다. 몸에서 할 일이 남아 있어도 람다는 값이다. 몸을 계산하기 전에 호출을 통해 입력을 공급해야 한다. 따라서 추상화가 단독으로 놓여 있을 때 실행 규칙은 그 몸으로 들어가지 않는다.

1장의 조건식 규칙 세 개를 먼저 적는다. 조건이 한 걸음 갈 수 있으면 조건 자리에서 그 걸음을 밟는다. 조건이 불 리터럴이면 그에 맞는 가지를 한 걸음에 고른다.

$$`\dfrac{c\to_v c'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v\mathsf{if}\ c'\ \mathsf{then}\ t\ \mathsf{else}\ e}\;\textsf{If-Cond}`

$$`\dfrac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v e}\;\textsf{If-False}`

적용에서는 먼저 왼쪽 자리를 본다. App-Fun의 전제는 함수 자리가 한 걸음 간다는 것이다. 적용을 그대로 두고 그 자리의 항만 새 항으로 바꾼다. App-Arg에는 전제가 둘이다. (1) 함수 자리는 값이고 (2) 인자가 한 걸음 간다. 그러면 함수는 그대로 두고 인자를 한 걸음 간 결과로 바꾼다. 왼쪽에 적용할 걸음 규칙을 찾지 못했다고 해서 오른쪽을 계산할 수 있는 것은 아니다. (1)이 요구하는 것은 *값*이다. 예컨대 변수는 걸음이 없지만 값에도 속하지 않는다. App-Arg가 확인하는 것은 함수 자리의 항이 값의 모양인지다.

$$`\dfrac{f\to_v f'}{f\ a\to_v f'\ a}\;\textsf{App-Fun}\qquad\dfrac{\operatorname{Value}(f)\qquad a\to_v a'}{f\ a\to_v f\ a'}\;\textsf{App-Arg}`

함수 호출 자체는 β 규칙으로 계산한다. 함수 자리는 추상화이고 인자는 값이어야 한다. 결과는 정의 2.1의 치환을 몸에 적용한 항이다. β가 하는 일은 치환까지다. 치환한 몸에서 조건식이 드러나면 그 조건식은 *다음* 걸음의 출발점이다.

$$`\dfrac{\operatorname{Value}(v)}{(\lambda x.\,b)\ v\to_v b[v/x]}\;\beta`

조건 자리가 람다이면 선택할 가지를 정하는 규칙이 없다. 함수 자리가 리터럴인 적용에서도 App-Arg로 인자를 계산할 수는 있다. 하지만 양쪽이 값이 된 뒤에는 β를 쓸 수 없다. 걸음 관계는 이 구별을 구문만 보고 한다. 여섯 규칙 어디에도 타입 전제는 없다. 한편 $`b[a/x]`의 계산은 $`a`가 변수일 때도 할 수 있다. 이때 β는 쓸 수 없다. 2.3절의 열린 항 계산은 두 경우를 구별해서 읽어야 한다.

이제 입력선 $`m`을 연결한다. 아래에는 화살표가 셋이다. 화살표마다 별도의 규칙 적용이 하나씩 들어 있다.

$$`\begin{aligned}\mathsf{flip}\ m&\to_v\mathsf{flip}\ \mathsf{true}\\&\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\\&\to_v\mathsf{false}.\end{aligned}`

첫 걸음에서는 함수 자리가 이미 람다다. If-False로 인자가 $`m\to_v\mathsf{true}`를 밟는다. App-Arg가 새 인자를 끼워 적용을 다시 만든다. 이제 인자가 리터럴이므로 β를 쓴다. 몸에서 $`\#0`가 나오는 한 자리를 $`\mathsf{true}`로 바꾼다. 마지막에는 If-True로 가지를 고른다. 첫 걸음 안에서 하는 조건식 계산은 1장과 같지만, 이 계산이 일어나는 곳은 적용 안쪽이다. 결정성 증명에서는 계산이 일어나는 자리와 그 자리에서 쓰는 규칙을 구별한다.

# 2.5 단순 타입 규칙
%%%
tag := "ch23-s5"
number := false
%%%

이 언어의 타입은 $`\mathsf{Bool}`과 화살표 $`A\to B`이다. 화살표는 “$`A`를 받아 $`B`를 준다”로 읽는다. 화살표 양 끝에는 타입이 오므로 함수가 다른 함수를 받거나 돌려줄 수 있다. 화살표는 오른쪽부터 묶인다. $`A\to B\to C`는 결과가 $`B\to C` 타입인 함수다. $`(A\to B)\to C`에서는 인자가 함수다. 괄호에 따라 첫 호출에 필요한 인자가 달라진다. 단순 타입 안에는 항이 없다. 호출의 인자를 바꾸면 결과 항은 달라질 수 있지만, 그 호출에 택한 화살표의 공역은 그대로다.

*정의 2.2 (단순 타입 판단).* $`\Gamma\vdash t:A`는 “문맥 $`\Gamma`의 가정 아래에서 $`t`의 타입은 $`A`다”로 읽는다. 문맥은 변수 자리마다 주어진 타입의 목록이다. $`A::\Gamma`는 $`A`를 가장 새 항목으로 맨 앞에 붙인 목록이다. 빈 문맥은 $`\varnothing`로 쓰거나 판단 기호의 왼쪽을 비워 둔다. 아래 규칙으로 만든 유도가 있을 때, 그리고 그때에만 이 판단이 성립한다. 조회 $`\operatorname{Lookup}(\Gamma,i,A)`는 목록의 $`i`번에 $`A`가 있다는 뜻이다.

$$`\dfrac{}{\operatorname{Lookup}(A::\Gamma,0,A)}\;\textsf{Here}\qquad\dfrac{\operatorname{Lookup}(\Gamma,i,A)}{\operatorname{Lookup}(B::\Gamma,i+1,A)}\;\textsf{There}`

예를 들어 가장 새 가정이 화살표 타입이고 그 다음이 불 타입이면, 불 타입을 조회할 때 There로 한 칸 물러난 뒤 Here로 멈춘다. 바깥으로 한 칸 갈 때마다 문맥에서 항목이 하나씩 줄어든다. 빈 문맥에서는 조회 유도의 마지막에 놓을 규칙이 없다. 따라서 변수 하나만으로는 빈 문맥에서 타입을 받을 수 없다. 문맥의 각 항목에는 타입만 적는다. 변수의 번호는 항목의 주소다. 어느 깊이에서 읽더라도 그곳의 타입을 그대로 쓴다.

$$`\dfrac{}{\Gamma\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{}{\Gamma\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{\operatorname{Lookup}(\Gamma,i,A)}{\Gamma\vdash\#i:A}\;\textsf{Var}`

$$`\dfrac{\Gamma\vdash c:\mathsf{Bool}\qquad\Gamma\vdash t:A\qquad\Gamma\vdash e:A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e:A}\;\textsf{If}`

If의 두 가지에는 같은 타입을 주어야 한다. 이 규칙은 조건과 별개로 양쪽 가지를 검사하며, 공통 타입으로 화살표도 허용한다. 실행에서는 조건이 리터럴이 되자마자 해당 가지를 고른다. 타입 유도에서는 어느 가지가 선택되더라도 같은 타입이 나오도록 양쪽을 확인한다. 예를 들어 조건이 참 리터럴이라 해도 한 가지에는 불을, 다른 가지에는 추상화를 놓은 조건식에 타입을 주는 규칙은 없다. 이 제약은 뒤에서 언어를 바꾸는 이유가 된다.

$$`\dfrac{A::\Gamma\vdash b:B}{\Gamma\vdash\lambda.\,b:A\to B}\;\textsf{Lam}\qquad\dfrac{\Gamma\vdash f:A\to B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\ a:B}\;\textsf{App}`

Lam은 가정 하나를 빌려 몸을 검사하고 결론에서 갚는다. (1) 정한 입력 타입을 문맥 맨 앞에 놓는다. (2) 그 문맥에서 몸의 출력 타입을 유도한다. (3) 빌린 가정을 문맥에서 거두고 그 타입을 화살표 왼쪽에 적는다. 몸 안에서 람다를 더 만나면 그 람다의 가정을 하나 더 빌렸다가 먼저 갚는다. App에서는 화살표를 반대쪽에서 사용한다. 함수 자리의 정의역과 정확히 같은 타입으로 인자를 유도하면 적용에는 공역 타입이 주어진다. 두 전제의 유도는 같은 문맥에서 시작한다. 호출을 위한 새 자리를 만들거나 인자를 값으로 만드는 일은 여기서 필요 없다.

$`\mathsf{flip}`에서는 몸의 조건 자리가 빌린 입력의 타입을 정한다. $`G=\mathsf{Bool}::\varnothing`로 놓고 몸을 $`F=\mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`로 줄여 쓴다. 트리에서 Var 바로 위에 조회 유도가 들어간다. 두 가지를 유도하는 규칙은 각각 Lit다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{\operatorname{Lookup}(G,0,\mathsf{Bool})}\;\textsf{Here}}{G\vdash\#0:\mathsf{Bool}}\;\textsf{Var}\qquad\dfrac{}{G\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{}{G\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}}{G\vdash F:\mathsf{Bool}}\;\textsf{If}}{\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}}\;\textsf{Lam}`

$`\mathsf{flip}\ m`의 타입을 유도할 때는 위 트리 전체를 App의 왼쪽 전제로 쓴다. 오른쪽은 Lit 세 개를 전제로 쓰는 If다. $`m`의 조건은 거짓이고, 첫 가지는 거짓, 두 번째 가지는 참이다.

$$`\dfrac{\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}\qquad\dfrac{\vdash\mathsf{false}:\mathsf{Bool}\quad\vdash\mathsf{false}:\mathsf{Bool}\quad\vdash\mathsf{true}:\mathsf{Bool}}{\vdash m:\mathsf{Bool}}\;\textsf{If}}{\vdash\mathsf{flip}\ m:\mathsf{Bool}}\;\textsf{App}`


# 2.6 Lean: 재귀 함수와 계산 등식
%%%
tag := "ch23-s6"
number := false
%%%

공유 모듈의 네임스페이스는 `Simple`이다. 대상 언어의 항은 `Tm` 타입의 데이터다. 변수는 `Tm.var`, 람다는 `Tm.lam`, 호출은 `Tm.app`로 만든다. Lean의 불 타입 `Bool`은 리터럴에 담을 값을 공급한다. 대상 언어의 타입 구문인 `Ty.bool`과 구별하자. `Tm.lit true`에서 리터럴에 담긴 값만 Lean의 불 값이다. `Ty.arr`는 타입 트리를 만들고, Lean의 화살표는 Lean 함수의 타입을 나타낸다. 항의 생성자는 타입 유도를 요구하지 않고 인덱스나 몸을 담는다. 그러므로 하나의 구문을 놓고 걸음을 밟는지, 타입을 유도할 수 있는지를 각각 따져 볼 수 있다.

`def`로 값이나 함수에 이름을 붙인다. *패턴 매칭*으로 함수를 정의할 때는 `=>`의 왼쪽에 생성자 패턴을 놓고, 오른쪽에 그 패턴과 맞는 입력에서 돌려줄 식을 적는다. 다음 함수는 항 안에 등장하는 람다의 수를 센다. 각 줄에서 재귀 호출에 건네는 항은 그 줄에서 맞춘 생성자의 바로 아래 자식이다.

```lean
namespace Simple
namespace FunctionsAndSubstitution

def lambdaCount : Tm → Nat
  | Tm.lit _ => 0
  | Tm.ite c t e =>
    lambdaCount c + lambdaCount t + lambdaCount e
  | Tm.var _ => 0
  | Tm.lam b => 1 + lambdaCount b
  | Tm.app f a => lambdaCount f + lambdaCount a

example : lambdaCount (Tm.app flipBit m) = 1 := by
  simp [lambdaCount, flipBit, m]
```

와일드카드 `_`는 식의 오른쪽에서 쓰지 않는 데이터를 대신한다. 람다의 패턴에서는 몸에 `b`라는 이름을 붙였으므로 `=>` 오른쪽에서 그 이름을 쓸 수 있다. 이 재귀는 트리의 *구조를 따른다*. 호출할 때마다 더 작은 트리로 내려가므로 모든 유한한 입력에서 계산할 수 있다. 항 전체나 몸을 재료로 새로 만든 항을 다시 넘기면 Lean은 이렇게 종료를 판단할 수 없다. 예에서는 `flipBit`과 `m` 뒤에 숨은 트리를 먼저 펼치고 자식의 람다 개수를 따라간다. 실행 규칙은 함수 자리를 값 하나로 보지만, 이 계산에서는 트리 안으로 들어가 람다를 센다.

이름 바꾸기 자체는 Lean 타입 `Nat → Nat`인 함수다. 이 함수도 다른 함수의 인자로 넘기거나 결과로 돌려줄 수 있다. `fun i => i + 1`는 입력에 이름을 붙이고 출력 식을 적어 함수를 만든다. `Nat.succ`도 같은 타입의 함수다. 여기서 `up`는 이름 바꾸기를 받아 새 이름 바꾸기를 반환한다. 그 결과에 0을 줄 때와 후속자를 줄 때의 계산식은 다음과 같다. 둘째 식의 `i`는 임의의 자연수다. 어떤 수인지 몰라도 후속자에 해당하는 식을 읽어 등식을 닫을 수 있다.

```lean
example (ρ : Nat → Nat) : up ρ 0 = 0 := rfl

example (ρ : Nat → Nat) (i : Nat) :
    up ρ (i + 1) = ρ i + 1 := rfl

example : (fun i : Nat => i + 1) = Nat.succ := by
  apply funext
  intro i
  rfl
```

마지막 증명에서 쓰는 `funext`는 함수 외연성의 증명이다. 두 함수가 같음을 보이려면 임의의 입력에서 두 결과가 같음을 보이면 된다. 함수가 입력에 패턴 매칭을 한다면 여기서 같은 경우들로 나눈다. 0번의 결과만 같다고 해서 다른 자리의 결과까지 같은 것은 아니다. `Tm.lam`으로 만든 트리는 데이터다. `fun`으로 만든 함수는 Lean에서 바로 적용하지만 `Tm`의 생성자로 만든 항은 앞 절의 실행 규칙으로 다룬다.

공유 정의에서 `up`과 `lift`는 인덱스가 0인지 후속자인지 나누어 계산하는 보조 함수다. 이 인덱스에 다시 재귀 호출을 하지는 않는다. 트리 전체를 도는 `ren`과 `sub`가 구조적 재귀 함수다. 두 함수의 경우는 `lambdaCount`와 마찬가지로 항의 생성자 다섯 개에 대응한다. 람다의 몸으로 들어갈 때 이름 바꾸기나 치환은 달라지지만, 재귀 호출이 건네받는 항은 여전히 바로 아래의 몸이다. 변수를 만났을 때 `ren`은 새 번호로 변수를 만들고, `sub`는 그 번호의 자리에 채울 항 자체를 돌려준다. 특히 `sub`는 방금 찾아낸 항 안으로 들어가 다시 치환하지 않는다. 아래 등식은 이 정의에서 바인더를 지나는 부분을 보여 준다.

```lean
example (ρ : Nat → Nat) (b : Tm) :
    ren ρ (Tm.lam b) = Tm.lam (ren (up ρ) b) := rfl

example (σ : Nat → Tm) : lift σ 0 = Tm.var 0 := rfl

example (σ : Nat → Tm) (i : Nat) :
    lift σ (i + 1) = ren Nat.succ (σ i) := rfl

example (σ : Nat → Tm) (b : Tm) :
    sub σ (Tm.lam b) = Tm.lam (sub (lift σ) b) := rfl
```

모든 자리에서 원래 변수를 그대로 주는 치환은 `Tm.var`이다. 이 치환을 올려도 각 자리에서 같은 변수가 나온다. 두 치환 함수가 같음을 보일 때는 `funext`를 쓴 뒤 입력을 0과 후속자로 나눈다.

```lean
example : lift Tm.var = Tm.var := by
  apply funext
  intro i
  cases i with
  | zero => rfl
  | succ i => rfl
```

0번에서는 양쪽 모두 0번 변수를 반환한다. 후속자 자리에서는 바로 앞 번호의 변수를 찾아 하나 밀어 올린다.

`simp`에 대괄호를 붙여 `simp [sub]`처럼 쓰면 이번 단순화에 `sub`의 계산 등식을 더한다. 그러면 람다에 적용한 `sub`는 몸 안의 더 작은 치환으로 풀린다. 변수 자리에서는 Lean 함수가 그 인덱스에 무슨 항을 돌려줄지 계산한다. 이때 `lift`이나 `single` 같은 다른 정의의 등식도 필요할 수 있다. 아래 예에서는 정의를 펼치면 생성자가 드러나므로 필요한 계산을 끝까지 할 수 있다. 반면 아직 어떤 항인지 모르는 몸이 오면 그 부분을 더 펼칠 등식이 없을 수 있다.

```lean
example :
    inst (Tm.lam (Tm.var 1)) (Tm.var 0) =
      Tm.lam (Tm.var 1) := by
  simp [inst, sub, lift, single, ren]
```

목표에서 한 등식만 쓰고 싶을 때는 `rw [h]`를 쓴다. `h`의 왼쪽을 오른쪽으로 다시 쓴다. 반대 방향으로 가려면 `rw [← h]`다. 아래에서는 인자에 다른 이름을 붙인 호출을 검사한다. `h`가 그 인자가 `m`과 같다는 증거라면, `h`로 목표를 다시 써서 `m`의 걸음을 그대로 이용할 수 있다. 치환 등식으로 다시 쓰는 일은 Lean 명제에 나타난 인자나 도착 항을 바꾼다. 이 조작으로 대상 언어의 걸음이 하나 생기지는 않는다. 목표에 필요한 전제를 드러내는 방향을 골라야 한다. 다른 방향으로 쓰면 항만 커질 수 있다.

자주 쓰는 계산 등식의 정리에 `@[simp]`를 붙이면 그 정리가 범위에 있는 곳에서 단순화기가 기본으로 사용한다. 아래 보조정리의 왼쪽은 적용 전체에 작용하고, 오른쪽은 각각의 자식에 작용한다. 두 자식이 `Tm` 타입인 변수여도 이 등식을 쓸 수 있다. 공유 정의 자체도 펼쳐서 계산할 수 있으므로, 정의의 모든 등식이 필요한 증명에서는 그 정의를 대괄호에 직접 넣으면 된다.

```lean
@[simp] theorem subApp (σ : Nat → Tm) (f a : Tm) :
    sub σ (Tm.app f a) = Tm.app (sub σ f) (sub σ a) := rfl
```

기본 단순화 규칙으로는 생성자 바깥에 놓인 연산을 자식 쪽으로 보내거나, 리터럴에 대한 치환처럼 연산을 없애는 등식이 알맞다. 합성 등식에는 주의가 필요하다. 겹친 치환을 합치는 방향을 등록한 뒤, 합친 치환을 다시 펼치는 반대 방향까지 허용하면 같은 식으로 돌아올 수 있다. 한 방향만으로도 짧은 합성 표현을 큰 중간 항으로 펼칠 수 있다. 이런 등식은 필요한 자리에서 `rw`로 방향을 지정해 쓴다. 날마다 쓰는 단순화가 어느 모양에서 끝날지 예측하기 쉬워진다.

타입 판단의 문맥은 `List Ty`로 나타낸다. 빈 리스트는 `[]`이다. `A :: Γ`는 목록의 첫 항목을 `A`로, 나머지를 `Γ`로 둔다. 목록 `[Ty.bool, Ty.arr Ty.bool Ty.bool]`는 0번에 불 타입을, 1번에 화살표 타입을 준다. 타입 판단에 바로 넣을 수 있다. `(e : T)`는 Lean에 `e`를 타입 `T`로 검사하라고 알려 주는 표기다.

```lean
example :
    HasType [Ty.bool, Ty.arr Ty.bool Ty.bool]
      (Tm.var 1) (Ty.arr Ty.bool Ty.bool) :=
  HasType.var (Lookup.there Lookup.here)
```

`Lookup.there`는 기존 조회 앞에 가정 하나를 덧붙인다. 그 결과 조회할 인덱스는 하나 커진다. `HasType.var`는 그렇게 만든 조회 증거를 받아 변수의 타입 유도를 만든다. `HasType`의 생성자 다섯 개는 종이 위 규칙과 하나씩 짝을 이룬다. `lit`에는 전제 증명이 없고, `ite`에는 셋이 필요하다. `var`는 조회를, `lam`은 늘어난 문맥에서 몸의 유도를, `app`는 두 자식의 유도를 받는다. `HasType`을 귀납 술어로 두면 유도는 반드시 이 규칙 중 하나로 끝난다. 마지막 생성자에서 거꾸로 읽거나 유도에 대해 귀납할 수 있다. 치환은 입력이 정해지면 범위를 벗어난 구문에서도 결과 트리를 내므로 함수로 쓴다. 타입 판단은 유도가 없을 수 있고, 주석 없는 같은 구문에서도 입력 타입의 선택에 따라 유도가 달라질 수 있어서 관계로 쓴다.

2.5절의 타입 트리를 생성자 이름으로 적어 보자. `show P` 전술은 두 명제가 Lean의 계산으로 일치할 때 목표를 `P`로 써 준다. 아래 증명에서는 `flipBit`의 몸이 목표에 직접 드러나게 한다. 대상 언어에서 계산된다는 이유로 타입이 다른 판단으로 목표를 바꿀 수는 없다. `show` 다음에 나오는 `HasType.ite`의 세 인자는 위 트리의 세 갈래 그대로다. 공유 정리 `flipBit_typed`는 어느 문맥에서든 같은 모양의 증명을 준다.

```lean
example : HasType [] flipBit (Ty.arr Ty.bool Ty.bool) := by
  show HasType []
    (Tm.lam (Tm.ite (Tm.var 0)
      (Tm.lit false) (Tm.lit true)))
    (Ty.arr Ty.bool Ty.bool)
  exact HasType.lam
    (HasType.ite (HasType.var Lookup.here)
      HasType.lit HasType.lit)

example : HasType [] (Tm.app flipBit m) Ty.bool :=
  HasType.app flipBit_typed m_typed
```

실행도 같은 방식으로 쓴다. `Step`의 생성자는 차례로 If-Cond, If-True, If-False, App-Fun, App-Arg, β에 대응한다. 값 전제에는 `Value.lit` 또는 `Value.lam`를 쓴다. 첫 화살표에서는 입력 신호를 펼치면 `Step.iteFalse`가 요구하는 출발 항이 나온다. 두 번째 화살표에서는 `Step.beta`의 도착 항을 계산하면 코드에 적힌 조건식이 나온다. 이 두 번째 증명에서는 조건식이 드러나는 데까지만 계산한다.

```lean
theorem flipInputFirst :
    Step (Tm.app flipBit m)
      (Tm.app flipBit (Tm.lit true)) :=
  Step.appArg Value.lam Step.iteFalse

example (a : Tm) (h : a = m) :
    Step (Tm.app flipBit a)
      (Tm.app flipBit (Tm.lit true)) := by
  rw [h]
  exact flipInputFirst

theorem flipInputBeta :
    Step (Tm.app flipBit (Tm.lit true))
      (Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true)) :=
  Step.beta Value.lit

theorem flipInputSelect :
    Step (Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true))
      (Tm.lit false) :=
  Step.iteTrue
```

이어진 두 걸음을 한 명제로 묶으려면 중간 항과 두 화살표의 증거를 주면 된다. `∃ u, P u`에는 증인 `u`과 `P u`의 증명이 필요하다. `P ∧ Q`에는 두 명제의 증명이 모두 필요하다. 두 경우 모두 `⟨_, _⟩`로 필요한 두 항목을 그 순서대로 채울 수 있다. 아래에서는 바깥 괄호가 중간 항을 고르고 안쪽 괄호가 그 항에 들어가는 걸음과 나오는 걸음의 증거를 준다. 증인은 첫 걸음의 도착 항이면서 둘째 걸음의 출발 항이어야 한다. 마지막 리터럴을 증인으로 고르면 첫 걸음부터 그림과 다른 유도를 요구하게 된다.

```lean
example :
    ∃ u, Step (Tm.app flipBit m) u ∧
      Step u
        (Tm.ite (Tm.lit true)
          (Tm.lit false) (Tm.lit true)) :=
  ⟨Tm.app flipBit (Tm.lit true),
    ⟨flipInputFirst, flipInputBeta⟩⟩
```

# 2.7 약화와 치환 보존
%%%
tag := "ch23-s7"
number := false
%%%

정의 2.1에서 후속자로 이름 바꾸는 부분을 빼 보자. 0번은 그대로 두되 $`i+1`번에는 치환에서 찾아낸 항을 올리지 않고 그대로 넣는다. 이렇게 잘못 올린 치환을 $`L`이라고 하자. 2.3절의 열린 호출에서는 $`\sigma=\operatorname{single}(\#0)`로 놓는다. 몸 안의 1번 변수는 $`L(\sigma)(1)=\sigma(0)=\#0`로 바뀐다. 결과는 $`\lambda.\,\#0`이고, 이름을 붙이면 $`\lambda y.\,y`다. 바깥 입력을 놓쳐 상수 함수가 항등 함수가 됐다. 이처럼 밖에서 가져온 출현이 식 안쪽의 바인더를 가리키게 되는 일을 *포획*이라고 한다.

```lean
def unshiftedLift (σ : Nat → Tm) : Nat → Tm
  | 0 => Tm.var 0
  | i+1 => σ i

example :
    Tm.lam
      (sub (unshiftedLift (single (Tm.var 0))) (Tm.var 1)) =
      Tm.lam (Tm.var 0) := rfl
```

두 입력이 모두 불이면 이 함수들은 타입이 같아도 다르게 동작한다. 바깥 입력을 참으로, 안쪽 입력을 거짓으로 정해 보자. 올바르게 치환한 몸에서는 참을 얻고, 포획이 일어난 몸에서는 거짓을 얻는다. 포획 때문에 타입 유도가 깨지는 경우도 있다. 바깥 입력에 $`S=\mathsf{Bool}\to\mathsf{Bool}`를 주고 안쪽 매개변수는 $`\mathsf{Bool}`로 둔다. 안쪽 문맥의 1번은 There와 Here로 $`S`를 받는다. 0번에는 Here로 $`\mathsf{Bool}`만 줄 수 있다. 따라서 $`\lambda.\,\#1`에는 $`\mathsf{Bool}\to S`를 줄 수 있지만, 포획된 트리에는 그 타입을 줄 수 없다. 아래 증명에서 지켜야 할 것이 바로 이 조회다. 관계없는 타입을 하나 새로 끌어들이는 바인더 아래에서도 바깥 입력을 제대로 조회할 수 있어야 한다.

이름 바꾸기부터 보자. 출발 문맥에서 조회가 성공할 때마다 도착 문맥의 새 자리에서도 같은 타입을 얻는다면, 그 이름 바꾸기가 두 문맥을 존중한다고 말한다. 구체적으로 타입 $`S`을 $`i`번에서 조회했다면, 출발 문맥은 $`\Gamma`이고 같은 $`S`를 도착 자리 $`\rho(i)`에서 조회할 수 있어야 한다. 도착 문맥은 $`\Delta`다. $`\Gamma\vdash t:A`이고 이름 바꾸기가 두 문맥을 존중하면 $`\Delta\vdash\operatorname{ren}\rho\,t:A`다. 증명은 타입 유도에 대해 귀납한다. 도착 문맥과 이름 바꾸기 대응은 일반화한다. 변수의 경우 전제에서 새 조회를 얻는다. 리터럴은 그대로다. If와 App에서는 모든 전제에 같은 도착 문맥으로 귀납가정을 적용하고 다시 마지막 규칙을 쓴다. Lam에서는 입력 타입으로 두 문맥을 모두 늘린다. 늘어난 출발 문맥의 0번으로 성공한 조회는 도착 문맥에서도 Here로 성공한다. 예전 자리의 조회는 예전 도착 자리를 찾은 다음 There로 옮긴다. 이 두 경우가 바로 $`\operatorname{up}`의 두 식이다. 올린 대응으로 몸의 귀납가정을 쓰고 Lam으로 마무리한다.

특히 $`\mathsf{succ}`는 $`\Gamma`과 $`B::\Gamma`를 존중한다. 기존 조회에 There를 붙이면 한 칸 뒤에서 같은 타입을 찾기 때문이다. 그래서 $`\Gamma\vdash t:A`에서 $`B::\Gamma\vdash\operatorname{ren}\mathsf{succ}\,t:A`를 얻는다. 이 결과가 *약화*다. 프로그램에 새 가정을 쓸 의무를 지우지 않고 문맥을 늘릴 수 있다. 인덱스로 적은 항은 따라 바뀐다. 새 자리가 가장 가까워졌기 때문이다. 아래 예에서는 불 타입 하나만 들어 있던 문맥의 조회를 재사용한다. 늘어난 문맥에서는 가장 가까운 가정이 화살표지만 조회 결과는 여전히 불 타입이다.

```lean
example :
    HasType [Ty.arr Ty.bool Ty.bool, Ty.bool]
      (ren Nat.succ (Tm.var 0)) Ty.bool :=
  HasType.weaken
    (HasType.var (Lookup.here : Lookup [Ty.bool] 0 Ty.bool))
```

*정리 2.3 (타입을 보존하는 동시 치환).* $`\Gamma\vdash t:A`이고 문맥의 각 가정 $`x:S`에 대해 도착 쪽에서도 필요한 타입을 줄 수 있다고 하자. 즉 출발 문맥 $`\Gamma`의 각 가정에서 $`\Delta\vdash\sigma(x):S`가 성립한다고 하자. 그러면 $`\Delta\vdash t[\sigma]:A`다. 출발 문맥에서 $`x`가 있는 자리에 따라 $`\sigma`의 어느 항목을 꺼낼지 정한다. Lean에서 이 항목별 전제는 `SubOK Δ σ Γ`다. 출발 문맥에서 조회가 하나 성공할 때마다 그 자리에 넣을 항의 타입 유도를 요구한다. 따라서 필요한 타입을 양쪽 모두에 줄 수 있으면 두 자리를 같은 항으로 보내도 된다. 출발 변수 하나를 복잡한 적용으로 보내는 것도 가능하다. 치환이 일대일일 필요는 없고 항의 크기를 유지할 필요도 없다.

*Var의 경우.* 원래 유도의 마지막 규칙은 변수의 타입을 조회한 증거를 받았다. 변수에 치환하면 목표 전체가 대신 넣은 항의 타입 판단이 된다. 조회 증거를 치환의 항목별 전제에 넣으면 그 판단을 얻는다. 넣을 항의 모양은 무엇이든 될 수 있으므로 새 유도의 마지막 규칙도 여러 가지다. 도착 쪽에서 Var를 그대로 다시 쓸 수 있는 경우는 대체 항이 변수일 때뿐이다.

*Lit의 경우.* 리터럴은 치환해도 그대로다. 도착 문맥에서 Lit로 불 타입을 준다. *If의 경우.* 조건과 두 가지의 귀납가정을 같은 치환과 도착 문맥에 적용한다. 새 조건은 여전히 불 타입이다. 치환된 두 가지는 원래 유도에서 얻은 공통 타입을 지킨다. 따라서 새 항들에 If를 다시 적용할 수 있다. 치환을 마친 조건이 실제로 어느 가지를 고를지는 이 유도에서 검사하지 않는다.

*Lam의 경우.* 입력 타입을 $`B`, 몸의 타입을 $`C`라 하자. 몸을 유도한 문맥은 $`B::\Gamma`다. 새 몸은 도착 문맥 $`B::\Delta`에서 치환 $`\operatorname{lift}(\sigma)`를 적용해 얻는다. 0번을 조회했다면 $`B` 타입인 항을 $`B::\Delta`에서 줘야 한다. 이때 $`\#0`와 Here를 쓰면 된다. 예전 자리를 조회했다면 $`\Delta`에서 치환의 항목별 전제를 쓴 다음, 그 결과를 약화로 $`B::\Delta`까지 옮긴다. 예전 자리에 넣을 항에 후속자로 이름을 바꾸는 이유가 여기에 있다. 이 단계에서 대체 항의 자유 참조는 새 자리를 지나 원래 참조를 이어 간다. 이제 몸의 귀납가정으로 늘어난 도착 문맥에서 $`C`를 얻는다. Lam으로 새 가정을 거두고 $`B\to C`를 얻는다.

귀납가정은 도착 문맥과 치환을 임의로 바꿔 쓸 수 있어야 한다. 처음의 $`\Delta`와 $`\sigma`로 고정했다면, 늘어난 출발 문맥의 치환으로 $`B::\Delta`에서 성립하는 판단을 얻지 못한다. 공유 Lean 증명에서는 머리 다음에 `induction h generalizing Δ σ with`를 쓴다. 람다의 경우에 필요한 새 전제는 `SubOK.lift hσ`다. 이 전제의 증명은 방금 살핀 Here와 There의 두 경우로 이루어진다. 항목별 전제를 올리는 단계와 Lam으로 조립하는 단계를 따로 쓰면 다음과 같다.

```lean
example (hσ : SubOK Δ σ Γ) :
    SubOK (B :: Δ) (lift σ) (B :: Γ) :=
  SubOK.lift hσ

example (ih : SubOK (B :: Δ) (lift σ) (B :: Γ) →
    HasType (B :: Δ) (sub (lift σ) b) C)
    (hσ : SubOK Δ σ Γ) :
    HasType Δ (sub σ (Tm.lam b)) (Ty.arr B C) :=
  HasType.lam (ih (SubOK.lift hσ))
```

*App의 경우.* 원래 전제는 함수에 화살표 타입을, 인자에 그 정의역을 주었다. 귀납가정을 두 전제에 쓰면 새 문맥에서도 두 타입이 보존된다. App으로 새 항들을 적용해 원래 공역을 얻는다. 여기서 정의역을 맞출 때는 타입에 치환을 한 뒤의 등식을 구할 필요가 없다. 단순 언어에서는 타입 구문에 치환할 변수가 없으므로 화살표를 그대로 쓴다.

β에 적용하려면 $`\Gamma\vdash a:B`와 $`B::\Gamma\vdash b:C`를 가정한다. $`\operatorname{single}(a)`로 늘어난 문맥에서 원래 문맥 $`\Gamma`로 돌아간다. 0번에 넣는 항의 타입은 주어진 인자 유도에서 얻는다. 오래된 자리는 $`\Gamma`의 원래 변수로 돌아가므로 원래 조회로 타입을 준다. 정리를 적용하면 $`\Gamma\vdash\operatorname{inst}(b,a):C`다. 이 치환 정리에서 인자의 타입을 줄 때에는 인자가 값일 필요가 없다. 실제 걸음을 논할 때 β 규칙에서 값 전제를 따로 받는다. 공유 메타이론에서 이 특수화의 Lean 이름은 `HasType.inst`이다.

*정리 2.4 (결정성).* 공유 걸음 관계 `Simple.Step`는 결정적이다. $`t\to_v u`이고 $`t\to_v w`이면 $`u=w`다. 정리 1.3과 같이 첫 걸음 유도에 대해 귀납한다. 두 번째 유도의 도착 항은 일반화한다. 두 유도의 출발 항이 같으므로 두 번째 유도에 쓸 수 있는 마지막 규칙도 제한된다. 보조정리 1.2에서 리터럴에는 걸음이 없음을 보았다. 이제 결론이 여섯인 규칙을 모두 보아도 람다에서 시작하는 경우가 없다. 따라서 값에는 걸음이 없다. 조건식 세 경우는 1.6절의 논증과 같다. If-Cond가 둘이면 조건에 대한 귀납가정으로 도착 조건이 같다. 선택 규칙과 If-Cond가 겹치려면 리터럴이 걸음을 밟아야 한다. 두 선택 규칙은 서로 다른 조건 리터럴을 요구하며 같은 선택 규칙끼리는 같은 가지로 간다.

*App-Fun의 경우.* 두 번째 유도도 App-Fun이면 함수 자리의 두 걸음에 귀납가정을 쓴다. 같아진 함수 자리에 원래 인자를 놓으면 적용 전체도 같다. 두 번째 유도가 App-Arg이면 첫 유도에서 걸음을 밟은 함수가 값이어야 한다. β라면 함수가 람다이므로 역시 값이어야 한다. 둘 다 값에는 걸음이 없다는 사실에 어긋난다.

*App-Arg의 경우.* 상대도 App-Arg이면 두 인자 걸음에 귀납가정을 쓴다. 두 유도 모두 같은 함수 자리를 남긴다. 상대가 App-Fun이면 함수 자리가 값인 동시에 걸음을 밟아야 하고, β이면 인자가 값인 동시에 걸음을 밟아야 한다. β가 인자를 값으로 요구하는 것은 실행 순서를 정하는 조건이면서 두 규칙을 분리하는 조건이다.

*β의 경우.* 두 번째 규칙도 β이면 몸과 인자가 서로 같다. 양쪽 도착 항은 같은 치환 함수에 같은 입력을 준 결과다. App-Fun을 쓰려면 람다가 걸음을 밟아야 하고, App-Arg를 쓰려면 건네는 값이 걸음을 밟아야 한다. 둘 다 해당하는 걸음은 없다. 이로써 도착 항은 많아야 하나임을 보였다. 도착 항의 존재를 요구하는 정리는 아니다. 경우를 대조하는 Lean 증명은 이 장의 동반 모듈에 있다. 위 진술을 Lean으로 적으면 다음과 같다.

```lean
example (h : Step t u) (k : Step t w) : u = w :=
  step_deterministic h k
```


# 2.8 포획과 경계
%%%
tag := "ch23-s8"
number := false
%%%

가장 간단한 열린 예에서도 범위가 바뀌는 순간을 볼 수 있다. 끼워 넣기 전 호출 자리에서 $`z`는 $`\#0`이다. $`y` 아래로 들어간 뒤에는 $`\#1`가 된다. $`y`는 그와 별개로 $`\#0`를 쓴다. 두 참조가 정말 구별되는지 닫힌 계산으로 확인해 보자. 안쪽 매개변수에는 거짓을, 바깥 입력에는 참을 준다. 두 치환을 몸에 직접 적용할 수 있다. 먼저 안쪽 매개변수를 없애면 바깥 범위에 놓이는 항이 남는다.

```lean
example : inst (Tm.var 1) (Tm.lit false) = Tm.var 0 := rfl

example :
    inst (inst (Tm.var 1) (Tm.lit false)) (Tm.lit true) =
      Tm.lit true := rfl

example :
    inst (inst (Tm.var 0) (Tm.lit false)) (Tm.lit true) =
      Tm.lit false := rfl
```

위 계산은 안쪽 자리를 지운 뒤 남은 범위를 닫는다. 올바른 경우, 첫 치환은 바깥 변수를 1번에서 0번으로 옮기고 둘째 치환은 그 자리에 참을 넣는다. 포획된 경우에는 첫 치환에서 이미 거짓이 들어간다. 둘째 치환이 바꿀 변수는 없다. 같은 두 입력을 몸에 이 순서로 넣으면 어느 입력을 지키는지 확인할 수 있다.

항등 함수의 타입을 고를 때도 경계를 볼 수 있다. $`\lambda x.\,x`의 몸을 검사할 때 불 타입을 빌려 0번에서 조회하자. Lam으로 $`\mathsf{Bool}\to\mathsf{Bool}`를 얻는다. 이번에는 화살표 타입을 빌려 조회하면 Lam으로 $`(\mathsf{Bool}\to\mathsf{Bool})\to(\mathsf{Bool}\to\mathsf{Bool})`를 얻는다. 바깥 문맥은 두 번 다 비어 있고 구문도 같은데 유도는 둘이다. Pierce가 §9.3에서 다룬 주석 있는 단순 람다 계산에서는 추상화의 정의역을 구문에 고정하므로 타입이 유일하다. 여기서는 주석이 없어 두 유도가 모두 가능하다. 8장에서는 주석을 타입 검사기의 입력으로 사용한다.

```lean
example :
    HasType [] (Tm.lam (Tm.var 0))
      (Ty.arr Ty.bool Ty.bool) :=
  HasType.lam (HasType.var Lookup.here)

example : HasType [] (Tm.lam (Tm.var 0))
    (Ty.arr (Ty.arr Ty.bool Ty.bool)
      (Ty.arr Ty.bool Ty.bool)) :=
  HasType.lam (HasType.var Lookup.here)
```

타입 유도가 없는 예는 $`\mathsf{true}\ \mathsf{false}`이다. 유도가 있다고 가정하고 마지막 규칙부터 거꾸로 읽어 보자. 마지막에는 App만 쓸 수 있으므로 첫 전제에서 $`\mathsf{true}`에 화살표 타입을 주어야 한다. 하지만 리터럴 유도의 마지막에는 Lit만 올 수 있고, 그 결론의 타입은 $`\mathsf{Bool}`다. 두 타입의 생성자는 서로 다르다. Lean에서도 이 전제의 증거가 어떤 생성자로 만들어졌는지 살피면 가능한 경우가 하나도 없다.

```lean
example
    (h : HasType Γ
      (Tm.app (Tm.lit true) (Tm.lit false)) A) :
    False := by
  cases h with
  | app hf _ => cases hf

end FunctionsAndSubstitution
end Simple
```

이 적용에는 실행 걸음도 없다. 함수와 인자가 모두 걸음을 밟지 않는 리터럴이고, 함수 자리는 람다가 아니다. 타입을 줄 수 없다는 논증은 가능한 마지막 *타입 규칙*을 살핀다. 실행할 수 없다는 논증은 가능한 *걸음 규칙*을 살핀다. 두 판단은 일반적으로 어떻게 이어질까? 여기까지 β의 치환이 타입을 지킬 수 있고, 다음 걸음의 도착 항이 많아야 하나임을 보였다. 타입이 있는 항에서 한 걸음 가면 언제나 타입이 유지되는지, 닫힌 항에 타입이 있고 값이 아니면 언제나 한 걸음 갈 수 있는지는 아직 남아 있다. 3장은 이 두 질문을 다룬다.

치환을 합치는 법칙도 더 있다. 각 대체 항에 치환을 적용해 두 대응을 합성하면 그 합성이 결합 법칙을 만족한다. 전체 법칙을 증명하려면 각 바인더에서 합성과 올리기의 관계를 따져야 하므로 이 장의 범위를 넘는다. 밀어 올리기와 치환을 더 계산해 보려면 Pierce의 §6.2를 읽어 보자. 자유 변수에는 이름을 남기고 묶인 변수에만 인덱스를 쓰는 표현은 Arthur Charguéraud의 [“The Locally Nameless Representation” §§2–3](https://www.chargueraud.org/research/2009/ln/main.pdf)에서 다룬다. 표현마다 범위를 기록하는 방법은 다르지만, 어느 쪽이든 항이 바인더를 지나 갈 때 원래 가리키던 변수를 어떻게 지킬지 정해야 한다.

# 2.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch23-s9"
number := false
%%%

뒤 장에서는 다음 구성 요소를 별도의 설명 없이 사용한다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `def f : T → U | pat => …`
  * 생성자 패턴마다 계산식을 써 함수를 정의한다. 구조적 재귀에서는 생성자의 더 작은 자식에 재귀 호출을 한다.
  * 2.6
*
  * `fun x => e`
  * 인자 `x`과 결과 식 `e`로 Lean 함수를 만든다.
  * 2.6
*
  * `simp [f]`
  * 기본 규칙에 `f`의 등식을 더해 단순화한다.
  * 2.6
*
  * `rw [h]`, `rw [← h]`
  * 등식을 적힌 방향 또는 그 반대 방향으로 써서 목표를 다시 쓴다.
  * 2.6
*
  * `funext`
  * 모든 입력에서 결과가 같음을 보여 함수의 등식을 증명한다.
  * 2.6
*
  * `show P`
  * 계산으로 같은 명제를 목표로 제시한다.
  * 2.6
*
  * `(e : T)`
  * Lean에서 식을 적힌 타입으로 검사한다.
  * 2.6
*
  * `∃ u, P u`의 도입 `⟨u, h⟩`
  * 증인과 그 증거를 준다.
  * 2.6
*
  * `P ∧ Q`의 도입 `⟨hp, hq⟩`
  * 두 명제의 증거를 각각 준다.
  * 2.6
*
  * `List`, `[]`, `A :: Γ`
  * 가장 새 가정이 첫 항목인 리스트로 문맥을 나타낸다.
  * 2.6
:::

이 장의 연습 시트, 과제 시트, 해답은 별도의 Lean 파일이다. 장 아래 패널에서 내려받을 수 있다.
