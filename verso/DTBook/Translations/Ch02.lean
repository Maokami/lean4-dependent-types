-- English SHA-256: c74790408e6120aea43f2c3f79415c56e17d9eb4cd809eac3ed794a4ede3542c
-- Terminology SHA-256: 843b01b689abda721d89266f6a1a3f6f5b62c208cefa3e5e8ab57bbd55a85361
import VersoManual
import DTBook.Disclosure
import DTBook.Translations.Ch01
import DTBook.Lang.SimpleMeta
import DTBook.Demo.Ch02
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "함수와 치환" =>
%%%
tag := "ch02"
file := "chapter-02"
number := false
%%%

:::chapterGuide
*이 장에서.* 회로에 함수, de Bruijn 인덱스, 동시 치환, 값 호출 β, 단순 타입 규칙을 더하고 약화·치환 보존성·결정성을 증명한다.

*선수 지식.* 1장(귀납 걸음 규칙, 역전, 결정성).

*이어지는 내용.* 3장에서는 정준형, 진행, 보존, 타입 안전성을 증명한다.
:::

*Lean 4* · [DTBook.Lang.SimpleMeta](lean/SimpleMeta.html) (이름 바꾸기·약화·치환) · [DTBook.Demo.Ch02](lean/Ch02.html) (결정성) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [de Bruijn 인덱스](glossary/index.html#term-de-bruijn-index)
  * $`\#i`
  * 변수 출현에서 바깥쪽으로 0부터 세는 바인더 거리
  * [§2.2](chapter-02/index.html#ch02-v2-s2)
*
  * [동시 치환](glossary/index.html#term-simultaneous-substitution)
  * $`t[\sigma]`
  * 바인더 아래서 $`\operatorname{lift}(\sigma)`로 밀어 올리는 단일 패스 대입
  * [§2.3](chapter-02/index.html#ch02-v2-s3)
*
  * [값 호출](glossary/index.html#term-call-by-value)
  * $`t \to_v u`
  * $`\beta` 단계 전에 함수와 인자를 모두 값으로 계산하는 평가 순서
  * [§2.4](chapter-02/index.html#ch02-v2-s4)
*
  * [구조적 재귀](glossary/index.html#term-structural-recursion)
  * `def sub`
  * 생성자별 경우 나누기와 직접적인 자식 호출로 함수를 정의함
  * [§2.6](chapter-02/index.html#ch02-v2-s6)
*
  * [약화](glossary/index.html#term-weakening)
  * `HasType.weaken`
  * 문맥 맨 앞에 쓰이지 않는 가정을 끼워 넣어도 타이핑을 보존함
  * [§2.7](chapter-02/index.html#ch02-v2-s7)
:::

어떤 신호를 넣어도 같은 프로그램으로 반전하려면 어떻게 해야 할까? 함수는 조건 자리에 매개변수를 두므로 호출할 때에야 신호가 정해진다. 치환으로 호출을 계산하고, 인덱스가 변수 포획을 피하는 방식을 살펴본 뒤 단순 타입을 유도한다.

# 2.1 입력선에 이름 주기
%%%
tag := "ch02-v2-s1"
number := false
%%%

1장에서 쓴 신호는 $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`이다. 이 신호는 한 걸음에 $`\mathsf{true}`로 간다. 이 신호를 조건으로 삼고 참이면 거짓, 거짓이면 참을 내는 조건식을 만들 수 있다. 지금 상태에서는 입력과 응답 방식이 모두 식에 들어 있다. 다른 입력에도 같은 응답 방식을 쓰려면 조건 자리를 비워 이름을 붙인다. 이렇게 만든 항이 *추상화*다. $`\lambda x.\,b`는 “매개변수는 $`x`, 몸은 $`b`인 함수”로 읽는다. 점 다음부터 매개변수의 범위가 시작된다. 회로를 재사용할 수 있도록 만든 함수는 다음과 같다.

$$`\mathsf{flip}=\lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}.`

추상화도 항이다. 리터럴이나 조건식을 쓸 수 있는 자리에 추상화를 놓을 수 있고, *적용*의 왼쪽에도 놓을 수 있다. $`f\ a`는 함수 $`f`에 입력 $`a`를 주어 호출한다는 뜻이다. 적용은 왼쪽부터 묶이므로 $`f\ a\ b`는 $`(f\ a)\ b`를 뜻한다. 첫 호출의 결과가 다시 호출할 수 있는 항이어야 한다. 람다의 몸은 식의 범위가 허락하는 한 오른쪽 끝까지 이어진다. 따라서 $`\lambda x.\,f\ x`는 몸이 적용인 추상화다. $`(\lambda x.\,f\ x)\ a`에서는 괄호가 몸의 끝을 표시한다. 새로 생긴 항의 모양은 변수, 추상화, 적용 세 가지다. 트리로 그리면 변수에는 자식이 없고, 추상화에는 자식이 하나, 적용에는 둘이다.

어떤 변수의 출현을 둘러싼 바인더 중 이름이 같은 것이 있으면 그 출현은 *묶인다*. 같은 이름이 여럿이면 가장 가까운 바인더를 따른다. 지금 보는 식 안에 해당 바인더가 없으면 그 출현은 *자유롭다*. 예를 들어 $`x`는 $`\mathsf{flip}`의 몸만 떼어 보면 자유롭고, 추상화 전체에서는 묶인다. 자유로운 출현이 없는 항은 *닫힌 항*이다. $`m`과 $`\mathsf{flip}`은 둘 다 닫혀 있어서 둘을 적용하면 닫힌 식을 실행하게 된다. 치환은 열린 식에도 필요하다. 매개변수가 겹겹이 둘러싸는 함수의 몸만 떼어 내면, 그 몸은 두 매개변수를 바깥에서 받는 열린 식이다. 바깥 매개변수에 값을 넣는 치환도 이 몸 안에서 제대로 작동해야 한다.

$`z`가 바깥에서 주어지는 범위에서 $`(\lambda x.\,\lambda y.\,x)\ z`를 보자. 바깥 함수의 몸은 또 하나의 함수다. 이 함수는 자기 매개변수 $`y`를 쓰지 않는다. 나중에 호출해도 처음 $`x`에 공급한 값을 내야 하므로 결과 함수 안에는 $`z`를 가리키는 참조가 남아야 한다. 안쪽 매개변수의 이름을 바꿔도 이 요구는 같다. 구문 트리에서 두 입력을 명확히 구별하기 위해 변수에서 바인더까지의 거리를 기록한다.

# 2.2 이름 없는 변수
%%%
tag := "ch02-v2-s2"
number := false
%%%

*de Bruijn 인덱스* $`\#i`는 “가장 안쪽에서 바깥으로 세어 $`i`번째인 바인더”로 읽는다. 번호는 0부터 센다. $`\lambda x.\,\lambda y.\,x`의 몸에서 가까운 바인더부터 적으면 $`y`, $`x` 순서다. 따라서 이 항은 $`\lambda.\,\lambda.\,\#1`다. $`\lambda.\,\lambda.\,\#0`은 안쪽 입력을 가리키는 항이다. 조건식과 적용은 새 바인더를 만들지 않는다. 가령 람다 몸 안에 조건식이 있으면 세 자식 모두 같은 자리부터 센다. 몸에 $`(\lambda.\,\#1)\ \#0`가 들어 있으면 두 변수의 번호는 다르지만, 각자 자리에서 바인더를 세었을 때 같은 바깥 입력을 가리킬 수 있다.

열린 항에도 같은 번호를 쓴다. 바깥에서 공급하는 변수의 목록에 순서를 정해 두자. 바깥 범위가 $`z`일 때 항의 뿌리에서 $`z`를 가리키는 표기는 $`\#0`이다. 중간에 람다 하나를 지나 그 몸으로 들어가면 0번은 방금 지나온 람다의 몫이다. 바깥 변수는 이제 $`\#1`이다. 일반적으로 항 내부의 바인더 $`d`개 아래에서 $`d`보다 작은 인덱스는 그 바인더 중 하나를 가리킨다. $`d+i`는 바깥 목록의 $`i`번을 가리킨다. 그 자리에 항목이 없어도 구문 트리를 만들 수는 있다. 다만 변수의 타입을 유도할 때는 그 자리를 조회할 수 없다.

이름이 붙은 식에서 인덱스를 구하려면 뿌리에서 변수 잎까지 내려간다. 바인더의 몸으로 들어갈 때마다 새 이름을 목록의 맨 앞에 놓는다. 변수 잎에서는 처음으로 이름이 일치하는 위치를 읽는다. $`\lambda x.\,\lambda x.\,x`에서는 안쪽 바인딩이 바깥 바인딩을 가리므로 0번을 택한다. 안쪽 이름과 그 이름이 묶는 출현을 모두 새 이름으로 바꿔도 같은 트리가 나온다. 이렇게 묶인 이름만 일관되게 바꾼 항을 같게 보는 관계를 *α 동치*라고 한다. 인덱스를 쓰면 그런 이름 변경에 별도의 등식 규칙이 필요 없다. 열린 트리를 해석할 때는 바깥 변수의 순서도 함께 알아야 한다. 인덱스를 두고 바깥 변수의 순서만 바꾸면 트리의 뜻이 달라질 수 있다.

이 표기로 관통 예제의 함수를 다시 적어 보자. 입력이 쓰이는 자리는 몸의 조건 자리다. 그 자리에서부터 바인더를 센다.

$$`\mathsf{flip}=\lambda.\,\mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`


# 2.3 이름 바꾸기와 치환
%%%
tag := "ch02-v2-s3"
number := false
%%%

*이름 바꾸기* $`\rho`는 인덱스를 인덱스로 보낸다. 항 $`t`의 자유 참조를 이 대응으로 바꾼 결과를 $`\operatorname{ren}\rho\,t`로 쓴다. $`t` 안의 바인더 아래에 놓이지 않은 변수 잎에서는 $`\#i`를 $`\#(\rho(i))`로 바꾼다. 리터럴은 그대로 두고, 조건식의 세 자식과 적용의 두 자식에는 재귀적으로 같은 일을 한다. 람다에서는 바인더를 그대로 두고 올린 대응 $`\operatorname{up}(\rho)`로 몸의 이름을 바꾼다. 새로 들어온 입력은 여전히 0번이다. 바인더 밖에서 $`i`번을 $`\rho(i)`번으로 보냈다면, 몸 안에서는 $`i+1`번을 $`\rho(i)+1`번으로 보낸다.

$$`\begin{aligned}\operatorname{up}(\rho)(0)&=0,&\operatorname{up}(\rho)(i+1)&=\rho(i)+1,\\\operatorname{ren}\rho\,(\lambda.\,b)&=\lambda.\,\operatorname{ren}(\operatorname{up}(\rho))\,b.\end{aligned}`

후속자 대응 $`\mathsf{succ}(i)=i+1`은 바깥 목록 맨 앞에 자리를 하나 더 만든다는 뜻이다. 이 대응으로 $`\lambda.\,\#0`의 이름을 바꿔도 그 항은 그대로다. 트리 안쪽의 바인더가 변수를 묶기 때문이다. 반면 $`\lambda.\,\#1`에 적용하면 $`\lambda.\,\#2`이 된다. $`\operatorname{up}(\mathsf{succ})(1)=2`이기 때문이다. 따라서 트리의 인덱스를 밀어 올리려면 트리를 따라 내려가며 바인더를 확인해야 한다. 적혀 있는 수를 모두 하나씩 늘리면 트리 안에서 묶인 출현까지 옮기게 된다.

*정의 2.1 (바인더 아래 동시 치환).* 치환 $`\sigma`는 인덱스 $`i`마다 항 $`\sigma(i)`를 정한다. $`t[\sigma]`는 $`t`에 동시 치환을 적용한 결과다. 리터럴은 그대로 두고, 조건식과 적용에서는 각 자식에 치환을 적용한다. 변수 $`\#i`는 $`\sigma(i)`로 바꾼다. 람다 아래로 들어갈 때는 다음 두 식으로 정한 올린 치환 $`\operatorname{lift}(\sigma)`를 쓴다.

$$`\begin{aligned}\operatorname{lift}(\sigma)(0)&=\#0,&\operatorname{lift}(\sigma)(i+1)&=\operatorname{ren}\mathsf{succ}\,(\sigma(i)),\\(\lambda.\,b)[\sigma]&=\lambda.\,(b[\operatorname{lift}(\sigma)]).\end{aligned}`

첫 식은 람다 자신의 변수를 지킨다. 두 번째 식의 $`i+1`번은 원래 바인더에 들어가기 전 $`i`번이었다. 먼저 원래 치환에서 그 자리에 넣을 항을 찾는다. 다음으로 그 항의 자유 참조를 밀어 올려 도착 쪽 바인더의 자리를 비운다. 밀어 올릴 대상은 찾아낸 *항의 트리*다. 조회할 번호만 올리면 치환의 다른 항목을 고를 뿐, 찾아낸 항 속의 참조가 옮겨지지 않는다. ‘동시’라는 말은 넣을 항을 한 번 고른 뒤에 그 항에 원래 치환을 또 적용하지 않는다는 뜻이다. $`\sigma(0)=\#1`이고 $`\sigma(1)=\mathsf{false}`일 때 $`\#0`에 치환하면 도착 문맥의 $`\#1`이 나온다. $`\sigma`가 출발 쪽 1번을 리터럴로 보내더라도 이 결과는 그대로다.

함수 호출에 쓰는 동시 치환을 따로 정해 두자. 몸 $`b`의 바깥 범위에는 0번 자리에 매개변수가 있다. 인자 $`a`는 호출 자리의 바깥 범위에서 해석한다. $`\operatorname{single}(a)(0)=a`와 $`\operatorname{single}(a)(i+1)=\#i`으로 정한다. 몸에 이 치환을 적용한 결과는 $`\operatorname{inst}(b,a)=b[\operatorname{single}(a)]`라고 쓴다. 이름을 쓸 때는 $`b[a/x]`다. 두 번째 식은 매개변수 자리가 사라진 것을 반영한다. 가령 $`\#1`에 어떤 인자를 넣어도 $`\#0`이 된다. 예전에는 매개변수를 지나 참조했지만, 새 범위에는 그 자리가 없다. 그 출현이 람다 하나를 더 지난 곳에 있다면, 치환을 올려 호출의 매개변수는 지우고 안쪽 람다의 매개변수는 남긴다.

$`(\lambda x.\,\lambda y.\,x)\ z`에서 치환 부분을 계산해 보자. 바깥 변수는 $`z` 하나다. 호출 자리의 인자는 $`\#0`이고, 바깥 람다의 몸은 $`\lambda.\,\#1`이다. 계산에서 이 몸의 바인더는 남는다. 인자가 그 바인더를 지나는 마지막 줄에서 인덱스가 하나 올라간다.

$$`\begin{aligned}\operatorname{inst}(\lambda.\,\#1,\#0)&=(\lambda.\,\#1)[\operatorname{single}(\#0)]\\&=\lambda.\,(\#1[\operatorname{lift}(\operatorname{single}(\#0))])\\&=\lambda.\,\operatorname{ren}\mathsf{succ}\,(\operatorname{single}(\#0)(0))\\&=\lambda.\,\operatorname{ren}\mathsf{succ}\,(\#0)\\&=\lambda.\,\#1.\end{aligned}`

식의 처음과 끝에 나오는 $`\lambda.\,\#1`은 서로 다른 범위에서 읽어야 한다. 입력으로 준 몸에서는 그 자유 참조가 매개변수 $`x`를 가리킨다. 결과에서는 같은 번호가 $`z`를 가리킨다. 이름을 적으면 결과는 $`\lambda y.\,z`다. 여기서는 치환을 계산했으므로 어떤 항이든 인자로 받을 수 있다. 인자가 변수인 적용이 한 걸음 갈 수 있는지는 별개의 문제다.

:::annotatedFormula
바인더 아래 올린 동시 치환의 구조 해부

$$`(\lambda.\,b)[\sigma] \;=\; \lambda.\,\bigl(b[\operatorname{lift}(\sigma)]\bigr), \qquad \underbrace{\operatorname{lift}(\sigma)(0) = \#0}_{\text{1. protect inner binder}}, \qquad \underbrace{\operatorname{lift}(\sigma)(i+1) = \operatorname{ren}\mathsf{succ}\,(\sigma(i))}_{\text{2. shift outer replacement tree}}`

* *1. 안쪽 바인더 보호:* $`b` 내부의 인덱스 $`0`은 방금 건넌 $`\lambda` 자신의 매개변수이므로 $`\operatorname{lift}(\sigma)`는 $`\#0`을 그대로 유지한다.
* *2. 포획 회피 이동:* 바깥의 옛 자리 $`i`는 몸 안에서 $`i+1`이 되며, 대체 트리 $`\sigma(i)`에 $`\operatorname{ren}\mathsf{succ}`를 적용해 자유 인덱스가 자리 $`0`에 포획되지 않게 한다.
* *3. 동시 단일 패스:* 찾아낸 대체 트리 $`\sigma(i)`에 원래 치환 $`\sigma`를 다시 적용하지 않고 한 번에 치환을 마친다.
:::

:::figureDiagram "ch02-debruijn-subst"
`(λx. λy. x) z`에서 안쪽 `λ`를 건널 때 `lift(single #0)`는 바깥 자유 참조 `#0`을 `#1`(`λy. z`)로 밀어 올리는 반면, `ren Nat.succ`를 생략하면 `#0`(`λy. y`)으로 포획된다.
:::

# 2.4 값 호출 β
%%%
tag := "ch02-v2-s4"
number := false
%%%

$`t\to_v u`는 “항 $`t`에서 값 호출로 한 걸음 계산하면 $`u`가 된다”로 읽는다. 정의 1.1은 조건식 규칙 세 개를 주었고, 그 조각에서는 리터럴만 값이었다. 여기서 값은 리터럴 또는 람다다. 몸에서 할 일이 남아 있어도 람다는 값이다. 몸을 계산하기 전에 호출을 통해 입력을 공급해야 한다. 따라서 추상화가 단독으로 놓여 있을 때 실행 규칙은 그 몸으로 들어가지 않는다.

1장의 조건식 규칙 세 개를 먼저 적는다. 조건이 한 걸음 갈 수 있으면 조건 자리에서 그 걸음을 밟는다. 조건이 불 리터럴이면 그에 맞는 가지를 한 걸음에 고른다.

$$`\dfrac{c\to_v c'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v\mathsf{if}\ c'\ \mathsf{then}\ t\ \mathsf{else}\ e}\;\textsf{If-Cond}`

$$`\dfrac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v e}\;\textsf{If-False}`

적용에서는 먼저 왼쪽 자리를 본다. App-Fun의 전제는 함수 자리가 한 걸음 간다는 것이다. 적용을 그대로 두고 그 자리의 항만 새 항으로 바꾼다. App-Arg에는 전제가 둘이다. (1) 함수 자리는 값이고 (2) 인자가 한 걸음 간다. 그러면 함수는 그대로 두고 인자를 한 걸음 간 결과로 바꾼다. 왼쪽에 적용할 걸음 규칙을 찾지 못했다고 해서 오른쪽을 계산할 수 있는 것은 아니다. (1)이 요구하는 것은 *값*이다. 예컨대 변수는 걸음이 없지만 값에도 속하지 않는다. App-Arg가 확인하는 것은 함수 자리의 항이 값의 모양인지다.

$$`\dfrac{f\to_v f'}{f\ a\to_v f'\ a}\;\textsf{App-Fun}\qquad\dfrac{\operatorname{Value}(f)\qquad a\to_v a'}{f\ a\to_v f\ a'}\;\textsf{App-Arg}`

함수 호출 자체는 β 규칙으로 계산한다. 함수 자리는 추상화이고 인자는 값이어야 한다. 결과는 정의 2.1의 치환을 몸에 적용한 항이다. β가 하는 일은 치환까지다. 치환한 몸에서 조건식이 드러나면 그 조건식은 *다음* 걸음의 출발점이다.

$$`\dfrac{\operatorname{Value}(v)}{(\lambda x.\,b)\ v\to_v b[v/x]}\;\beta`

조건 자리가 람다이면 선택할 가지를 정하는 규칙이 없다. 함수 자리가 리터럴인 적용에서도 App-Arg로 인자를 계산할 수는 있다. 하지만 양쪽이 값이 된 뒤에는 β를 쓸 수 없다. 걸음 관계는 이 구별을 구문만 보고 한다. 여섯 규칙 어디에도 타입 전제는 없다. 한편 $`b[a/x]`의 계산은 $`a`가 변수일 때도 할 수 있다. 이때 β는 쓸 수 없다. 2.3절에서는 열린 치환만 계산했으므로 β 걸음을 밟지 않았다.

이제 입력선 $`m`을 연결한다. 아래에는 화살표가 셋이다. 화살표마다 별도의 규칙 적용이 하나씩 들어 있다.

$$`\begin{aligned}\mathsf{flip}\ m&\to_v\mathsf{flip}\ \mathsf{true}\\&\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\\&\to_v\mathsf{false}.\end{aligned}`

첫 걸음에서는 함수 자리가 이미 람다다. If-False로 인자가 $`m\to_v\mathsf{true}`를 밟는다. App-Arg가 새 인자를 끼워 적용을 다시 만든다. 이제 인자가 리터럴이므로 β를 쓴다. 몸에서 $`\#0`의 출현 하나를 $`\mathsf{true}`로 바꾼다. 마지막에는 If-True로 가지를 고른다. 첫 걸음 안에서 하는 조건식 계산은 1장과 같지만, 이 계산이 일어나는 곳은 적용 안쪽이다. 결정성 증명에서는 계산이 일어나는 자리와 그 자리에서 쓰는 규칙을 구별한다.

# 2.5 단순 타입 규칙
%%%
tag := "ch02-v2-s5"
number := false
%%%

이 언어의 타입은 $`\mathsf{Bool}`과 화살표 $`A\to B`이다. 화살표는 “$`A`를 받아 $`B`를 준다”로 읽는다. 화살표 양 끝에는 타입이 오므로 함수가 다른 함수를 받거나 돌려줄 수 있다. 화살표는 오른쪽부터 묶인다. $`A\to B\to C`는 결과가 $`B\to C` 타입인 함수다. $`(A\to B)\to C`에서는 인자가 함수다. 괄호에 따라 첫 호출에 필요한 인자가 달라진다. 단순 타입 안에는 항이 없다. 호출의 인자를 바꾸면 결과 항은 달라질 수 있지만, 그 호출에 택한 화살표의 공역은 그대로다.

*정의 2.2 (단순 타입 판단).* $`\Gamma\vdash t:A`는 “문맥 $`\Gamma`의 가정 아래에서 $`t`의 타입은 $`A`다”로 읽는다. 문맥은 변수 자리마다 주어진 타입의 목록이다. $`A::\Gamma`는 $`A`를 가장 새 항목으로 맨 앞에 붙인 목록이다. 빈 문맥은 $`\varnothing`로 나타내거나 판단 기호의 왼쪽을 비워 둔다. 아래 규칙으로 만든 유도가 있을 때, 그리고 그때에만 이 판단이 성립한다. 조회 $`\operatorname{Lookup}(\Gamma,i,A)`는 목록의 $`i`번에 $`A`가 있다는 뜻이다.

$$`\dfrac{}{\operatorname{Lookup}(A::\Gamma,0,A)}\;\textsf{Here}\qquad\dfrac{\operatorname{Lookup}(\Gamma,i,A)}{\operatorname{Lookup}(B::\Gamma,i+1,A)}\;\textsf{There}`

예를 들어 가장 새 가정이 화살표 타입이고 그 다음이 불 타입이면, 불 타입을 조회할 때 There로 한 칸 물러난 뒤 Here로 멈춘다. 바깥으로 한 칸 갈 때마다 문맥에서 항목이 하나씩 줄어든다. 빈 문맥에서는 조회 유도의 마지막에 놓을 규칙이 없다. 따라서 변수 하나만으로는 빈 문맥에서 타입을 받을 수 없다. 문맥의 각 항목에는 타입만 적는다. 변수의 번호는 항목의 주소다. 어느 깊이에서 읽더라도 그곳의 타입을 그대로 쓴다.

$$`\dfrac{}{\Gamma\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{}{\Gamma\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{\operatorname{Lookup}(\Gamma,i,A)}{\Gamma\vdash\#i:A}\;\textsf{Var}`

$$`\dfrac{\Gamma\vdash c:\mathsf{Bool}\qquad\Gamma\vdash t:A\qquad\Gamma\vdash e:A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e:A}\;\textsf{If}`

If의 두 가지에는 같은 타입을 주어야 한다. 이 규칙은 조건과 별개로 양쪽 가지를 검사하며, 공통 타입으로 화살표도 허용한다. 실행에서는 조건이 리터럴이 되자마자 해당 가지를 고른다. 타입 유도에서는 어느 가지가 선택되더라도 같은 타입이 나오도록 양쪽을 확인한다. 예를 들어 조건이 참 리터럴이라 해도 한 가지에는 불을, 다른 가지에는 추상화를 놓은 조건식에 타입을 주는 규칙은 없다. 5장에서는 조건에 따라 가지의 타입이 달라지는 규칙을 다룬다.

$$`\dfrac{A::\Gamma\vdash b:B}{\Gamma\vdash\lambda.\,b:A\to B}\;\textsf{Lam}\qquad\dfrac{\Gamma\vdash f:A\to B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\ a:B}\;\textsf{App}`

Lam은 가정 하나를 빌려 몸을 검사하고 결론에서 갚는다. (1) 정한 입력 타입을 문맥 맨 앞에 놓는다. (2) 그 문맥에서 몸의 출력 타입을 유도한다. (3) 빌린 가정을 문맥에서 거두고 그 타입을 화살표 왼쪽에 적는다. 몸 안에서 람다를 더 만나면 그 람다의 가정을 하나 더 빌렸다가 먼저 갚는다. App에서는 화살표를 반대쪽에서 사용한다. 함수 자리의 정의역과 정확히 같은 타입으로 인자를 유도하면 적용에는 공역 타입이 주어진다. 두 전제의 유도는 같은 문맥에서 시작한다. 호출을 위한 새 자리를 만들거나 인자를 값으로 만드는 일은 여기서 필요 없다.

$`\mathsf{flip}`에서는 몸의 조건 자리가 빌린 입력의 타입을 정한다. $`G=\mathsf{Bool}::\varnothing`로 놓고 몸을 $`F=\mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`로 줄여 쓴다. 트리에서 Var 바로 위에 조회 유도가 들어간다. 두 가지를 유도하는 규칙은 각각 Lit다.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{\operatorname{Lookup}(G,0,\mathsf{Bool})}\;\textsf{Here}}{G\vdash\#0:\mathsf{Bool}}\;\textsf{Var}\qquad\dfrac{}{G\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{}{G\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}}{G\vdash F:\mathsf{Bool}}\;\textsf{If}}{\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}}\;\textsf{Lam}`

$`\mathsf{flip}\ m`의 타입을 유도할 때는 위 트리 전체를 App의 왼쪽 전제로 쓴다. 오른쪽은 Lit 세 개를 전제로 쓰는 If다. $`m`의 조건은 거짓이고, 첫 가지는 거짓, 두 번째 가지는 참이다.

$$`\dfrac{\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}\qquad\dfrac{\vdash\mathsf{false}:\mathsf{Bool}\quad\vdash\mathsf{false}:\mathsf{Bool}\quad\vdash\mathsf{true}:\mathsf{Bool}}{\vdash m:\mathsf{Bool}}\;\textsf{If}}{\vdash\mathsf{flip}\ m:\mathsf{Bool}}\;\textsf{App}`


# 2.6 Lean: 재귀 함수와 계산 등식
%%%
tag := "ch02-v2-s6"
number := false
%%%

구문은 `Simple`에 있다. 다음은 두 귀납 선언에서 동등성 검사와 출력을 위한 인스턴스를 뺀 것이다. 이 발췌에만 별도 네임스페이스를 둔다. 뒤에 나오는 판단은 공유 타입을 그대로 쓴다.

```lean
namespace Simple
namespace FunctionsAndSubstitution
namespace Syntax

inductive Ty where
  | bool
  | arr (A B : Ty)

inductive Tm where
  | lit (b : Bool)
  | ite (c t e : Tm)
  | var (i : Nat)
  | lam (body : Tm)
  | app (f a : Tm)

end Syntax
```

`Tm.lit`에 담는 값의 Lean 타입은 `Bool`이다. 이 항이 타입 규칙으로 받는 것은 타입 트리 `Ty.bool`이다. 람다에는 몸만 저장하고 입력 타입은 타입 규칙에서 정한다.

`def`로 값이나 함수에 이름을 붙인다. *패턴 매칭*에서는 `=>` 왼쪽에 입력의 생성자를 적고 오른쪽에서 쓸 필드에 이름을 준다. `up`은 재귀 호출 없이 0과 후속자를 나눈다.

```lean
namespace Syntax

def up (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

end Syntax
```

이름 바꾸기의 Lean 타입은 `Nat → Nat`이다. `fun i => i + 1`은 입력에 이름을 붙이고 그 입력으로 출력을 계산한다. `Nat.succ`와 마찬가지로 다른 함수에 인자로 넘길 수 있다. `Tm.lam`으로 만든 항은 이 책의 실행 규칙에서 다루는 데이터다. 다음 증명은 함수 외연성 정리 `funext`로 임의의 입력 `i`에서 두 Lean 함수의 결과를 비교한다.

```lean
example : (fun i : Nat => i + 1) = Nat.succ := by
  apply funext
  intro i
  rfl
```

같은 발췌 네임스페이스에서 `ren`의 다섯 경우를 보자. 람다 패턴은 몸에 `b`라는 이름을 준다. 대응이 달라져도 재귀 호출은 언제나 바로 아래 자식으로 내려간다. 그래서 *구조적 재귀*다. 새 트리에 재귀 호출을 하려면 별도로 종료를 설명해야 한다.

```lean
namespace Syntax

def ren (ρ : Nat → Nat) : Tm → Tm
  | Tm.lit b => Tm.lit b
  | Tm.ite c t e => Tm.ite (ren ρ c) (ren ρ t) (ren ρ e)
  | Tm.var i => Tm.var (ρ i)
  | Tm.lam b => Tm.lam (ren (up ρ) b)
  | Tm.app f a => Tm.app (ren ρ f) (ren ρ a)

end Syntax
```

`sub`는 변수 자리에서 대체 항을 반환한다. 람다 아래에서는 `lift`가 0번을 지키고 예전 변수의 대체 항을 밀어 올린다. `single`은 한 자리를 지우는 치환이고, `inst`는 그 치환을 몸에 적용한다.

```lean
namespace Syntax

def lift (σ : Nat → Tm) : Nat → Tm
  | 0 => Tm.var 0
  | i+1 => ren Nat.succ (σ i)

def sub (σ : Nat → Tm) : Tm → Tm
  | Tm.lit b => Tm.lit b
  | Tm.ite c t e => Tm.ite (sub σ c) (sub σ t) (sub σ e)
  | Tm.var i => σ i
  | Tm.lam b => Tm.lam (sub (lift σ) b)
  | Tm.app f a => Tm.app (sub σ f) (sub σ a)

def single (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => Tm.var i

def inst (t a : Tm) : Tm := sub (single a) t

end Syntax
```

치환 `Tm.var`를 적용하면 각 자리의 변수가 그대로 나온다. 이 치환을 올려도 결과는 같다. `funext`를 적용한 뒤 `intro`로 임의의 입력을 고정한다. `cases`로 그 입력을 정의와 같은 경우로 나눈다. 0번에서는 양쪽 모두 0번 변수를 돌려준다. 후속자 자리에서는 바로 앞 번호의 변수를 찾아 하나 밀어 올린다.

```lean
theorem lift_var : lift Tm.var = Tm.var := by
  apply funext
  intro i
  cases i with
  | zero => rfl
  | succ i => rfl
```

`simp [sub]`는 이번 단순화에 `sub`의 계산 등식을 더한다. 람다나 변수처럼 생성자가 드러나 있으면 그에 맞는 식으로 치환을 펼친다. 몸의 모양을 모르면 거기서 계산이 멈출 수 있다. 아래 열린 예에서는 대체 항을 찾고 그 인덱스를 옮기는 데 필요한 등식도 함께 준다.

```lean
example :
    inst (Tm.lam (Tm.var 1)) (Tm.var 0) =
      Tm.lam (Tm.var 1) := by
  simp [inst, sub, lift, single, ren]
```

등식 `h`의 왼쪽을 오른쪽으로 바꿀 때는 `rw [h]`, 반대 방향으로 바꿀 때는 `rw [← h]`를 쓴다. `show P`는 Lean의 계산으로 현재 목표와 같은 명제 `P`를 목표로 제시한다. 첫 증명은 올린 치환을 드러내고 `lift_var`로 다시 쓴다. 둘째 증명은 등식을 거꾸로 써서 목표를 주어진 전제로 바꾼다. 이 전술로 바꾸는 것은 Lean의 등식 목표다. 대상 언어의 한 걸음에는 별도의 규칙이 필요하다.

```lean
example (b : Tm) :
    sub Tm.var (Tm.lam b) = Tm.lam (sub Tm.var b) := by
  show Tm.lam (sub (lift Tm.var) b) = _
  rw [lift_var]

example (b : Tm) (h : sub (lift Tm.var) b = t) :
    sub Tm.var b = t := by
  rw [← lift_var]
  exact h
```

`subApp`은 적용 전체에 거는 치환을 두 자식의 치환으로 바꾼다. 이렇게 연산을 자식 쪽으로 보내는 등식이나 리터럴 위의 연산을 없애는 등식은 `simp`의 기본 규칙으로 쓰기 좋다.

```lean
@[simp] theorem subApp (σ : Nat → Tm) (f a : Tm) :
    sub σ (Tm.app f a) = Tm.app (sub σ f) (sub σ a) := rfl
```

`simp only [subApp]`은 아래에 나오는 적용 등식만 사용한다. 치환을 적용의 두 자식으로 보내는 다시 쓰기만 확인하고 싶을 때 쓴다.

```lean
example (σ : Nat → Tm) (f a : Tm)
    (h : Tm.app (sub σ f) (sub σ a) = t) :
    sub σ (Tm.app f a) = t := by
  simp only [subApp]
  exact h
```

합성 등식은 짧게 적은 치환을 훨씬 큰 항으로 펼칠 수 있다. 두 방향을 모두 허용하면 단순화기가 처음 식으로 되돌아올 수 있다. 합성 등식은 필요한 자리에서 `rw`로 방향을 정해 쓴다.

문맥은 `List Ty` 타입이다. 빈 리스트는 `[]`, 첫 항목이 `A`인 리스트는 `A :: Γ`로 적는다. `(e : T)`는 Lean에 `e`를 타입 `T`로 검사하라는 표기다. 다음 코드에서는 Here와 There를 쓰고, 더 새로운 불 타입 가정을 건너뛰어 조회하는 예도 보인다.

```lean
example : Lookup (A :: Γ) 0 A :=
  Lookup.here

example (h : Lookup Γ i A) :
    Lookup (B :: Γ) (i + 1) A :=
  Lookup.there h

example :
    HasType [Ty.bool, Ty.arr Ty.bool Ty.bool]
      (Tm.var 1) (Ty.arr Ty.bool Ty.bool) :=
  HasType.var (Lookup.there Lookup.here)
```

`HasType`의 생성자마다 2.5절 규칙 하나의 전제를 받는다. 조건과 양쪽 가지가 필요한 If와, 늘어난 문맥에서 몸의 유도 하나를 받는 Lam을 비교해 보자. 치환은 언제나 결과 트리를 내므로 함수로 쓴다. 항은 타입을 받지 못할 수도 있고 여러 타입을 받을 수도 있으므로 `HasType`은 귀납 관계로 둔다.

```lean
example : HasType Γ (Tm.lit b) Ty.bool :=
  HasType.lit

example (hc : HasType Γ c Ty.bool) (ht : HasType Γ t A)
    (he : HasType Γ e A) : HasType Γ (Tm.ite c t e) A :=
  HasType.ite hc ht he

example (h : Lookup Γ i A) : HasType Γ (Tm.var i) A :=
  HasType.var h

example (h : HasType (A :: Γ) b B) :
    HasType Γ (Tm.lam b) (Ty.arr A B) :=
  HasType.lam h

example (hf : HasType Γ f (Ty.arr A B))
    (ha : HasType Γ a A) :
    HasType Γ (Tm.app f a) B :=
  HasType.app hf ha
```

값의 생성자에는 실행 전제가 없다. 이어지는 `Step`의 생성자 여섯 개는 2.4절 규칙과 같은 순서로 놓았다. App-Arg의 첫 전제는 값의 증거이고 둘째는 걸음의 증거다.

```lean
example : Value (Tm.lit b) := Value.lit

example : Value (Tm.lam b) := Value.lam

example (h : Step c c') :
    Step (Tm.ite c t e) (Tm.ite c' t e) :=
  Step.iteCond h

example : Step (Tm.ite (Tm.lit true) t e) t :=
  Step.iteTrue

example : Step (Tm.ite (Tm.lit false) t e) e :=
  Step.iteFalse

example (h : Step f f') :
    Step (Tm.app f a) (Tm.app f' a) :=
  Step.appFun h

example (hf : Value f) (ha : Step a a') :
    Step (Tm.app f a) (Tm.app f a') :=
  Step.appArg hf ha

example (hv : Value v) :
    Step (Tm.app (Tm.lam b) v) (inst b v) :=
  Step.beta hv
```

이제 2.5절의 타입 유도 트리를 적어 보자. `show` 줄에서 몸을 드러내면 `HasType.ite`의 세 인자가 트리의 세 갈래에 대응한다. 호출을 유도할 때는 공유 정리 `flipBit_typed`에서 함수의 타입을 얻는다.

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

실행에서는 화살표마다 증명을 따로 만든다. 첫 걸음의 입력 신호를 펼치면 `Step.iteFalse`가 요구하는 출발 항이 나온다. 둘째 걸음의 `Step.beta`는 치환을 통해 조건식에 도착한다. 셋째 증명에서 그 조건식의 참 가지를 고른다.

```lean
theorem flipInputFirst :
    Step (Tm.app flipBit m)
      (Tm.app flipBit (Tm.lit true)) :=
  Step.appArg Value.lam Step.iteFalse

theorem flipInputBeta :
    Step (Tm.app flipBit (Tm.lit true))
      (Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true)) :=
  Step.beta Value.lit

theorem flipInputSelect :
    Step (Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true))
      (Tm.lit false) :=
  Step.iteTrue
```

이어진 두 걸음을 한 명제로 묶으려면 공통 중간 항과 두 걸음의 증거를 준다. `∃ u, P u`에는 증인 `u`와 `P u`의 증명이 필요하다. `P ∧ Q`에는 두 명제의 증명이 모두 필요하다. 두 경우 모두 `⟨_, _⟩`로 필요한 항목을 채운다. 바깥 괄호에서 중간 적용을 고르고 안쪽 괄호에서 그 항에 들어가는 걸음과 나오는 걸음의 증거를 준다.

```lean
example :
    ∃ u, Step (Tm.app flipBit m) u ∧
      Step u
        (Tm.ite (Tm.lit true)
          (Tm.lit false) (Tm.lit true)) :=
  ⟨Tm.app flipBit (Tm.lit true),
    ⟨flipInputFirst, flipInputBeta⟩⟩
```

## 역전 보조정리와 단순화
%%%
tag := "ch02-v2-s10"
number := false
%%%

§1.6과 §1.7의 경우 나누기는 Lean에 맡길 수 있다. *역전 보조정리*는 어떤 모양의 결론으로 끝날 수 있는 유도를 동치 하나로 말해 준다. 전술 `simp`는 더 적용할 수 없을 때까지 목표를 등식과 동치로 다시 쓰고, `@[simp]`를 붙인 보조정리는 그 기본 집합에 들어간다. 알맞은 역전 보조정리에 이 표시를 붙여 두면, `simp`는 구체적인 회로의 걸음을 그 전제나 간단한 등식으로 바꾼다.

```lean
@[simp] theorem _root_.Simple.IfStep.lit_iff :
    IfStep (Tm.lit b) u ↔ False := by
  apply Iff.intro
  · intro h
    exact absurd h IfStep.lit_no_step
  · intro h
    cases h

@[simp] theorem _root_.Simple.IfStep.true_iff :
    IfStep (Tm.ite (Tm.lit true) t e) u ↔ u = t := by
  apply Iff.intro
  · intro h
    cases h with
    | iteTrue => rfl
    | iteCond h' => exact absurd h' IfStep.lit_no_step
  · intro h
    cases h
    exact IfStep.iteTrue

@[simp] theorem _root_.Simple.IfStep.false_iff :
    IfStep (Tm.ite (Tm.lit false) t e) u ↔ u = e := by
  apply Iff.intro
  · intro h
    cases h with
    | iteFalse => rfl
    | iteCond h' => exact absurd h' IfStep.lit_no_step
  · intro h
    cases h
    exact IfStep.iteFalse

@[simp] theorem _root_.Simple.IfStep.cond_iff :
    IfStep (Tm.ite c t e) (Tm.ite c' t e) ↔
      IfStep c c' := by
  apply Iff.intro
  · intro h
    cases h with
    | iteCond h' => exact h'
  · intro h
    exact IfStep.iteCond h

@[simp] theorem _root_.Simple.IfStep.nested_lit_iff :
    IfStep (Tm.ite (Tm.ite a b c) t e) (Tm.lit d) ↔
      False := by
  apply Iff.intro
  · intro h
    cases h
  · intro h
    cases h
```

다섯 보조정리는 차례로 이렇게 말한다. 리터럴에서는 걸음이 없다. 조건이 $`\mathsf{true}`인 조건식은 then 가지로 가고 다른 곳으로는 가지 않는다. $`\mathsf{false}`와 else 가지도 마찬가지다. 두 가지를 그대로 두는 걸음은 조건의 걸음에서 온다. 조건이 조건식인 조건식은 리터럴로 가지 않는다. 둘째와 셋째는 각자의 모양에서 정리 1.3을 이미 담고 있다. 증명마다 방향이 둘이다. 전술 `apply Iff.intro`는 방향마다 목표를 하나씩 남기고, 글머리 `·`는 그 아래 들여쓴 블록이 닫을 때까지 남은 첫 목표에 집중한다. `true_iff`의 둘째 방향은 `h : u = t`를 가정하고 `cases h`로 `u`를 `t`로 바꾼다. 그러면 목표가 공리가 된다.

이 보조정리들이 있으면, `simp`는 등록한 좌변에 맞는 목표를 만났을 때 결론을 그 전제나 더 간단한 등식으로 바꾼다. §1.6에서 `apply`가 한 일과 같다. 회로는 펼쳐 적는다. `nestedIf`와 `reducedIf`는 정의이므로, 보조정리가 그 트리와 맞으려면 먼저 정의를 펼쳐야 한다. `simp`에게 펼치게 하는 방법은 2장에서 배운다.

```lean
example : IfStep
    (Tm.ite
      (Tm.ite (Tm.lit false) (Tm.lit false) (Tm.lit true))
      (Tm.lit false) (Tm.lit true))
    (Tm.ite (Tm.lit true) (Tm.lit false)
      (Tm.lit true)) := by
  simp

example : ¬ IfStep
    (Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true))
    (Tm.lit true) := by
  simp

example : ¬ IfStep
    (Tm.ite
      (Tm.ite (Tm.lit false) (Tm.lit false) (Tm.lit true))
      (Tm.lit false) (Tm.lit true))
    (Tm.lit false) := by
  simp
```

첫 예에서 `cond_iff`는 `m`을 펼쳐 적은 상태에서 목표를 `IfStep m (Tm.lit true)`로 바꾸고, `false_iff`는 그것을 `Tm.lit true = Tm.lit true`로 바꾸며, `simp`는 이 등식을 반사성으로 닫는다. 둘째 예에서 `true_iff`는 `Tm.lit true = Tm.lit false`를 주는데, `Tm.lit`의 인자를 비교하면 `true = false`가 되어 거짓이다. 셋째 예에서 `nested_lit_iff`는 목표를 `¬ False`로 다시 쓴다. 경우 나누기를 손으로 쓸 필요가 없다.

펼침은 어디서 멈출까? 맞는 보조정리가 없는 곳에서 멈춘다. 조건이 모르는 항 `c`, 곧 메타언어의 변수라면 다섯 보조정리 어느 것도 좌변이 목표와 맞지 않아 `simp`가 할 수 있는 일이 없다.

```lean -keep +error
example (c t e : Tm) : IfStep (Tm.ite c t e) e := by
  simp
```

‘`simp` made no progress’라는 오류는 옳은 답이다. `c`의 모양을 모르면 어느 선택 규칙을 쓸지 정할 수 없고, 이 정보만으로는 목표를 증명할 수도 없다. 조건이 $`\mathsf{true}`이면 If-True가 `t`를 고르고, 이때는 `t`와 `e`가 같을 때에만 목표가 성립한다. 아래 `hc`처럼 조건이 $`\mathsf{false}`임을 알면 If-False를 쓸 수 있다. 전술 `cases hc`가 `c`를 `Tm.lit false`로 바꾸면 `simp`가 `false_iff`를 쓸 수 있다.

```lean
example (c t e : Tm) (hc : c = Tm.lit false) :
    IfStep (Tm.ite c t e) e := by
  cases hc
  simp
```

이 도구에는 주의할 점이 셋 있다. `@[simp]`를 붙인 보조정리는 가정이 아니라 증명한 것이어야 한다. 증명하지 않은 다시 쓰기는 이후의 모든 `simp` 증명을 그 보조정리만큼 못 믿게 만든다. simp 보조정리는 더 단순한 쪽으로 다시 써야 한다. 위의 보조정리는 모두 걸음을 그 부분에 대한 진술이나 등식으로 바꾸므로 `simp`가 구체적인 회로에서 끝난다. 반면 새로 생긴 목표에 같은 규칙이 다시 맞는 보조정리는, `simp`가 한도에 걸릴 때까지 되풀이될 수 있다. 목표를 닫으면 증명항이 남지만 스크립트에는 어떤 생성자를 썼는지 드러나지 않는다. 그래서 걸음 하나를 이해하려면 §1.6의 명시적 증명이 낫다.

# 2.7 약화와 치환 보존
%%%
tag := "ch02-v2-s7"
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

두 입력이 모두 불이면 상수 함수와 포획으로 생긴 항등 함수에 같은 타입을 줄 수 있다. 바깥 입력을 참으로, 안쪽 입력을 거짓으로 정해 보자. 올바르게 치환한 몸에서는 참을 얻고, 포획이 일어난 몸에서는 거짓을 얻는다. 포획 때문에 타입 유도가 깨지는 경우도 있다. 바깥 입력에 $`S=\mathsf{Bool}\to\mathsf{Bool}`를 주고 안쪽 매개변수는 $`\mathsf{Bool}`로 둔다. 안쪽 문맥의 1번은 There와 Here로 $`S`를 받는다. 0번에는 Here로 $`\mathsf{Bool}`만 줄 수 있다. 따라서 $`\lambda.\,\#1`에는 $`\mathsf{Bool}\to S`를 줄 수 있지만, 포획된 트리에는 그 타입을 줄 수 없다. 아래 증명에서 지켜야 할 것이 바로 이 조회다. 관계없는 타입을 하나 새로 끌어들이는 바인더 아래에서도 바깥 입력을 제대로 조회할 수 있어야 한다.

이름 바꾸기부터 보자. 출발 문맥 $`\Gamma`의 $`i`번에서 타입 $`S`가 조회될 때마다 도착 문맥 $`\Delta`의 $`\rho(i)`번에서도 같은 $`S`가 조회되면, 이름 바꾸기가 두 문맥을 존중한다고 말한다. $`\Gamma\vdash t:A`이고 이름 바꾸기가 두 문맥을 존중하면 $`\Delta\vdash\operatorname{ren}\rho\,t:A`다. 증명은 타입 유도에 대해 귀납한다. 도착 문맥과 이름 바꾸기 대응은 일반화한다. 변수의 경우 전제에서 새 조회를 얻는다. 리터럴은 그대로다. If와 App에서는 모든 전제에 같은 도착 문맥으로 귀납가정을 적용하고 다시 마지막 규칙을 쓴다. Lam에서는 입력 타입으로 두 문맥을 모두 늘린다. 늘어난 출발 문맥의 0번으로 성공한 조회는 도착 문맥에서도 Here로 성공한다. 예전 자리의 조회는 예전 도착 자리를 찾은 다음 There로 옮긴다. 이 두 경우가 바로 $`\operatorname{up}`의 두 식이다. 올린 대응으로 몸의 귀납가정을 쓰고 Lam으로 마무리한다.

특히 $`\mathsf{succ}`는 $`\Gamma`와 $`B::\Gamma`를 존중한다. 기존 조회에 There를 붙이면 한 칸 뒤에서 같은 타입을 찾기 때문이다. 그래서 $`\Gamma\vdash t:A`에서 $`B::\Gamma\vdash\operatorname{ren}\mathsf{succ}\,t:A`를 얻는다. 이 결과가 *약화*다. `Lang/SimpleMeta.lean`의 `HasType.weaken`은 `HasType.rename`을 특수화한 것이다. 프로그램에 새 가정을 쓸 의무를 지우지 않고 문맥을 늘릴 수 있다. 인덱스로 적은 항은 따라 바뀐다. 새 자리가 가장 가까워졌기 때문이다. 아래 예에서는 불 타입 하나만 들어 있던 문맥의 조회를 재사용한다. 늘어난 문맥에서는 가장 가까운 가정이 화살표지만 조회 결과는 여전히 불 타입이다.

```lean
example :
    HasType [Ty.arr Ty.bool Ty.bool, Ty.bool]
      (ren Nat.succ (Tm.var 0)) Ty.bool :=
  HasType.weaken
    (HasType.var (Lookup.here : Lookup [Ty.bool] 0 Ty.bool))
```

*정리 2.3 (타입을 보존하는 동시 치환).* $`\Gamma\vdash t:A`이고 문맥의 각 가정 $`x:S`에 대해 도착 쪽에서도 필요한 타입을 줄 수 있다고 하자. 즉 출발 문맥 $`\Gamma`의 각 가정에서 $`\Delta\vdash\sigma(x):S`가 성립한다고 하자. 그러면 $`\Delta\vdash t[\sigma]:A`다. 출발 문맥에서 $`x`가 있는 자리에 따라 $`\sigma`의 어느 항목을 꺼낼지 정한다. Lean에서 이 항목별 전제는 `SubOK Δ σ Γ`다. 출발 문맥에서 조회가 하나 성공할 때마다 그 자리에 넣을 항의 타입 유도를 요구한다. 따라서 필요한 타입을 양쪽 모두에 줄 수 있으면 두 자리를 같은 항으로 보내도 된다. 출발 변수 하나를 복잡한 적용으로 보내는 것도 가능하다. 치환이 일대일일 필요는 없고 항의 크기를 유지할 필요도 없다.

*증명 전략.* 한 변수 치환 $`b[a/x]`만 놓고 곧장 귀납하면 바인더를 건널 때 문맥($`B :: \Gamma`)과 치환 대응($`\operatorname{lift}(\sigma)`)이 함께 바뀌는 `Lam` 경우에서 막힌다. 따라서 $`\Gamma \vdash t : A`에 대해 귀납하되 *모든* 도착 문맥 $`\Delta`와 문맥을 보존하는 *모든* 치환 `SubOK Δ σ Γ`에 대해 일반화하고, 약화(`HasType.weaken`)로 `SubOK`를 `Lam` 너머로 끌어올린다.

*Var의 경우.* 원래 유도의 마지막 규칙은 변수의 타입을 조회한 증거를 받았다. 변수에 치환하면 목표 전체가 대신 넣은 항의 타입 판단이 된다. 조회 증거를 치환의 항목별 전제에 넣으면 그 판단을 얻는다. 넣을 항의 모양은 무엇이든 될 수 있으므로 새 유도의 마지막 규칙도 여러 가지다. 치환이 이름 바꾸기라면 자리마다 변수를 넣으므로 Var를 다시 쓴다. 일반 치환에서는 항목별 전제가 주는 유도를 쓴다.

*Lit의 경우.* 리터럴은 치환해도 그대로다. 도착 문맥에서 Lit로 불 타입을 준다. *If의 경우.* 조건과 두 가지의 귀납가정을 같은 치환과 도착 문맥에 적용한다. 새 조건은 여전히 불 타입이다. 치환된 두 가지는 원래 유도에서 얻은 공통 타입을 지킨다. 따라서 새 항들에 If를 다시 적용할 수 있다. 치환을 마친 조건이 실제로 어느 가지를 고를지는 이 유도에서 검사하지 않는다.

*Lam의 경우.* 입력 타입을 $`B`, 몸의 타입을 $`C`라 하자. 몸을 유도한 문맥은 $`B::\Gamma`다. 새 몸은 도착 문맥 $`B::\Delta`에서 치환 $`\operatorname{lift}(\sigma)`를 적용해 얻는다. 0번을 조회했다면 $`B` 타입인 항을 $`B::\Delta`에서 줘야 한다. 이때 $`\#0`을 Here로 조회한다. 예전 자리를 조회했다면 $`\Delta`에서 치환의 항목별 전제를 쓴 다음, 그 결과를 약화로 $`B::\Delta`까지 옮긴다. 예전 자리에 넣을 항에 후속자로 이름을 바꾸는 이유가 여기에 있다. 이 단계에서 대체 항의 자유 참조는 새 자리를 지나 원래 참조를 이어 간다. 이제 몸의 귀납가정으로 늘어난 도착 문맥에서 $`C`를 얻는다. Lam으로 새 가정을 거두고 $`B\to C`를 얻는다.

*App의 경우.* 원래 전제는 함수에 화살표 타입을, 인자에 그 정의역을 주었다. 귀납가정을 두 전제에 쓰면 새 문맥에서도 두 타입이 보존된다. App으로 새 항들을 적용해 원래 공역을 얻는다. 여기서 정의역을 맞출 때는 타입에 치환을 한 뒤의 등식을 구할 필요가 없다. 단순 언어에서는 타입 구문에 치환할 변수가 없으므로 화살표를 그대로 쓴다.

귀납가정은 도착 문맥과 치환을 임의로 바꿔 쓸 수 있어야 한다. 처음의 $`\Delta`와 $`\sigma`로 고정했다면, 늘어난 출발 문맥의 치환으로 $`B::\Delta`에서 성립하는 판단을 얻지 못한다. `Lang/SimpleMeta.lean`의 `Simple.HasType.subst`는 `induction h generalizing Δ σ with`를 쓴다. 람다의 경우에 필요한 새 전제는 `SubOK.lift hσ`다. 이 전제의 증명은 방금 살핀 Here와 There의 두 경우로 이루어진다. 항목별 전제를 올리는 단계와 Lam으로 조립하는 단계를 따로 쓰면 다음과 같다.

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

β에 적용하려면 $`\Gamma\vdash a:B`와 $`B::\Gamma\vdash b:C`를 가정한다. $`\operatorname{single}(a)`로 늘어난 문맥에서 원래 문맥 $`\Gamma`로 돌아간다. 0번에 넣는 항의 타입은 주어진 인자 유도에서 얻는다. 오래된 자리는 $`\Gamma`의 원래 변수로 돌아가므로 원래 조회로 타입을 준다. 정리를 적용하면 $`\Gamma\vdash\operatorname{inst}(b,a):C`다. 이 치환 정리에서 인자의 타입을 줄 때에는 인자가 값일 필요가 없다. 실제 걸음을 논할 때 β 규칙에서 값 전제를 따로 받는다. 공유 메타이론에서 이 특수화의 Lean 이름은 `HasType.inst`이다.

:::disclosure
Lean 4 형식화 · `Simple.HasType.subst`

공유 모듈 `DTBook.Lang.SimpleMeta`가 `HasType.rename`, `HasType.weaken`, `SubOK.lift`, `HasType.subst`, 그리고 단일 인자 특수화 `HasType.inst`를 증명한다. [전체 증명 보기](lean/SimpleMeta.html#HasType.subst).
:::

*정리 2.4 (결정성).* 공유 걸음 관계 `Simple.Step`은 결정적이다. 두 걸음 $`t\to_v u`와 $`t\to_v w`가 있으면 $`u=w`다. 정리 1.3과 같이 첫 걸음 유도에 대해 귀납한다. 두 번째 유도의 도착 항은 일반화한다. 두 유도의 출발 항이 같으므로 두 번째 유도에 쓸 수 있는 마지막 규칙도 제한된다. 보조정리 1.2에서 리터럴에는 걸음이 없음을 보았다. 여섯 규칙의 결론을 보면 람다에서 출발하는 경우도 없다. 따라서 값에는 걸음이 없다. 조건식 세 경우는 [1.7절](chapter-01/index.html#ch01-v2-s6)의 논증과 같다. If-Cond가 둘이면 조건에 대한 귀납가정으로 도착 조건이 같다. 선택 규칙과 If-Cond가 겹치려면 리터럴이 걸음을 밟아야 한다. 두 선택 규칙은 서로 다른 조건 리터럴을 요구하며 같은 선택 규칙끼리는 같은 가지로 간다.

*증명 전략.* 경쟁 도착 항 $`w`를 일반화한 채 $`t \to_v u`에 대해 귀납한다. 적용 규칙들(`App-Fun`, `App-Arg`, `β`) 사이의 교차 경우는 값은 절대 한 걸음도 가지 않는다는 보조정리(`Value v → ¬ Step v v'`)로 모두 배제되며, 이 과정에서 왜 `App-Arg`에 함수 값 전제가 필요하고 `β`에 인자 값 전제가 필요한지가 정확히 드러난다.

*App-Fun의 경우.* 두 번째 유도도 App-Fun이면 함수 자리의 두 걸음에 귀납가정을 쓴다. 같아진 함수 자리에 원래 인자를 놓으면 적용 전체도 같다. 두 번째 유도가 App-Arg이면 첫 유도에서 걸음을 밟은 함수가 값이어야 한다. β라면 함수가 람다이므로 역시 값이어야 한다. 둘 다 값에는 걸음이 없다는 사실에 어긋난다.

*App-Arg의 경우.* 상대도 App-Arg이면 두 인자 걸음에 귀납가정을 쓴다. 두 유도 모두 같은 함수 자리를 남긴다. 상대가 App-Fun이면 함수 자리가 값인 동시에 걸음을 밟아야 하고, β이면 인자가 값인 동시에 걸음을 밟아야 한다. β가 인자를 값으로 요구하는 것은 실행 순서를 정하는 조건이면서 두 규칙을 분리하는 조건이다.

*β의 경우.* 두 번째 규칙도 β이면 몸과 인자가 서로 같다. 양쪽 도착 항은 같은 치환 함수에 같은 입력을 준 결과다. App-Fun을 쓰려면 람다가 걸음을 밟아야 하고, App-Arg를 쓰려면 건네는 값이 걸음을 밟아야 한다. 둘 다 해당하는 걸음은 없다. 이로써 도착 항은 많아야 하나임을 보였다. 도착 항의 존재를 요구하는 정리는 아니다. Lean 증명은 `Demo/Ch02.lean`의 `Simple.step_deterministic`이다.

```lean
example (h : Step t u) (k : Step t w) : u = w :=
  step_deterministic h k
```

:::disclosure
Lean 4 형식화 · `Simple.step_deterministic`

동반 모듈 `DTBook.Demo.Ch02`가 공유 걸음 관계 `Simple.Step`에 대한 `valueCannotStep`과 `step_deterministic`을 증명한다. [전체 증명 보기](lean/Ch02.html#step_deterministic).
:::

# 2.8 포획과 경계
%%%
tag := "ch02-v2-s8"
number := false
%%%

가장 간단한 열린 예에서도 범위가 바뀌는 순간을 볼 수 있다. 끼워 넣기 전 호출 자리에서 $`z`는 $`\#0`이다. $`y` 아래로 들어간 뒤에는 $`\#1`이 된다. $`y`는 그와 별개로 $`\#0`을 쓴다. 두 참조가 정말 구별되는지 닫힌 계산으로 확인해 보자. 안쪽 매개변수에는 거짓을, 바깥 입력에는 참을 준다. 두 치환을 몸에 직접 적용할 수 있다. 먼저 안쪽 매개변수를 없애면 바깥 범위에 놓이는 항이 남는다.

```lean
example : inst (Tm.var 1) (Tm.lit false) = Tm.var 0 := rfl

example :
    inst (inst (Tm.var 1) (Tm.lit false)) (Tm.lit true) =
      Tm.lit true := rfl

example :
    inst (inst (Tm.var 0) (Tm.lit false)) (Tm.lit true) =
      Tm.lit false := rfl
```

위 계산은 안쪽 자리를 지운 뒤 남은 범위를 닫는다. 올바른 경우, 첫 치환은 바깥 변수를 1번에서 0번으로 옮기고 둘째 치환은 그 자리에 참을 넣는다. 포획된 경우에는 첫 치환에서 이미 거짓이 들어간다. 둘째 치환이 바꿀 변수는 없다. 마지막 리터럴을 보면 몸이 어느 입력을 지켰는지 알 수 있다.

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

치환을 합성하는 법칙도 있다. 앞 치환이 내놓는 항마다 뒤 치환을 적용해 두 치환을 합성한다. 이 합성은 결합 법칙을 만족한다. 전체 법칙을 증명하려면 각 바인더에서 합성과 올리기의 관계를 따져야 하므로 이 장의 범위를 넘는다. 밀어 올리기와 치환을 더 계산해 보려면 Pierce의 §6.2를 읽어 보자. 자유 변수에는 이름을 남기고 묶인 변수에만 인덱스를 쓰는 표현은 Arthur Charguéraud의 [“The Locally Nameless Representation” §§2–3](https://www.chargueraud.org/research/2009/ln/main.pdf)에서 다룬다. 표현마다 범위를 기록하는 방법은 다르지만, 어느 쪽이든 항이 바인더를 지나 갈 때 원래 가리키던 변수를 어떻게 지킬지 정해야 한다.

*표 2.1 · 이름 붙은 변수 대 de Bruijn 인덱스.*

:::table +header
*
  * 비교 축
  * 이름 붙은 구문 ($`\lambda x.\,t`)
  * de Bruijn 인덱스 ($`\#i`를 쓰는 $`\lambda.\,t`)
*
  * $`\alpha`-동치 처리
  * 상집합이나 부대조건 이름 변경 필요 ($`\lambda x.\,x =_\alpha \lambda y.\,y`)
  * 구문적 일치(`rfl`): 둘 다 동일하게 `Tm.lam (Tm.var 0)`로 표기됨
*
  * 변수 포획 회피
  * 대체 항에 자유롭게 나타나지 않는 ‘새 이름’을 골라야 함
  * `lift σ` 내부의 결정적 산술 이동 `ren Nat.succ`로 해결됨
*
  * 문맥의 약화
  * 항 표기는 그대로 남음 ($`\Gamma \vdash t : A \implies B,\Gamma \vdash t : A`)
  * 자유 인덱스를 한 칸 이동함 (`HasType (B :: Γ) (ren Nat.succ t) A`)
*
  * 기계화 검증 비용
  * 모든 바인더 규칙과 귀납 증명에 신선도(freshness) 전제가 따라붙음
  * 전역 구조적 재귀 함수 `ren`/`sub`와 깔끔한 문맥 사상 `RenOK`/`SubOK`로 완결됨
:::

::::proofExercise
*칠판 연습 2.1 (값 호출에서 두 값 전제가 모두 필요한 이유).* `App-Arg`는 그대로 둔 채 `Step.beta`에서 `Value v` 전제만 빼어 임의의 $`a`에 대해 $`(\lambda x.\,b)\ a \to_v b[a/x]`를 허용했다고 가정하자. 한 걸음 만에 구문적으로 서로 다른 두 항으로 갈라지는 닫힌 정타입 $`\mathsf{Bool}` 항을 하나 제시하고 각 걸음에 쓰인 규칙을 확인하라.

:::disclosure
증명 개요

$`m = \mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`라 두고 $`t = (\lambda x.\,x)\ m`을 택한다. $`\lambda x.\,x : \mathsf{Bool} \to \mathsf{Bool}`과 $`m : \mathsf{Bool}`이 모두 닫힌 정타입 항이므로 $`\vdash t : \mathsf{Bool}`이다.

* `App-Arg`에 의해($`\lambda x.\,x`가 `Value`이고 `If-False`로 $`m \to_v \mathsf{true}`이므로), $`t \to_v (\lambda x.\,x)\ \mathsf{true}`다.
* `Value a` 전제를 뺀 무제한 $`\beta`에 의해, $`t \to_v x[m/x] = m`이다.

$`(\lambda x.\,x)\ \mathsf{true} \neq m`이므로 `App-Arg`와 무제한 $`\beta`가 겹치는 자리에서 곧바로 결정성이 깨진다.
:::
::::

# 2.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch02-v2-s9"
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
  * 인자 `x`와 결과 식 `e`로 Lean 함수를 만든다.
  * 2.6
*
  * `simp`, `simp [f]`, `simp only [f]`, `@[simp]`, `·`
  * 기본 규칙으로 단순화하거나 규칙을 더하거나 고른다. 등식을 등록하거나 목표 하나에 집중할 수도 있다.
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

바인딩과 실행 순서, 단순 타입은 Benjamin C. Pierce의 _Types and Programming Languages_ [§§5.1, 5.3, 6.1–6.3, 9.1–9.3](https://www.cis.upenn.edu/~bcpierce/tapl/)을 따른다. 여기서는 동시 치환을 쓰고 항에는 매개변수의 타입을 적지 않는다. 타입 유도 트리와 한 걸음 실행을 제시하는 방식은 _The Hitchhiker's Guide to Logical Verification_ [§1.3, 6–7쪽](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=16)과 [§9.5, 137–138쪽](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=147)을 참고했다.
