-- English SHA-256: a13c6561d77bb36fcb7d84b96bc0be3c037a9baeca4ade0d9cee258c83c224c7
-- Terminology SHA-256: 9c6b17fec0af5231fbb049fa5b3b0842f8d07f23f220386a56c430aba5335f15
import VersoManual
import DTBook.Disclosure
import DTBook.Translations.Ch05
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch07
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "동일성과 수송" =>
%%%
tag := "ch07"
file := "chapter-07"
number := false
%%%

:::chapterGuide
*이 장에서.* 동일성 타입, 반사성, 수송을 정의하고, 네 가지 같음을 구분하며, 수송이 반사성을 따라 계산되는 이유를 살핀다.

*선수 지식.* 4–6장(변환, 의존 함수, 의존 쌍).

*이어지는 내용.* 8장에서는 2부의 선언적 규칙을 양방향 타입 검사기로 바꾼다.
:::

*Lean 4* · [DTBook.Lang.Dep](lean/Dep.html) (동일성과 수송 규칙) · [DTBook.Demo.Ch07](lean/Ch07.html) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [동일성 타입](glossary/index.html#term-identity-type)
  * $`\mathrm{Id}_A(a,b)`
  * 두 끝점 $`a`와 $`b`가 $`A`의 같은 원소라는 일급 증거들의 타입
  * [§7.2](chapter-07/index.html#ch07-v2-s2)
*
  * [수송](glossary/index.html#term-transport)
  * `E.transport`
  * 증거 $`h : \mathrm{Id}_A(a,b)`를 따라 $`P[a/x]`의 값을 $`P[b/x]`로 옮기는 제거 연산
  * [§7.3](chapter-07/index.html#ch07-v2-s3)
*
  * [모티브](glossary/index.html#term-motive)
  * $`x.P`
  * 출발점 $`a`에서 도착점 $`b`로 바뀔 자리를 표시하는 끝점 색인 타입 가족
  * [§7.3](chapter-07/index.html#ch07-v2-s3)
*
  * [변환](glossary/index.html#term-conversion)
  * `Conv.transportRefl`
  * `transport[P] (refl a) r`를 다시 `r`로 접어 주는 계산 등식
  * [§7.3](chapter-07/index.html#ch07-v2-s3)
:::

같은 모드를 다른 이름으로 적은 패킷을 만들 수 있을까? 두 이름을 계산만으로 잇지 못해도 받는 쪽은 두 이름이 같은 모드를 가리킨다는 증거를 받을 수 있다. 그 증거를 따라 응답을 수송해 새 태그로 패킷을 만든다.

# 7.1 같은 모드, 다른 이름
%%%
tag := "ch07-v2-s1"
number := false
%%%

받는 쪽에 동일성 증거가 있어도 계산만으로 두 이름이 같아지지 않을 수 있다.

판독기의 응답 타입은 $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})`이다. 6장에서는 모드와 응답을 $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`에 함께 담았다. 예를 들어 $`\langle b,\mathsf{read}\ b\rangle`에는 모드 $`b`의 응답이 들어 있다. 저장한 응답 $`r:T(b)`가 있을 때 태그를 $`c`로 바꾸면 둘째 성분은 $`T(c)` 타입이어야 한다. 태그가 $`\mathsf{false}`일 때는 받는 쪽에서 응답에 $`\mathsf{true}`를 적용할 수 있다. 그래서 이 경우에는 응답 자리에 함수가 필요하다.

$`b`와 $`c`를 서로 다른 $`\mathsf{Bool}` 변수로 두자. $`T`를 펼치면 조건식 두 개가 나온다. 참 가지와 거짓 가지는 각각 같지만 조건이 변수라 어느 가지도 고르지 못한다. Cong-If로 두 조건식을 비교하려면 조건 사이의 변환부터 얻어야 한다. 이 문맥에서 응답을 옮기려면 두 모드가 같다는 증거가 필요하다. 증거에 타입을 주면 함수에 어떤 두 모드를 잇는지 명시하고, 호출할 때 그 증거를 인자로 넘길 수 있다.

# 7.2 동일성 타입과 반사성
%%%
tag := "ch07-v2-s2"
number := false
%%%

$`\mathrm{Id}_A(a,b)`는 ‘$`a`와 $`b`가 $`A`의 원소로서 같다는 증거들의 타입’으로 읽는다. 아래 첨자는 공통 타입이고 두 인자는 끝점이다. 공통 타입이 분명하면 아래 첨자를 생략한다. 예를 들어 두 리터럴로 $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`를 만들 때는 같다는 증거가 필요 없다. 끝점에 리터럴과 함수를 놓고 공통 타입을 $`\mathsf{Bool}`로 적으려면 우선 함수에 불 타입을 줄 수 있어야 한다.

$`\mathsf{refl}\ a`는 ‘$`a`에서의 반사성’으로 읽는다. 두 끝점은 같은 타입 전제에서 얻는다. 열린 문맥에 $`b:\mathsf{Bool}`이 있으면 $`\mathsf{refl}\ b:\mathrm{Id}_{\mathsf{Bool}}(b,b)`이다. 이때 $`b`를 계산할 필요는 없다. 표기가 다른 끝점이 $`b`와 변환되는 경우에는 먼저 반사성을 도입한다. 그런 다음 동일성 타입에 합동을 적용한다. Conv를 쓰려면 도착 타입도 적형인지 확인한다.

*정의 7.1 (동일성과 반사성).* $`A:\mathsf{U}_i`이고 $`a,b:A`이면 $`\mathrm{Id}_A(a,b):\mathsf{U}_i`이다. $`a:A`이면 $`\mathsf{refl}\ a:\mathrm{Id}_A(a,a)`이다. 적형 문맥 $`\Gamma`에서 타입 규칙을 쓰면 다음과 같다.

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i \qquad \Gamma\vdash a:A \qquad \Gamma\vdash b:A}{\Gamma\vdash \mathrm{Id}_A(a,b):\mathsf{U}_i}\ \textsf{Id-Form}`

$$`\dfrac{\Gamma\vdash a:A}{\Gamma\vdash\mathsf{refl}\ a:\mathrm{Id}_A(a,a)}\ \textsf{Id-Refl}`

Id-Form의 결론에 나온 우주는 두 끝점의 공통 타입이 속하는 우주다. 불 값에 대한 동일성 타입은 $`\mathsf{U}_0`에 속한다. $`\mathsf{U}_0` 자체를 공통 타입으로 삼으면 그 동일성 타입은 $`\mathsf{U}_1`에 속한다. 반사성 항에는 공통 타입을 주석으로 적지 않는다. 인자를 분류한 전제에서 공통 타입을 얻는다.

문맥 $`b,c:\mathsf{Bool},h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`에서 Var로 $`h`의 타입을 읽는다. 이 가정으로 $`b`와 $`c` 사이에 새 변환식이 생기지는 않는다. $`T(b)\equiv T(c)`를 가정하지 않고 패킷을 만들려면 프로그램 안에서 $`h`를 쓰는 연산이 필요하다.

# 7.3 수송과 그 계산
%%%
tag := "ch07-v2-s3"
number := false
%%%

$`P(x)`는 $`x`에서 약속한 타입이다. $`a`에서 약속을 지키는 응답이 있고 $`a`와 $`b`가 같다는 증거가 있다고 하자. 그 응답으로 $`b`에서의 약속을 지키는 것이 *수송*이다. 항은 $`\mathsf{transport}[P]\ h\ r`로 쓴다. $`h`의 타입에서 출발점 $`a`와 도착점 $`b`를 그 순서로 읽는다. 판독기에서는 $`P(x)=T(x)`이다. 끝점을 넣을 자리 $`x`는 가족 안에서만 묶인다. 증거와 응답은 원래 문맥에 둔다.

입력선 $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`부터 보자. 정의 4.2의 If-False로 $`m\equiv\mathsf{true}`가 된다. 아래 두 동일성 타입에는 첫째 끝점에 합동을 적용한다. $`m`과 $`\mathsf{true}`는 모두 $`\mathsf{Bool}` 타입이므로 Id-Form으로 도착 타입이 $`\mathsf{U}_0`에 속함을 보인다. 이 증거를 $`h_m`이라고 하자. 항은 $`\mathsf{refl}\ \mathsf{true}`이고 타입은 유도 트리의 결론에 나온다.

$$`\dfrac{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\quad \mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\equiv\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})\quad\vdash\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true}):\mathsf{U}_0}{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})}\ \textsf{Conv}`

정리 5.3으로 $`\mathsf{read}\ m:T(m)`을 얻는다. 가족 $`T`에 불 값을 넣으면 $`\mathsf{U}_0`에 속하는 타입이 나온다. 이 예에서는 $`T(m)`의 응답을 $`T(\mathsf{true})`로 수송한다. 수송 항에 증거를 풀어 써서 어떻게 계산되는지 보자.

$$`\mathsf{transport}[T]\ (\mathsf{refl}\ \mathsf{true})\ (\mathsf{read}\ m)
  \ \equiv\ \mathsf{read}\ m.`

Transport-Refl로 원래 응답식을 되찾는다. 이 식을 실행하면 $`\mathsf{true}`가 나온다. 이 예에서는 모드 $`m`의 변환으로 이미 $`T(m)\equiv T(\mathsf{true})`를 얻으므로 Conv만 써도 응답의 타입을 바꿀 수 있다. 여기서는 수송의 계산을 보려고 수송을 썼다. 7.4절에서는 열린 모드 $`b`와 $`c`가 같다는 증거를 받아 패킷의 응답을 옮긴다.

*정의 7.2 (수송).* $`\Gamma,x{:}A\vdash P:\mathsf{U}_j`이고, $`h:\mathrm{Id}_A(a,b)`와 $`r:P(a)`가 있으면 $`\mathsf{transport}[P]\ h\ r:P(b)`이다. 계산식은 $`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r`이다. 원시 제거 규칙은 가족을 따라가는 수송까지다.

$$`\dfrac{\Gamma,x{:}A\vdash P:\mathsf{U}_j \qquad
        \Gamma\vdash h:\mathrm{Id}_A(a,b) \qquad \Gamma\vdash r:P[a/x]}
       {\Gamma\vdash\mathsf{transport}[P]\ h\ r:P[b/x]}\ \textsf{Transport}`

$$`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r
      \qquad\textsf{Transport-Refl (conversion)}`

전제를 왼쪽부터 읽자. (1) 새 변수 $`x:A`를 넣은 문맥에서 가족의 몸이 타입이다. (2) $`A`의 원소 $`a`와 $`b`가 같다는 증거가 있다. (3) $`x` 자리에 $`a`를 넣은 타입의 항이 있다. 결과 타입은 그 자리에 $`b`를 넣어 얻는다. 거꾸로 가족을 고르고 싶다면 도착 타입 $`P[b/x]`에서 바꿀 $`b`만 표시한다. 표시한 자리만 새 변수에 묶는다. 표시하지 않아 자유롭게 남은 $`b`는 출발 타입과 도착 타입에서 모두 $`b`다. 같은 증거라도 가족을 고르는 방식에 따라 바꾸는 자리가 달라진다.

두 대입 모두 변수 포획을 피한다. $`x`가 곱의 바인더 아래에 나오면 5장에서처럼 치환을 올린다. 가족의 타입 유도와 끝점 $`a`의 유도에 보조정리 5.4를 적용한다. 그러면 $`P[a/x]`가 $`\mathsf{U}_j`에 속한다. $`b`의 유도를 넣으면 $`P[b/x]`도 같은 우주에 속한다. 5장의 불 제거자에서 모티브를 쓸 때처럼, $`j`는 가족을 분류해서 얻는다. $`A`의 우주 층과는 별개다.

수송의 계산식은 Transport-Refl 하나다. 인자를 쓰지 않는 상수 가족에서도 이 식을 쓴다. 변환에서는 다른 생성자 안에서도 쓸 수 있고, 응답이 아직 값이 아니어도 쓸 수 있다. 값 호출 실행 $`\to_v`에는 별도의 규칙이 있다. $`\operatorname{Val}(t)`는 ‘$`t`가 값이다’로 읽는다. 반사성 증거 $`\mathsf{refl}\ a`는 $`a`가 값이면 값이다. 인자가 한 걸음 가면 그 걸음을 반사성 항 안에서도 밟는다. 수송은 증거를 먼저 계산하고, 그다음에 응답을 계산한다.

$$`\dfrac{a\to_v a'}{\mathsf{refl}\ a\to_v\mathsf{refl}\ a'}\ \textsf{Refl-Arg}
\qquad
\dfrac{\operatorname{Val}(a)}{\operatorname{Val}(\mathsf{refl}\ a)}\ \textsf{Refl-Val}`

$$`\dfrac{h\to_v h'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h'\ r}\ \textsf{Transport-Proof}`

$$`\dfrac{\operatorname{Val}(h)\qquad r\to_v r'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h\ r'}\ \textsf{Transport-Arg}`

$$`\dfrac{\operatorname{Val}(a)\qquad\operatorname{Val}(r)}{\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\to_v r}\ \textsf{Transport-Refl (execution)}`

동일성 타입은 값이다. 실행에서는 수송의 가족 안으로 들어가지 않는다. 변환에는 동일성 타입, 반사성의 인자, 수송의 세 성분마다 합동 규칙이 있다. 앞에서 $`h_m`에 타입을 줄 때도 합동으로 출발점만 바꿨다. $`\mathsf{read}\ m`을 수송하는 예에서는 증거가 이미 값이다. 호출의 세 걸음을 Transport-Arg로 하나씩 올린다. 첫 걸음은 $`m`의 If-False를 App-Arg로 올린 것이다. 이어서 β와 Case-True가 적용된다. 응답이 값 $`\mathsf{true}`가 되면 Transport-Refl로 돌려준다. 변환식에는 값 전제가 없으므로 응답을 계산하기 전에도 수송을 지울 수 있다.

:::annotatedFormula
동일성 증거를 따라가는 수송 규칙의 구조 해부

$$`\dfrac{\overbrace{\Gamma, x{:}A \vdash P : \mathsf{U}_j}^{\text{1. endpoint motive}} \qquad \overbrace{\Gamma \vdash h : \mathrm{Id}_A(a,b)}^{\text{2. path evidence}} \qquad \overbrace{\Gamma \vdash r : P[a/x]}^{\text{3. source value}}}{\Gamma \vdash \mathsf{transport}[P]\ h\ r : \underbrace{P[b/x]}_{\text{4. destination type}}}\;\textsf{Transport}`

* *1. 끝점 모티브:* $`a`에서 $`b`로 옮길 때 정확히 어느 자리를 바꿀지 표시하는 슬롯 $`x : A`를 $`P` 안에 묶는다.
* *2. 경로 증거:* $`a \not\equiv b`인 열린 가정일 수도 있는 대상 언어의 증거 항 $`h : \mathrm{Id}_A(a,b)`를 공급한다.
* *3 & 4. 출발-도착 강제 변환:* $`r : P[a/x]`(`inst P a`)를 $`P[b/x]`(`inst P b`)로 옮기며, $`h`가 `refl a`로 계산되면 `Transport-Refl`이 수송을 $`r`로 접는다.
:::

:::figureDiagram "ch07-id-transport"
열린 모드 `b`와 `c`를 정의적 변환 `≡`만으로 이을 수 없을 때, `transport[T] h r`가 `h : Id_Bool(b, c)`를 가로질러 `r : T(b)`를 `T(c)`로 옮기고 `refl`에서 곧바로 접힌다.
:::

*흔한 함정: 끝점이 두 번 나타날 때 잘못된 모티브 슬롯을 고르거나 de Bruijn 이동을 잊는 실수.* $`h : \mathrm{Id}_A(a, b)`에서 대칭성 $`\mathrm{Id}_A(b, a)`를 유도하기 위해 $`\mathsf{refl}\ a : \mathrm{Id}_A(a, a)`를 출발점으로 삼을 때처럼 한 타입 안에 끝점 $`a`가 두 번 나타나면, 비타입 등식 직관(“$`a`를 $`b`로 바꿔라”)에 가려져 있던 $`\Gamma, x{:}A` 안의 네 가지 서로 다른 후보 모티브가 갈라진다.

* *어느 자리도 추상화하지 않음($`P_1(x) = \mathrm{Id}_A(a, a)`):* 출발 타입 $`P_1[a/x] = \mathrm{Id}_A(a, a)`는 $`\mathsf{refl}\ a`를 받아들이지만, 도착 타입 $`P_1[b/x] = \mathrm{Id}_A(a, a)`는 어느 끝점도 옮기지 못한다.
* *두 자리를 모두 추상화함($`P_2(x) = \mathrm{Id}_A(x, x)`):* 출발 타입 $`P_2[a/x] = \mathrm{Id}_A(a, a)`는 $`\mathsf{refl}\ a`를 받아들이지만, 도착 타입 $`P_2[b/x] = \mathrm{Id}_A(b, b)`는 두 끝점을 한꺼번에 지나쳐 버린다.
* *오른쪽 자리만 추상화함($`P_3(x) = \mathrm{Id}_A(a, x)`):* 출발 타입 $`P_3[a/x] = \mathrm{Id}_A(a, a)`는 $`\mathsf{refl}\ a`를 받아들이고, 도착 타입 $`P_3[b/x] = \mathrm{Id}_A(a, b)`는 $`h` 자신의 타입을 되풀이할 뿐이다.
* *왼쪽 자리만 추상화함($`P_4(x) = \mathrm{Id}_A(x, a)`):* 출발 타입 $`P_4[a/x] = \mathrm{Id}_A(a, a)`는 $`\mathsf{refl}\ a`를 받아들이면서 도착 타입 $`P_4[b/x] = \mathrm{Id}_A(b, a)`가 등식의 방향을 뒤집는다!

de Bruijn 구문에서 `A :: Γ` 안에 $`P_4`를 형성할 때는 두 번째 함정이 더 붙는다. `#0`이 모티브 바인더 $`x`를 가리키므로, `Γ`에서 가져온 바탕 타입 `A`와 고정된 오른쪽 끝점 `a`는 모두 바인더 너머로 밀어 올려 `.id (ren Nat.succ A) (.var 0) (ren Nat.succ a)`로 적어야 한다. 만약 `Γ`에서 `a`가 `.var 0`인데 `ren Nat.succ`을 잊고 `.id (ren Nat.succ A) (.var 0) (.var 0)`로 적으면 변수 포획 때문에 $`P_4`가 소리 없이 $`P_2`로 바뀌어 $`\mathrm{Id}_A(b, a)` 대신 $`\mathrm{Id}_A(b, b)`가 나온다.

# 7.4 손 유도: 응답 옮기기
%%%
tag := "ch07-v2-s4"
number := false
%%%

*정리 7.3 (응답 옮기기).* 문맥 $`b,c:\mathsf{Bool},\ h:\mathrm{Id}_{\mathsf{Bool}}(b,c),\ r:T(b)`에서 $`\langle c,\mathsf{transport}[T]\ h\ r\rangle:\mathsf{Packet}`이다.

*증명 전략.* 레벨 $`0`에서 `Packet`을 형성한 뒤, 가족 $`x.T(x)`와 가정 $`h : \mathrm{Id}_{\mathsf{Bool}}(b,c)`에 `Transport`를 적용해 저장된 응답을 $`T(b)`에서 $`T(c)`로 옮김으로써 새 태그 $`c`에서의 `Σ-Intro` 셋째 전제를 맞춘다.

가정을 오래된 것부터 적은 이 문맥을 $`\Gamma`로 쓰자. 유도 트리의 뿌리에는 6장의 $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`를 놓는다. 정의 6.1로 이 타입이 $`\mathsf{U}_0`에 속함을 보이려면 $`\mathsf{Bool}:\mathsf{U}_0`과 $`\Gamma,b:\mathsf{Bool}\vdash T(b):\mathsf{U}_0`을 유도한다. $`T(b)`의 조건은 불 타입이고 두 가지는 모두 $`\mathsf{U}_0`에 속한다. 그래서 쌍 타입의 우주 층은 $`\max(0,0)=0`이다. 가족에 묶인 $`b`는 문맥의 출발 모드와 이름만 같은 다른 변수다.

정의 6.1의 Σ-Intro를 적용하자. Var로 태그 $`c`가 $`\mathsf{Bool}` 타입임을 확인했으니, 둘째 성분은 $`T(c)` 타입이어야 한다. Transport에는 앞에서 유도한 가족, 증거 $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`, 저장한 응답 $`r:T(b)`를 넣는다. 응답은 가족에 출발점 $`b`를 넣은 타입에 속한다. 수송의 결론은 가족에 도착점 $`c`를 넣은 타입이며, 바로 Σ-Intro의 둘째 성분에 필요한 타입이다. $`r`를 직접 넣으려면 $`T(b)\equiv T(c)`를 유도해야 한다. 서로 다른 열린 모드에서는 7.1절의 계산만으로 그 유도를 얻을 수 없다. 변환 경로가 아예 없다고 증명하려면 합류성이 필요하다. 이 책에서는 그 증명을 다루지 않는다(5.10절).

$$`\dfrac{\Gamma\vdash\mathsf{Packet}:\mathsf{U}_0\qquad\Gamma\vdash c:\mathsf{Bool}\qquad
   \dfrac{\Gamma,x{:}\mathsf{Bool}\vdash T(x):\mathsf{U}_0\quad
          \Gamma\vdash h:\mathrm{Id}_{\mathsf{Bool}}(b,c)\quad\Gamma\vdash r:T(b)}
         {\Gamma\vdash\mathsf{transport}[T]\ h\ r:T(c)}\ \textsf{Transport}}
 {\Gamma\vdash\langle c,\mathsf{transport}[T]\ h\ r\rangle:\mathsf{Packet}}\ \Sigma\textsf{-Intro}`

$`c=b`이고 $`h=\mathsf{refl}\ b`이면 Transport-Refl로 둘째 성분을 $`r`로 바꾼다. 첫째 성분에는 반사적 변환을 쓴다. 두 성분의 변환을 쌍의 합동으로 묶으면 $`\langle b,\mathsf{transport}[T]\ (\mathsf{refl}\ b)\ r\rangle\equiv\langle b,r\rangle`이다. $`b`가 변수일 때도 성립한다. 반면 서로 다른 열린 변수와 증거 가정을 쓰면 둘째 성분의 타입 유도는 Transport에서 끝난다. 반사성 생성자가 드러나야 계산식을 쓸 수 있지만, 타입을 주는 데는 증거의 타입만 있으면 된다.

왜 Id-Refl의 두 끝점에 같은 $`a`를 써야 할까? $`a:A`와 $`b:A`에서 $`\mathsf{refl}\ a:\mathrm{Id}_A(a,b)`를 얻는 규칙을 덧붙여 보자. 원래의 타입 규칙과 실행 규칙도 계속 쓴다. 형성에서 끝점 둘의 공통 타입을 확인하는 것과 그 둘을 잇는 증거를 도입하는 것을 혼동하면 이런 규칙을 쓰기 쉽다.

*덧붙인 규칙의 경우.* 출발점은 $`\mathsf{true}`, 도착점은 $`\mathsf{false}`로 두자. 두 리터럴의 타입이 맞으므로 새 규칙으로 $`\mathsf{refl}\ \mathsf{true}`에 $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`라는 타입을 준다. 출발점의 응답 $`\mathsf{true}`는 $`\mathsf{Bool}`에서 $`T(\mathsf{true})`로 타입을 변환해 쓴다. 이 전제들을 Transport에 넣으면 $`T(\mathsf{false})`의 항을 얻는다. 그 타입을 $`\mathsf{Bool}\to\mathsf{Bool}`로 변환하면 항을 함수 자리에 놓을 수 있다. Π-Elim으로 인자 $`\mathsf{true}`를 적용하면 타입은 $`\mathsf{Bool}`이다.

*실행의 경우.* 증거와 응답이 모두 값이므로 적용의 함수 자리에서 Transport-Refl이 한 걸음 간다. 출발점에서 정당한 응답이었던 $`\mathsf{true}`가 이제 함수 자리에 놓인다.

$$`(\mathsf{transport}[T]\ (\mathsf{refl}\ \mathsf{true})\ \mathsf{true})\ \mathsf{true}
    \ \to_v\ \mathsf{true}\ \mathsf{true}.`

*마지막 적용의 경우.* App-Fun이나 App-Arg를 쓰려면 리터럴이 한 걸음 가야 한다. β를 쓰려면 함수 자리에 람다가 있어야 한다. 이 적용은 어느 실행 규칙도 쓸 수 없고 값도 아니다. 새 규칙을 더하면 이렇게 닫힌 항에 타입을 줬는데도 한 걸음 뒤 막힌 항이 된다. 패킷에서도 같은 일이 생긴다. 질의 모드의 태그 $`\mathsf{false}` 아래에 즉시 응답 $`\mathsf{true}`를 담을 수 있게 된다. 받는 쪽은 그 응답에 $`\mathsf{true}`를 적용한다.

동반 파일에서 규칙을 덧붙인 판단 `Dep.BadRefl.HasBadRefl`를 정의했다. `Has`의 생성자를 따라가는 매장(embedding)으로 기존 유도를 모두 새 판단으로 옮긴다. 변수와 리터럴에는 같은 이름의 규칙을 쓴다. 하위 유도가 있으면 먼저 옮긴 다음 원래 규칙을 다시 적용한다. 변환 전제가 있으면 그대로 가져온다. 반사성에서도 원래 도입 규칙을 쓴다. 서로 다른 끝점을 잇는 증거를 만드는 반례에서만 새 규칙을 쓴다. 막힌 항의 역전에는 공유 모듈의 `Step`과 `Value`를 쓴다.

# 7.5 Lean 부호화와 Lean의 Eq
%%%
tag := "ch07-v2-s5"
number := false
%%%

증거의 타입, 증거, 증거를 쓰는 연산은 문법에서 각각 `.id A a b`, `.refl a`, `.transport P h r`로 적는다. 셋 다 `Dep.E` 타입의 트리다. `a`의 타입을 유도하기 전에도 `.refl a` 트리를 만들 수 있다. 그 트리에 `Has.refl`로 타입을 주려면 `a`의 타입 유도가 필요하다.

```lean
namespace Dep

example (hA : Has Γ A (.univ i))
    (ha : Has Γ a A) (hb : Has Γ b A) :
    Has Γ (.id A a b) (.univ i) :=
  .id hA ha hb

example (ha : Has Γ a A) : Has Γ (.refl a) (.id A a a) :=
  .refl ha

example (family : Has (A :: Γ) P (.univ j))
    (hh : Has Γ h (.id A a b)) (hr : Has Γ r (inst P a)) :
    Has Γ (.transport P h r) (inst P b) :=
  .transport family hh hr
```

가족의 판단에만 `A :: Γ`를 쓴다. 두 인스턴스는 5장의 대입 함수 `inst`로 얻는다. Lean은 `inst (T (.var 0)) b`를 `T b`로 계산한다. 조건 자리에 `b`를 대입하고 닫힌 두 가지는 그대로 두기 때문이다. 그래서 응답 전제를 `Has Γ r (T b)`로 줄여 쓸 수 있다.

변환에는 `Conv.transportRefl`을 쓴다. 실행에서는 증거 쪽 걸음을 `Step.transportProof`로, 응답 쪽 걸음을 `Step.transportArg`로 올린다. `Step.transportRefl`로 응답을 돌려준다. 반사성 항의 인자가 한 걸음 가면 `Step.reflArg`로 전체 항의 걸음을 얻는다. 인자가 값이면 `Value.refl`로 반사성 항도 값임을 확인한다. 같은 트리에 적용해도 변환 생성자와 실행 생성자의 결론은 서로 다른 판단이다.

```lean
example : Conv (.transport P (.refl a) r) r :=
  .transportRefl

example (ha : Value a) (hr : Value r) :
    Step (.transport P (.refl a) r) r :=
  .transportRefl ha hr
```

원시 제거자로 수송을 택했다. 결과 타입은 도착 모드만 알면 정해진다. 같은 두 끝점을 잇는 증거를 여러 가지로 주어도 약속한 타입은 같다. 결과 타입에 증거 자체를 쓸 수 있는 제거자는 7.8절에서 본다.

정리 7.3의 항은 `moveReply c h r`이다. 타입 규칙의 전제에서 증거의 타입을 보면 출발 모드를 알 수 있다. 가족은 자기 바인더를 `#0`에 묶는다. 태그, 증거, 응답은 둘레 문맥에서 쓰던 인덱스를 그대로 쓴다.

```lean
def moveReply (c h r : E) : E :=
  .pair c (.transport (T (.var 0)) h r)

theorem moveReply_typed (hc : Has Γ c .bool)
    (hh : Has Γ h (.id .bool b c)) (hr : Has Γ r (T b)) :
    Has Γ (moveReply c h r) Packet := by
  have family : Has (.bool :: Γ) (T (.var 0)) (.univ 0) :=
    T_typed (.var .here)
  have moved : Has Γ (.transport (T (.var 0)) h r) (T c) :=
    .transport family hh hr
  exact .pair Packet_typed hc moved

example : Conv (moveReply b (.refl b) r) (.pair b r) :=
  .pair .refl .transportRefl
```

이 정리는 변수 네 개의 위치를 고정할 필요 없이 태그, 증거, 응답의 유도를 받아 쓴다. 본문의 문맥을 코드에 그대로 옮길 때는 최근 선언부터 적자. 응답을 추가하기 직전에 출발 모드 $`b` 앞에는 다른 모드와 증거가 있다. 그래서 응답의 저장 타입은 `T (.var 2)`다. 증거를 추가하기 직전에는 모드가 둘뿐이므로 증거의 저장 타입은 `.id .bool (.var 1) (.var 0)`이다. 조회에서 선언 하나를 지날 때마다 저장 타입의 인덱스를 올린다. 네 선언을 모두 넣은 뒤 `c`의 인덱스는 2, `h`의 인덱스는 1이다. 증거의 끝점 인덱스는 3과 2이며, `r`의 인덱스는 0이고 타입은 `T (.var 3)`이다.

```lean
example :
    Has [T (.var 2), .id .bool (.var 1) (.var 0),
      .bool, .bool]
      (moveReply (.var 2) (.var 1) (.var 0)) Packet :=
  moveReply_typed (.var (.there (.there .here)))
    (.var (.there .here)) (.var .here)
```

열린 문맥에서 증명한 정리에 닫힌 계산을 넣어 보자. 태그에는 `.lit true`를 넣는다. 증거 `.refl (.lit true)`에는 `m`에서 `.lit true`로 가는 타입을 준다. 아래 `Has.conv`에서 첫째 전제는 반사성으로 얻는다. 둘째 전제는 `m_conv`를 거꾸로 써서 동일성 타입의 합동으로, 셋째 전제는 Id-Form으로 채운다. 응답의 타입은 정리 5.3을 옮긴 `readerAt`으로 얻는다.

```lean -keep
example :
    Has [] (moveReply (.lit true) (.refl (.lit true))
      (.app read m)) Packet := by
  have hm : Has [] (.refl (.lit true))
      (.id .bool m (.lit true)) :=
    .conv (.refl .lit) (.id .refl (.symm m_conv) .refl)
      (.id .bool m_typed .lit)
  exact moveReply_typed .lit hm (readerAt m_typed)

example :
    Steps (.transport (T (.var 0)) (.refl (.lit true))
      (.app read m)) (.lit true) :=
  .head
    (.transportArg (.refl .lit) (.appArg .lam .iteFalse))
    (.head (.transportArg (.refl .lit) (.beta .lit))
      (.head (.transportArg (.refl .lit) .elimTrue)
        (.head (.transportRefl .lit .lit) .refl)))
```

If-False를 안에 둔 App-Arg, β, Case-True를 차례로 Transport-Arg로 올린다. 네 번째 걸음은 Transport-Refl이다. 타입은 계산하기 전의 호출에 `readerAt m_typed`를 써서 유도한다.

7.4절에서 규칙을 덧붙인 판단도 같은 방식으로 따라가 보자. 가족, 출발점의 응답, 도착점의 화살표 타입에는 `ofHas`를 쓴다. 이 전제들은 올바른 유도에서 가져오고 증거에만 추가 규칙을 쓴다. 아래 계산은 공유 모듈의 `Step`으로 나타낸다.

```lean
namespace BadRefl

example :
    HasBadRefl []
      (.app (.transport (T (.var 0)) (.refl (.lit true))
        (.lit true)) (.lit true)) .bool := by
  have hh : HasBadRefl [] (.refl (.lit true))
      (.id .bool (.lit true) (.lit false)) :=
    .reflDifferent .lit .lit
  have hr : Has [] (.lit true) (T (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have hf : HasBadRefl [] (.transport (T (.var 0))
      (.refl (.lit true)) (.lit true)) (arr .bool .bool) :=
    .conv (.transport (ofHas (T_typed (.var .here)))
      hh (ofHas hr)) T_false (ofHas arr_bool_typed)
  exact .app (B := .bool) hf .lit

example :
    Step (.app (.transport (T (.var 0)) (.refl (.lit true))
      (.lit true)) (.lit true))
      (.app (.lit true) (.lit true)) :=
  .appFun (.transportRefl .lit .lit)

end BadRefl
end Dep
```

:::disclosure
Lean 4 형식화 · `Dep.BadRefl.ofHas`

동반 모듈 `DTBook.Demo.Ch07`가 서로 다른 끝점을 허용하는 비건전한 반사성 규칙을 `HasBadRefl`로 격리하고, `ofHas`로 적법한 `Has` 유도를 매장한 뒤 결과 항이 막힌 상태에 이름까지 증명한다. [전체 증명 보기](lean/Ch07.html#ofHas).
:::

Lean에도 자체 등식이 있다. Lean의 항 `a b : α`에서 `Eq a b`는 명제이며 `a = b`로도 쓴다. 생성자 `Eq.refl a`는 `a = a`를 증명한다. 등식이 목표일 때 `rfl`을 쓰면 Lean은 반사성 증명을 넣고, 정의적 같음으로 그 증명이 목표에 맞는지 확인한다. 앞 장에서 계산 목표를 닫을 때 이 방식으로 `rfl`을 썼다. 서로 다른 변수에 대한 목표 `b = c`에는 가정 `h : b = c`를 명시적으로 증명으로 내놓을 수 있다. 그 가정이 문맥에 있다는 이유만으로 Lean의 계산에서 두 변수가 같아지지는 않는다.

Lean의 등식으로 수송 정리를 써 보자. 첫 정리는 술어 `P a`의 증명을 옮긴다. 뒤의 세 정의는 가족의 값이 어느 sort에 속하든 쓸 수 있으므로 데이터도 옮긴다. `cases h`에서 남는 경우는 `Eq.refl` 하나다. 이때 도착점 자리에 출발점이 들어가 `pa`의 타입이 새 목표와 일치한다. Lean은 `Eq`의 제거자로 이 경우 분석을 얻는다.

```lean
namespace LeanSide

theorem transport {α : Type} (P : α → Prop) {a b : α}
    (h : a = b) (pa : P a) : P b := by
  cases h
  exact pa

def transportByTerm {α : Sort u} (P : α → Sort v) {a b : α}
    (h : a = b) (r : P a) : P b :=
  h ▸ r

def transportByRec {α : Sort u} (P : α → Sort v) {a b : α}
    (h : a = b) (r : P a) : P b :=
  Eq.rec (motive := fun x _ => P x) r h

def transportByCast {α : Sort u} (P : α → Sort v) {a b : α}
    (h : a = b) (r : P a) : P b := by
  have e : P a = P b := by rw [h]
  exact cast e r
```

`h ▸ r`에서 Lean은 기대 타입과 `r`의 타입을 보고 가족을 정한다. 다른 자리를 고르거나 가족을 정하지 못하면 `Eq.rec`에 모티브를 직접 준다. `a`를 고정하면 모티브의 인자는 나머지 끝점 `x`와 `a = x`의 증거다. 이 예에서는 끝점만 쓰므로 `fun x _ => P x`로 적는다. 반사성일 때의 항 `r`을 넣으면 `h`에서의 결과 타입은 `P b`다. 세 번째 정의는 `a = b`를 이용해 증명한 타입의 등식 `P a = P b`를 `cast`에 넘긴다. `h : a = b`를 `cast`에 바로 넘기면 타입이 맞지 않는다. 수송에는 두 타입의 등식이 필요한데, `h`는 `α`의 원소끼리의 등식이다.

`rw`도 목표를 바꿀 때 수송을 쓴다. 목표가 `P b`일 때 `rw [← h]`로 거꾸로 다시 쓰면 새 목표는 `P a`다. 그 자리를 `r`로 채운다. 원래 목표 `P b`를 마치려면 전술이 이 항을 다시 수송한다. 화살표는 *목표가 바뀌는 방향*이고 항은 그 반대 방향으로 옮긴다. `simp`로도 같은 등식을 써서 다시 쓸 수 있다. 아래 `Eq.mpr` 예는 원래 목표로 돌아가는 수송을 직접 쓴 것이다. 단순화 뒤의 `Eq.mpr e r`는 `e`의 두 타입을 먼저 보면 읽을 수 있다. `e : P b = P a`이면 `r : P a`는 오른쪽 타입에서 왼쪽 타입으로 간다. 표시된 `e`에는 합동이나 추이의 증명이 들어갈 수 있다.

```lean
example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b := by
  rw [← h]
  exact r

example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b := by
  simp only [← h]
  exact r

example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b :=
  Eq.mpr (show P b = P a by rw [h]) r
```

등식의 한 끝점이 지역 변수이면 `subst`로 목표와 그 변수에 의존하는 가정에서 변수를 바꾼다. 이 예에서 `subst b`는 `h : a = b`를 써서 응답과 목표를 같은 `P`의 인스턴스에 맞춘다. `h : f a = f b`의 두 끝점은 모두 적용식이므로 이 등식으로 `a`나 `b`를 없앨 수 없다. 일치하는 적용식을 `rw`로 바꾸거나 모티브를 직접 준다. 없앨 변수가 반대쪽 끝점에 다시 나오면 안 된다. 가령 `b = f b`로는 오른쪽에도 나오는 `b`를 없앨 수 없다.

```lean
example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b := by
  subst b
  exact r

example {α : Type} (P : α → Type) (f : α → α) {a b : α}
    (h : f a = f b) (r : P (f a)) : P (f b) :=
  transportByTerm P h r
```

Lean의 등식 증거를 뒤집을 때는 `Eq.symm h`를, 두 등식을 이을 때는 `Eq.trans h k`를 쓴다. `h : a = b`와 `k : b = c`를 차례대로 주면 `a = c`를 얻는다. 둘째 등식이 `c`에서 `b`로 향하면 먼저 뒤집는다. 과제에서는 동일성 타입을 가족으로 골라 대상 언어에서도 대칭과 추이를 유도한다.

```lean
example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P b) : P a :=
  transportByTerm P (Eq.symm h) r

example {α : Type} (P : α → Type) {a b c : α}
    (h : a = b) (k : b = c) (r : P a) : P c :=
  transportByTerm P (Eq.trans h k) r

end LeanSide
```

5장에서 Lean 자체의 함수로 만든 판독기에는 `P` 자리에 `LeanSide.T`를 넣는다. 다음 예에서는 응답을 먼저 수송한 뒤 Lean의 의존 쌍을 만든다. 이 쌍은 `moveReply`로 만드는 쌍에 해당한다. 새 모드와 둘째 성분의 타입이 맞는지는 이 예에서 Lean이 직접 확인한다.

```lean -keep
example (b c : Bool) (h : b = c) (r : LeanSide.T b) :
    (c : Bool) × LeanSide.T c :=
  ⟨c, LeanSide.transportByTerm LeanSide.T h r⟩
```

# 7.6 네 가지 같음
%%%
tag := "ch07-v2-s6"
number := false
%%%

4.8절에서는 Lean의 계산, 구문 트리의 Lean 등식, 대상 언어의 변환을 구별했다. 여기에 대상 프로그램이 쓰는 동일성 증거를 더한다. 각각 누가 무엇을 확인하는지 살펴보자.

:::table +header
*
  * 같음
  * 예
  * 확인하는 주체
*
  * Lean의 정의적 같음
  * `inst (T (E.var 0)) m = T m`. `rfl`로 증명한다.
  * Lean은 반사성 증명을 검사하면서 왼쪽의 대입을 계산한다.
*
  * 대상 구문 트리의 Lean 등식
  * `T (E.lit true) ≠ E.bool`. `decide`로 증명한다.
  * Lean의 결정 절차로 두 구문 트리를 비교해 등식을 반증한다.
*
  * 대상 언어의 변환
  * $`m\equiv\mathsf{true}`
  * 대상 언어의 변환 규칙으로 확인한다. 부호화에서는 Lean이 `Dep.Conv`의 증명을 검사한다.
*
  * 대상 언어의 동일성 증거
  * $`\mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})`
  * 대상 언어의 타입 규칙으로 증거 항을 분류한다. 부호화에서는 Lean이 이 항의 `Dep.Has` 유도를 확인한다.
:::

처음 두 예는 4.8절에서 가져왔다. 첫째 예의 대입은 Lean이 계산한다. 둘째 예에서 리터럴을 넣은 응답 타입은 `E.ite` 트리이고, `E.bool`과는 생성자가 다르다. Lean 등식이 거짓임을 `decide`로 확인한다. 대상 언어에서는 둘을 If-True로 변환할 수 있다. 그 증명이 `T_true`다. 입력선 `m`도 조건식 트리다. 대상 언어의 If-False로 리터럴과 연결한다.

```lean
namespace Dep

example : inst (T (E.var 0)) m = T m := rfl

example : T (E.lit true) ≠ E.bool := by decide

end Dep

example : Dep.Conv Dep.m (.lit true) :=
  .iteFalse

example :
    Dep.Has [] (.refl (.lit true))
      (.id .bool Dep.m (.lit true)) :=
  .conv (.refl .lit) (.id .refl (.symm Dep.m_conv) .refl)
    (.id .bool Dep.m_typed .lit)
```

마지막 예에서 증거는 트리 `.refl (.lit true)`다. 이 항에 타입을 주는 Lean 증명은 `Has.conv`로 만든다. 두 동일성 *타입*의 변환은 `Dep.m_conv`에 대칭과 합동을 적용해 얻는다. 그 변환을 이용해 타입을 유도해도 반사성 트리의 자식은 늘어나지 않는다. 수송을 실행할 때 프로그램이 보는 것은 인자로 받은 증거 항이다. 증거가 변수 $`h`라면 `Has` 유도는 변수 규칙으로 끝날 수 있다. 그렇게 증거의 타입을 얻어도 같은 방법으로 패킷의 타입을 유도할 수 있다.

# 7.7 경계 사례와 한계
%%%
tag := "ch07-v2-s7"
number := false
%%%

2부에서는 응답을 만들고 저장한 뒤 꺼내 쓰는 과정을 따라왔다. 정리 5.3에서는 $`\mathsf{read}\ q`를 호출해 $`T(q)` 타입의 응답을 얻었다. 정리 6.3의 $`\mathsf{consume}`은 $`\mathsf{Packet}`을 받아 태그에 따라 응답을 쓰고 $`\mathsf{Bool}`을 돌려준다. 정리 7.3에서는 다른 이름의 태그를 받아도 동일성 증거로 새 패킷의 타입을 유도했다. 매번 사람이 규칙을 고르고 바인더 아래에 가족을 적고 변환 전제를 채웠다. 3부에서는 프로그램이 유도를 찾는다. 수송을 검사할 때 프로그램은 증거의 타입에서 두 끝점을 먼저 읽는다. 출발 타입으로 응답을 검사한 뒤 도착 타입을 내놓는다.

*변수로 주어진 증거.* $`b,c:\mathsf{Bool}`을 열린 채로 두고 $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`를 가정하자. 변수 $`h`는 중립적이라 한 걸음도 가지 않는다. $`r:T(b)`가 있으면 $`\mathsf{transport}[T]\ h\ r`에 타입을 줄 수 있다. 다만 수송을 실행하려면 증거에 걸음이 있거나 증거가 값 또는 반사성이어야 한다. 변수는 세 경우에 모두 해당하지 않는다. 이 예는 열린 항이다. 1부에서 증명한 진행 정리는 그 부의 더 단순한 언어에서 닫힌 항을 다룬다. 실제 항을 대입하면 적용할 실행 규칙이 달라질 수 있다. $`h:\mathrm{Id}_{\mathsf{Bool}}(b,b)`처럼 양 끝점이 같아도 계산식은 증거 자리에 반사성 항이 와야 쓸 수 있다.

*두 번 옮기기.* $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`와 $`k:\mathrm{Id}_{\mathsf{Bool}}(c,d)`로 응답을 $`d`에 옮기는 항은 $`\mathsf{transport}[T]\ k\ (\mathsf{transport}[T]\ h\ r)`이다. 안쪽에서 얻은 타입 $`T(c)`가 바깥쪽의 출발 타입이다. $`k`를 먼저 쓰려면 응답이 처음부터 $`T(c)` 타입이어야 한다. 두 증거가 모두 $`\mathsf{refl}\ b`이면 변환에서는 어느 쪽 수송부터 지워도 $`r`에 이른다. 실행은 바깥의 증거부터 계산하고 안쪽 수송으로 들어간다. 안쪽 응답이 값이 된 뒤에야 바깥 수송이 그 값을 돌려준다. 바깥 증거가 중립적이면 안쪽 수송을 실행할 수 없다.

*두 리터럴.* Id-Form으로 $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`를 만들 수 있다. 두 리터럴을 끝점으로 잇는 증거를 반사성으로 직접 도입할 수는 없다. [10.5절](chapter-10/index.html#ch10-v2-s5)에서는 빈 타입을 들여와 이 동일성 타입의 증거에서 빈 타입의 항을 유도한다. 닫힌 원소가 없음을 언어 밖에서 보이려면 적용, 변환, 수송을 포함한 모든 닫힌 유도를 다루는 별도의 메타정리가 필요하다. 이 장에서는 그 정리를 증명하지 않는다. Lean은 등식 제거를 써서 자기 불 타입의 생성자 둘을 구별한다. 그 논증은 Lean의 등식에 관한 것이다.

연습 시트에서 열린 모드로 돌아간다. 연습 7.3과 7.4에서는 반사성 증거를 수송하고 새 태그로 패킷을 다시 구성한다. 과제 7.5와 7.6에서는 대칭성과 추이성을 대상 언어의 항으로 만든다. 과제 7.7에서는 끝점과 증거를 열린 채로 두고, 두 번 옮긴 응답과 합성한 증거로 한 번 옮긴 응답 각각에 타입을 붙인다.

# 7.8 더 나아가기(선택): 경로 귀납 J
%%%
tag := "ch07-v2-s8"
number := false
%%%

동일성의 일반 제거자는 흔히 $`J`라고 부른다. 이 제거자의 결과 타입에는 동일성 증거도 나타날 수 있다. 출발점 $`a:A`를 고정하고 $`x:A`와 $`p:\mathrm{Id}_A(a,x)`를 받는 가족 $`C(x,p)`를 두자. 출발점을 고정한 경로 귀납은 각 $`b:A`와 $`h:\mathrm{Id}_A(a,b)`에서 $`C(b,h)`의 항을 만들려면 $`s:C(a,\mathsf{refl}\ a)` 하나를 주면 된다고 말한다. 제거자가 얻는 항은 반사성의 경우에 $`s`로 계산된다. $`h`를 정해진 출발점과 도착점을 잇는 경로로 읽는 데서 *경로 귀납*이라는 이름이 나왔다. 출발점만 고정한 경로 귀납에서는 도착점과 그곳에 이르는 경로가 함께 바뀐다. 양 끝점을 고정하면 두 끝점이 일치할 때만 반사성의 경우를 적형으로 쓸 수 있다.

일반 제거자로 수송을 얻으려면 $`C(x,p)=P(x)`로 두어 $`p`를 사용하지 않으면 된다. 그러면 시작 항은 $`r:P(a)`이고 일반 결론의 타입은 $`P(b)`이다. 이 책의 대상 규칙에서 모티브의 인자는 $`x` 하나다. 예를 들어 $`C(x,p)=\mathrm{Id}_{\mathrm{Id}_A(a,x)}(p,p)`라 쓰면 일반 모티브에는 무엇이 더 들어갈 수 있는지가 보인다. 바깥 동일성 타입의 끝점에 증거 항이 들어가 있다. 이 예의 결론은 직접 반사성으로도 증명된다. 여기서는 일반 모티브의 모양을 보여 주기 위해 이 예를 들었으며, 두 규칙의 표현력을 가르는 정리를 주장하지 않는다.

출발점 $`a : A`를 고정한 명시적 추론 규칙으로 적으면, 시작점 고정 경로 귀납은 변하는 끝점 $`x : A`와 두 끝점을 잇는 증거 $`p : \mathrm{Id}_A(a, x)`라는 *두* 동시 바인더 아래에서 모티브 $`C`에 타입을 주고 $`\mathsf{refl}\ a`에서 계산된다.

$$`\dfrac{\Gamma\vdash a:A \quad \Gamma,x{:}A,p{:}\mathrm{Id}_A(a,x)\vdash C:\mathsf{U}_j \quad \Gamma\vdash s:C[a/x,\mathsf{refl}\ a/p] \quad \Gamma\vdash b:A \quad \Gamma\vdash h:\mathrm{Id}_A(a,b)}{\Gamma\vdash\mathsf{J}[x\,p.\,C]\ s\ b\ h:C[b/x,h/p]}\ \textsf{Id-J} \qquad \mathsf{J}[x\,p.\,C]\ s\ a\ (\mathsf{refl}\ a)\equiv s`

*목표가 `h` 자체를 언급할 때 1-바인더 `transport`가 막히는 이유.* 모티브 $`y.\,\mathrm{Id}_A(a, y)`로 $`h : \mathrm{Id}_A(a, b)`를 따라 $`\mathsf{refl}\ a`를 수송하면 $`h` 자신이 나온다는 명제, 곧 $`\mathrm{Id}_{\mathrm{Id}_A(a,b)}(\mathsf{transport}[y.\,\mathrm{Id}_A(a,y)]\ h\ (\mathsf{refl}\ a),\, h)`를 언어 내부에서 증명하려 한다고 하자. 왜 이 목표 타입을 $`h`에 대한 `Transport`에 곧바로 넣을 수 없을까? `Transport`의 모티브 $`P(x)`는 $`h : \mathrm{Id}_A(a, b)`를 $`\Gamma`에 고정한 채 끝점 $`x : A` 하나만 묶는다. 바깥 동일성 타입의 바탕 타입을 $`\mathrm{Id}_A(a, x)`로 바꾸기 위해 $`b`를 $`x`로 추상화하면, 고정된 오른쪽 끝점 항 $`h`는 $`\mathrm{Id}_A(a, x)`가 아니라 여전히 $`\mathrm{Id}_A(a, b)` 타입이므로 `Id-Form`이 $`P(x)`를 거부한다! 시작점 고정 경로 귀납 `Id-J`는 $`C(x, p) = \mathrm{Id}_{\mathrm{Id}_A(a,x)}(\mathsf{transport}[y.\,\mathrm{Id}_A(a,y)]\ p\ (\mathsf{refl}\ a),\, p)`에서 $`b`를 $`x : A`로, $`h`를 $`p : \mathrm{Id}_A(a, x)`로 *함께* 추상화하여 이 유도를 뚫는다. $`x = a`이고 $`p = \mathsf{refl}\ a`일 때 `Transport-Refl`이 왼쪽 끝점을 $`\mathsf{refl}\ a`로 변환하므로 기저 항 $`s = \mathsf{refl}\ (\mathsf{refl}\ a)`가 증명을 닫는다. 쌍대적인 이유로 `Id-J`(및 Lean의 `cases h` / `Eq.rec`)는 $`h : \mathrm{Id}_A(a, b)`의 변하는 끝점 $`b`가 구체적인 생성자나 함수 호출이 아니라 자유 변수이기를 요구한다. $`h : \mathrm{Id}_{\mathsf{Bool}}(\mathsf{not}\ c, \mathsf{true})`처럼 끝점이 생성자로 고정되어 있을 때는 제거에 앞서 먼저 $`\mathsf{true}`를 새 변수 $`y`와 보조 등식으로 일반화한다.

```lean -keep
namespace PathInductionDemo

theorem transport_refl_eq {α : Type} {a b : α} (h : a = b) :
    Eq.rec (motive := fun x _ => a = x) rfl h = h := by
  cases h
  rfl

theorem elim_concrete_endpoint (c : Bool)
    (h : (!c) = true) : c = false := by
  generalize hy : true = y at h
  cases h
  cases c <;> cases hy
  rfl

end PathInductionDemo
```

Lean의 `Eq`는 `Prop`에 속한다. Lean에서는 증명 무관성에 따라 같은 명제의 증명들을 정의적으로 같게 본다. 대상 언어에는 동일성 증거를 그렇게 비교하는 변환 규칙이 없다. 같은 동일성 타입의 두 원소가 다시 명제적으로 같은지를 묻는 원리가 동일성 증명의 유일성, 즉 UIP다. 일반 제거자와 그 계산 규칙, 그리고 그 제거자를 더한 체계의 무모순성은 이 책의 범위를 넘는다. 경로 귀납의 두 형태와 수송 유도는 [_Homotopy Type Theory_ §1.12와 보조정리 2.3.1](https://homotopytypetheory.org/book/)을 보라. UIP는 [Mimram의 _Program = Proof_ §9.1.6 ‘Uniqueness of identity proofs’](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=438)에서 더 읽을 수 있다.

*표 7.2 (정의적 변환 vs 수송 vs 시작점 고정 경로 귀납).*

:::table +header
*
  * 메커니즘
  * 항 내부 증거
  * 열린 변수 $`b, c`
  * 모티브 의존 범위
*
  * 정의적 변환(`Has.conv`)
  * 암묵적(실행 구문 없음)
  * 계산으로 $`b \equiv c`가 아니면 실패
  * 없음(전체 타입 $`A \equiv B` 교체)
*
  * 수송(`E.transport P h r`)
  * 명시적 항 $`h : \mathrm{Id}_A(a,b)`
  * 가정 $`h` 아래에서 성립
  * 끝점에만 의존($`x{:}A \vdash P : \mathsf{U}_j`)
*
  * 시작점 고정 경로 귀납($`J`)
  * 명시적 항 $`h : \mathrm{Id}_A(a,b)`
  * 가정 $`h` 아래에서 성립
  * 끝점과 경로 모두에 의존($`x{:}A, p{:}\mathrm{Id}_A(a,x) \vdash C`)
:::

::::proofExercise
*칠판 연습 7.1 (`transport`만으로 대칭성 유도하기).* $`\Gamma \vdash A : \mathsf{U}_i`, $`\Gamma \vdash a : A`, $`\Gamma \vdash b : A`, $`\Gamma \vdash h : \mathrm{Id}_A(a,b)`가 주어졌을 때 `Transport`와 `Id-Refl`만으로 타입이 $`\mathrm{Id}_A(b,a)`인 대상 언어 항을 구성하고, $`b = a`이고 $`h = \mathsf{refl}\ a`일 때의 변환 동작을 확인하라.

:::disclosure
증명 개요

1. 확장된 문맥 $`\Gamma, x{:}A`에서 모티브를 $`P(x) = \mathrm{Id}_A(x, a)`로 고른다. 약화된 $`A`와 $`a`에 `Id-Form`을 쓰면 $`\Gamma, x{:}A \vdash \mathrm{Id}_A(x, a) : \mathsf{U}_i`를 얻는다.
2. 출발점 $`x = a`에서 필요한 기저 항의 타입은 $`P[a/x] = \mathrm{Id}_A(a, a)`이며, `Id-Refl`이 주는 `refl a`가 이를 채운다.
3. 모티브 $`x.\,\mathrm{Id}_A(x, a)`, 증거 $`h : \mathrm{Id}_A(a, b)`, 기저 항 `refl a`에 `Transport`를 적용하면 $`\mathsf{transport}[x.\,\mathrm{Id}_A(x,a)]\ h\ (\mathsf{refl}\ a) : \mathrm{Id}_A(b, a)`를 얻는다. $`h = \mathsf{refl}\ a`일 때는 `Transport-Refl`이 이를 곧바로 $`\mathsf{refl}\ a`로 변환한다.
:::
::::

# 7.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch07-v2-s9"
number := false
%%%

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `Eq a b`, `a = b`, `Eq.refl a`와 `rfl`
  * Lean의 등식 명제와 반사성 증명이다. Lean은 정의적 같음을 써서 이 증명이 목표에 맞는지 확인할 수 있다.
  * 7.5–7.6
*
  * `h ▸ r`와 `Eq.rec`
  * Lean 등식을 따라 수송한다. 재귀자를 호출할 때는 모티브를 직접 줄 수 있다.
  * 7.5
*
  * `cast e r`, `Eq.mpr e r`
  * 타입의 등식을 따라 항을 옮긴다. `cast`는 왼쪽에서 오른쪽으로, `Eq.mpr`는 오른쪽에서 왼쪽으로 옮긴다.
  * 7.5
*
  * `rw [h]`와 `rw [← h]`
  * 등식으로 다시 쓴다. 새 목표의 증명을 원래 목표로 수송한다.
  * 7.5
*
  * `subst b`
  * 문맥의 등식을 써서 끝점에 있는 변수를 대신한다. 그 변수를 없앨 수 있는 등식이 필요하다.
  * 7.5
*
  * `Eq.symm h`와 `Eq.trans h k`
  * 등식의 방향을 뒤집거나 가운데 끝점이 같은 두 등식을 잇는다.
  * 7.5
:::

이 장의 연습 시트, 과제 시트, 해답은 서로 다른 Lean 파일이다. 장 아래 패널에서 받을 수 있다.

동일성 타입과 수송은 _Homotopy Type Theory_의 [§1.12 ‘Identity types’와 §2.3 ‘Type families are fibrations’](https://homotopytypetheory.org/book/)를 참고했다.
