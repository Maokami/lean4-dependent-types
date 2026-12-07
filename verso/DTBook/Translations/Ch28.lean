-- English SHA-256: e4ec35628cf519d1e44dd33124bbd339aa3d1e2c3b7ee11323d88d4f53db393c
-- Terminology SHA-256: 6bd96f4407a9b152c64a553a60d72e86a1309db5c56aac65f1bab3ad6efa7bf4
import VersoManual
import DTBook.Translations.Ch26
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch28
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "동일성과 수송" =>
%%%
tag := "ch28"
file := "chapter-28"
number := false
%%%

# 7.1 같은 모드, 다른 이름
%%%
tag := "ch28-s1"
number := false
%%%

6장에서는 판독기의 응답 옆에 모드를 함께 저장했다. 패킷을 꺼내는 쪽에서는 모드를 보고 응답을 어떻게 쓸지 정할 수 있다. 그쪽에서 같은 모드를 다른 이름으로 부르고, 두 이름이 가리키는 모드가 같다는 증거를 받으면 어떨까? 변환이 계산으로 알아보는 같음이라면, 동일성 증거는 계산으로 알아낼 수 없는 같음을 프로그램 안에서 주고받는 값이다. 그 증거로 응답을 새 이름의 모드에 옮기고 해당 이름으로 패킷을 만든다. 동일성 타입과 수송은 _Homotopy Type Theory_의 [§1.12 ‘Identity types’와 §2.3 ‘Type families are fibrations’](https://homotopytypetheory.org/book/)를 참고했다.

판독기의 응답 타입은 $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})`이다. 패킷을 받는 쪽은 태그를 보고 응답에 어떤 연산을 해도 되는지 안다. 응답 $`r:T(b)`를 가지고 태그를 $`c`로 바꾸면 새 둘째 성분의 타입은 $`T(c)`로 검사한다. 태그는 $`c`인데 응답을 모드 $`b`에서만 쓸 수 있다면 의존 쌍이 보장하던 관계가 깨진다. 태그가 $`\mathsf{false}`일 때를 생각해 보자. 패킷을 받는 쪽은 응답에 $`\mathsf{true}`를 적용해도 된다. 그러려면 응답 자리에 함수가 있어야 한다.

$`b`와 $`c`를 모두 $`\mathsf{Bool}` 타입의 변수로 두자. $`T`를 펼치면 두 식은 각각 조건식이 된다. 두 조건식의 두 가지는 같지만, 어느 쪽도 조건을 계산해 가지를 고를 수 없다. 합동으로 두 조건식을 변환하려면 조건끼리 변환된다는 근거가 여전히 필요하다. 바로 여기서 두 모드가 같다는 가정이 쓰인다. 응답을 건네듯 이 가정을 함수에 넘기거나 다른 데이터와 함께 저장하고 싶다. 함수의 타입에는 그 증거가 어느 두 끝점을 잇는지도 적고 싶다. 그러려면 증거부터 타입을 주어야 한다.

# 7.2 동일성 타입과 반사성
%%%
tag := "ch28-s2"
number := false
%%%

$`\mathrm{Id}_A(a,b)`는 ‘$`a`와 $`b`가 $`A`의 원소로서 같다는 증거들의 타입’으로 읽는다. 아래 첨자는 공통 타입을, 두 인자는 끝점을 나타낸다. 공통 타입이 분명할 때는 아래 첨자를 생략하기도 한다. 동일성 타입을 만들려면 먼저 두 끝점의 타입을 확인한다. 두 불 리터럴로 형성 규칙을 써서 $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`라는 타입을 만들 수 있다. 형성 규칙은 이 타입의 원소를 요구하지 않는다. 그래서 증거가 없는 등식도 타입으로 표현할 수 있다. 리터럴과 함수를 한 동일성 타입에 넣고 공통 타입을 $`\mathsf{Bool}`로 적는 경우는 다르다. 함수를 불 타입으로 분류하는 전제를 채울 수 없기 때문이다.

도입 규칙으로 얻은 $`\mathsf{refl}\ a`는 ‘$`a`에서의 반사성’으로 읽는다. 이 항의 타입에서 두 끝점은 한 전제에서 가져온다. 열린 모드 $`b:\mathsf{Bool}`에서도 $`\mathsf{refl}\ b:\mathrm{Id}_{\mathsf{Bool}}(b,b)`를 얻는다. $`b`의 값을 미리 정할 필요는 없다. 닫힌 모드에도 같은 규칙을 쓴다. 한쪽 끝점의 표기가 달라도 $`b`와 변환된다면 우선 반사성을 도입하고, 그 결과의 동일성 타입을 변환하면 된다. 동일성 타입의 인자에 합동을 적용한다. 일반 변환 규칙을 쓰므로 도착 타입이 적형이라는 전제도 채워야 한다.

*정의 7.1 (동일성과 반사성).* $`A:\mathsf{U}_i`이고 $`a,b:A`이면 $`\mathrm{Id}_A(a,b):\mathsf{U}_i`이다. $`a:A`이면 $`\mathsf{refl}\ a:\mathrm{Id}_A(a,a)`이다. 적형 문맥 $`\Gamma`에서 타입 규칙을 쓰면 다음과 같다.

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i \qquad \Gamma\vdash a:A \qquad \Gamma\vdash b:A}{\Gamma\vdash \mathrm{Id}_A(a,b):\mathsf{U}_i}\ \textsf{Id-Form}`

$$`\dfrac{\Gamma\vdash a:A}{\Gamma\vdash\mathsf{refl}\ a:\mathrm{Id}_A(a,a)}\ \textsf{Id-Refl}`

Id-Form의 결론에 나온 우주는 두 끝점의 공통 타입이 속하는 우주다. 불 값에 대한 동일성 타입은 $`\mathsf{U}_0`에 속한다. $`\mathsf{U}_0` 자체를 공통 타입으로 삼으면 그 동일성 타입은 $`\mathsf{U}_1`에 속한다. 반사성 항에는 공통 타입을 주석으로 적지 않는다. 인자를 분류한 전제에서 공통 타입을 얻는다.

문맥 $`b,c:\mathsf{Bool},h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`에서 $`h`의 타입은 다른 변수와 마찬가지로 변수 규칙으로 얻는다. 이제 어떤 끝점을 잇는 증거인지 타입에 적었지만, 프로그램 안에서 그 증거를 쓸 연산은 아직 없다. $`h`를 가정에 넣어도 $`b`와 $`c` 사이에 변환식이 생기지는 않는다. $`T(b)\equiv T(c)`를 가정하지 않고 새 패킷을 만들려면 프로그램에 $`h`를 받아 쓰는 연산을 넣어야 한다.

# 7.3 수송과 그 계산
%%%
tag := "ch28-s3"
number := false
%%%

$`P(x)`를 $`x`에서 약속한 타입이라고 하자. 응답을 *수송한다*는 것은 $`b`에서 지켜야 할 약속을 $`a`에서 얻은 값과 $`a`와 $`b`가 같다는 증거로 지킨다는 뜻이다. 항은 $`\mathsf{transport}[P]\ h\ r`로 쓴다. 출발점 $`a`와 도착점 $`b`는 그 순서대로 $`h`의 타입에서 읽는다. 판독기에서 쓰는 가족은 $`P(x)=T(x)`이다. 수송 항에는 가족, 증거, 응답이 들어간다. 새 변수 $`x`를 묶는 곳은 가족뿐이다. 두 끝점을 각각 그 자리에 대입해 두 타입을 얻는다. 증거와 응답은 둘 다 원래 문맥의 항이다.

먼저 입력선 $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`를 보자. 정의 4.2의 조건식 계산으로 $`m\equiv\mathsf{true}`가 성립한다. 그러면 다음 유도에 나오는 두 동일성 타입의 첫째 끝점에 합동을 적용해 두 타입을 변환할 수 있다. $`m`과 $`\mathsf{true}`는 둘 다 $`\mathsf{Bool}` 타입이므로 Id-Form으로 도착 타입이 $`\mathsf{U}_0`에 속한다는 전제를 얻는다. 이렇게 타입을 정한 증거를 $`h_m`이라고 부르자.

$$`\dfrac{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\quad \mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\equiv\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})\quad\vdash\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true}):\mathsf{U}_0}{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})}\ \textsf{Conv}`

정리 5.3으로 $`\mathsf{read}\ m:T(m)`을 얻는다. 가족 $`T`는 불 값을 받아 $`\mathsf{U}_0`의 타입을 계산한다. 수송에 쓰는 두 인스턴스는 $`T(m)`과 $`T(\mathsf{true})`이고 결과는 뒤의 타입에 속한다. 계산해 보면 방금 덧붙인 수송이 사라진다.

$$`\mathsf{transport}[T]\ h_m\ (\mathsf{read}\ m)
  \ \equiv\ \mathsf{transport}[T]\ (\mathsf{refl}\ \mathsf{true})\ (\mathsf{read}\ m)
  \ \equiv\ \mathsf{read}\ m.`

$`h_m`을 펼치면 반사성 항이 드러난다. 수송은 원래 응답식을 돌려주고, 그 응답식은 결국 $`\mathsf{true}`로 계산된다. 변환은 양 끝점이 $`m`과 $`\mathsf{true}`인 타입을 증거에 붙이는 데 쓰였다. 프로그램은 그 증거를 수송에 넣어 도착 타입의 응답을 얻었다.

*정의 7.2 (수송).* $`\Gamma,x{:}A\vdash P:\mathsf{U}_j`이고, $`h:\mathrm{Id}_A(a,b)`와 $`r:P(a)`가 있으면 $`\mathsf{transport}[P]\ h\ r:P(b)`이다. 계산식은 $`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r`이다. 원시 제거 규칙은 가족을 따라가는 수송까지다.

$$`\dfrac{\Gamma,x{:}A\vdash P:\mathsf{U}_j \qquad
        \Gamma\vdash h:\mathrm{Id}_A(a,b) \qquad \Gamma\vdash r:P[a/x]}
       {\Gamma\vdash\mathsf{transport}[P]\ h\ r:P[b/x]}\ \textsf{Transport}`

$$`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r
      \qquad\textsf{Transport-Refl (conversion)}`

타입 규칙의 전제를 왼쪽부터 읽자. (1) 새 변수 $`x:A`를 허용한 문맥에서 가족의 몸이 타입이다. (2) $`A`의 두 원소가 같다는 증거가 있다. 출발점은 $`a`이고 도착점은 $`b`이다. (3) $`a`를 $`x` 자리에 넣었을 때 나오는 타입의 항이 있다. 결론의 타입은 같은 자리에 $`b`를 넣어서 얻는다. 목표에서 전제로 거슬러 올라갈 수도 있다. 도착 타입 $`P[b/x]`에서 바꾸려는 $`b`의 출현을 표시하고, 표시한 자리만 변수로 묶어 가족을 정한다. 가족 안에서 따로 자유롭게 남겨 둔 $`b`의 출현은 두 인스턴스에서 그대로 $`b`다. 이처럼 수송 규칙은 증거가 어떤 끝점을 잇는지와 그 증거를 어느 자리에 쓸지를 함께 정한다.

두 대입 모두 변수 포획을 피한다. 예를 들어 가족이 곱의 결과 타입에서 $`x`를 쓴다면, 5장의 적용에서처럼 곱의 바인더 아래로 들어갈 때 치환을 올린다. 가족의 유도에 보조정리 5.4를 적용해 보자. 다른 변수는 두고, $`x`만 타입이 맞는 인자로 바꾼다. $`a`를 넣어 $`P[a/x]`가 타입임을 얻고, $`b`를 넣어 $`P[b/x]`도 타입임을 얻는다. 둘 다 우주 $`\mathsf{U}_j`에 속한다. $`A`가 속한 우주가 $`j`의 높이를 제한하지 않는다. 5장 제거자의 모티브와 마찬가지로 가족의 타입 유도가 어느 우주인지 정한다.

수송의 계산식은 Transport-Refl 하나다. 인자를 쓰지 않는 상수 가족에서도 이 식을 쓴다. 변환에서는 다른 생성자 안에서도 쓸 수 있고, 응답이 아직 값이 아니어도 쓸 수 있다. 값 호출 실행 $`\to_v`에는 별도의 규칙이 있다. $`\operatorname{Val}(t)`는 ‘$`t`가 값이다’로 읽는다. 반사성 증거 $`\mathsf{refl}\ a`는 $`a`가 값이면 값이다. 인자가 한 걸음 가면 그 걸음을 반사성 항 안에서도 밟는다. 수송은 증거를 먼저 계산하고, 그다음에 응답을 계산한다.

$$`\dfrac{a\to_v a'}{\mathsf{refl}\ a\to_v\mathsf{refl}\ a'}\ \textsf{Refl-Arg}
\qquad
\dfrac{\operatorname{Val}(a)}{\operatorname{Val}(\mathsf{refl}\ a)}\ \textsf{Refl-Val}`

$$`\dfrac{h\to_v h'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h'\ r}\ \textsf{Transport-Proof}`

$$`\dfrac{\operatorname{Val}(h)\qquad r\to_v r'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h\ r'}\ \textsf{Transport-Arg}`

$$`\dfrac{\operatorname{Val}(a)\qquad\operatorname{Val}(r)}{\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\to_v r}\ \textsf{Transport-Refl (execution)}`

다른 타입 형성자와 마찬가지로 동일성 타입 자체는 실행에서 값이다. 실행은 수송의 가족 안으로 들어가지 않는다. 변환에는 동일성 타입, 반사성의 인자, 수송의 세 성분을 위한 합동 규칙이 있다. 가령 위의 $`h_m`을 만들 때처럼 동일성 타입의 출발점만 합동으로 바꿀 수 있다. 동일성 타입 자체를 실행해서는 그 걸음이 나오지 않는다. $`\mathsf{read}\ m`을 옮기는 예에서 증거는 이미 값이다. 따라서 $`m`이 바뀌는 App-Arg 걸음, 판독기의 β 걸음, 참 가지를 고르는 걸음을 차례로 Transport-Arg로 올린다. 마지막으로 응답이 $`\mathsf{true}`가 되었을 때 Transport-Refl을 적용한다. 앞의 변환식에는 값 전제가 없어서 처음부터 바깥 수송을 지울 수 있었다.

# 7.4 손 유도: 응답 옮기기
%%%
tag := "ch28-s4"
number := false
%%%

*정리 7.3 (응답 옮기기).* 문맥 $`b,c:\mathsf{Bool},\ h:\mathrm{Id}_{\mathsf{Bool}}(b,c),\ r:T(b)`에서 $`\langle c,\mathsf{transport}[T]\ h\ r\rangle:\mathsf{Packet}`이다.

오래된 가정부터 쓴 이 문맥을 $`\Gamma`로 줄여 쓰자. 뿌리에서 원하는 타입은 6장의 관통 예제 $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`이다. 정의 6.1로 이 타입을 $`\mathsf{U}_0`에 형성하려면 $`\mathsf{Bool}:\mathsf{U}_0`과 $`\Gamma,b:\mathsf{Bool}\vdash T(b):\mathsf{U}_0`이 필요하다. 둘째 전제에서 $`T(b)`의 조건은 불 타입이고 두 가지는 모두 $`\mathsf{U}_0`에 속한다. 따라서 쌍 타입의 우주 층은 $`\max(0,0)=0`이다. 여기서 가족 안에 묶인 $`b`는 문맥의 출발 모드와 이름이 같다. 가족 안에서는 새 바인더의 변수를 쓴다. 이 형성 유도에는 응답과 증거를 쓸 일이 없다.

정의 6.1의 도입 규칙을 보자. 새 태그가 $`\mathsf{Bool}` 타입이라는 판단은 변수 규칙으로 얻는다. 첫째 성분이 $`c`이므로 둘째 성분은 $`T(c)` 타입이어야 한다. 이 판단을 얻는 Transport의 세 전제는 방금 쓴 가족 유도, $`h`의 가정, $`r`의 가정이다. 세 번째 전제에서는 가족에 $`b`를 대입하고, 쌍 생성자에 넘길 결론에서는 $`c`를 대입한다. 둘째 자리에 $`r`를 그대로 넣으려면 $`T(b)\equiv T(c)`가 필요하다. 서로 다른 열린 모드에서는 이 변환을 얻지 못한다(7.1절).

$$`\dfrac{\Gamma\vdash\mathsf{Packet}:\mathsf{U}_0\qquad\Gamma\vdash c:\mathsf{Bool}\qquad
   \dfrac{\Gamma,x{:}\mathsf{Bool}\vdash T(x):\mathsf{U}_0\quad
          \Gamma\vdash h:\mathrm{Id}_{\mathsf{Bool}}(b,c)\quad\Gamma\vdash r:T(b)}
         {\Gamma\vdash\mathsf{transport}[T]\ h\ r:T(c)}\ \textsf{Transport}}
 {\Gamma\vdash\langle c,\mathsf{transport}[T]\ h\ r\rangle:\mathsf{Packet}}\ \Sigma\textsf{-Intro}`

같은 유도를 두 경우에 읽어 보자. $`c=b`이고 $`h=\mathsf{refl}\ b`이면 Transport-Refl로 둘째 성분을 $`r`로 바꿀 수 있다. 첫째 성분은 그대로다. 첫째 성분에는 반사적 변환을, 둘째 성분에는 방금 얻은 변환을 써서 쌍의 합동을 적용하면 $`\langle b,\mathsf{transport}[T]\ (\mathsf{refl}\ b)\ r\rangle\equiv\langle b,r\rangle`가 된다. $`b`가 변수여도 이 유도는 성립한다. 서로 다른 열린 변수와 가정에서 얻은 증거를 사용하면 둘째 성분의 타입 유도는 Transport에서 끝난다. 증거에 반사성 생성자가 드러나지 않으므로 계산식을 적용할 수 없어도 약속한 타입의 항은 얻는다.

Id-Refl에서 왜 같은 $`a`를 두 끝점에 쓰는지 보려면 타입 판단에 규칙 하나를 덧붙여 보자. $`a:A`와 $`b:A`를 전제로 $`\mathsf{refl}\ a:\mathrm{Id}_A(a,b)`를 결론으로 내는 규칙이다. 원래 타입 규칙과 실행 규칙은 모두 둔다. 형성 전제와 도입 전제를 혼동하면 이런 규칙을 쓰기 쉽다. 형성에서는 두 끝점이 공통 타입을 갖는지만 확인한다.

*덧붙인 규칙의 경우.* 출발점으로 $`\mathsf{true}`를, 도착점으로 $`\mathsf{false}`를 택하자. 두 리터럴 전제가 성립해서 덧붙인 규칙은 항 $`\mathsf{refl}\ \mathsf{true}`에 $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`라는 타입을 준다. 한편 출발점의 응답 $`\mathsf{true}`는 그 타입 $`\mathsf{Bool}`을 $`T(\mathsf{true})`로 변환해 쓸 수 있다. 이 전제들을 Transport에 넣으면 결과의 타입은 $`T(\mathsf{false})`이고, 이를 $`\mathsf{Bool}\to\mathsf{Bool}`로 변환할 수 있다. 이제 Π-Elim으로 그 결과를 함수 자리에 놓아 인자 $`\mathsf{true}`를 적용하면 타입 $`\mathsf{Bool}`을 얻는다.

*실행의 경우.* 증거와 응답이 모두 값이므로 적용의 함수 자리에서 Transport-Refl이 한 걸음 간다. 출발점에서 정당한 응답이었던 $`\mathsf{true}`가 이제 함수 자리에 놓인다.

$$`(\mathsf{transport}[T]\ (\mathsf{refl}\ \mathsf{true})\ \mathsf{true})\ \mathsf{true}
    \ \to_v\ \mathsf{true}\ \mathsf{true}.`

*마지막 적용의 경우.* App-Fun을 쓰려면 함수가 한 걸음 가야 하지만 리터럴에는 걸음이 없다. App-Arg를 쓰려면 인자가 한 걸음 가야 하지만 인자도 리터럴이다. β 규칙은 함수 자리에 람다가 있어야 한다. 적용을 실행하는 규칙은 이 셋뿐이며, 적용을 값으로 만드는 규칙도 없다. 따라서 덧붙인 타입 판단으로는 타입이 있는 닫힌 프로그램이 한 걸음 뒤 막힌 항이 될 수 있다. 패킷을 만들 때 같은 실수를 하면 즉시 응답을 질의 모드의 태그 아래 담게 된다. 이 반례에서는 판독기에 쓰던 가족의 두 가지를 그대로 두고 잘못 도입한 증거를 한 번 제거했다.

동반 파일은 규칙을 덧붙인 판단 `Dep.BadRefl.HasBadRefl`를 정의하고, 기존 유도를 모두 그 판단으로 옮길 수 있음을 증명한다. 증명은 `Has`의 생성자를 따라간다. 변수와 리터럴에는 원래와 같은 규칙을 쓴다. 하위 유도가 있는 경우에는 하위 유도부터 새 판단으로 옮긴 뒤 같은 규칙을 다시 적용한다. 변환 전제가 있으면 그대로 쓴다. 반사성에서도 원래 도입 규칙을 쓸 수 있다. 새 규칙이 필요한 곳은 반례에서 서로 다른 두 끝점을 잇는 증거를 만드는 자리뿐이다. 막힌 항의 역전 증명은 원래 언어의 `Step`과 `Value`에서 한다. 잘못된 규칙을 더한 곳은 타입 판단이므로 두 판단은 그대로다.

# 7.5 Lean 부호화와 Lean의 Eq
%%%
tag := "ch28-s5"
number := false
%%%

7.2절과 7.3절에서 증거의 타입, 증거 자체, 증거를 쓰는 항을 따로 적었다. 공유 문법은 셋에 각각 다른 생성자 `.id A a b`, `.refl a`, `.transport P h r`를 준다. Lean에서 다루는 구문 트리의 타입은 `Dep.E`다. 가령 `a`의 타입을 유도할 수 없어도 `.refl a`라는 트리는 만들 수 있다. 이 트리를 적형인 반사성 항으로 다루려면 `Has.refl`로 유도를 만들어야 한다. 그때 `a`의 타입 유도가 필요하다. 다음은 세 규칙에 대응하는 생성자의 적용이다.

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

변환에는 `Conv.transportRefl`을 쓴다. 실행에서 `Step.transportProof`는 증거의 걸음을 올리고, `Step.transportArg`는 응답의 걸음을 올리며, `Step.transportRefl`은 응답을 돌려준다. `Step.reflArg`는 반사성 항의 인자에서 걸음을 옮겨 오고, `Value.refl`은 계산이 끝난 반사성 항이 값임을 보여 준다. 이처럼 같은 트리에 적용해도 변환 생성자와 실행 생성자가 증명하는 판단은 서로 다르다.

```lean
example : Conv (.transport P (.refl a) r) r :=
  .transportRefl

example (ha : Value a) (hr : Value r) :
    Step (.transport P (.refl a) r) r :=
  .transportRefl ha hr
```

응답의 타입은 모드만으로 정해지므로 수송을 원시 제거자로 택했다. 도착점이 정해지면 출발점과 도착점을 잇는 증거를 무엇으로 받든 약속하는 결과 타입은 같다. 결과 타입에 증거 자체가 나타나는 제거자도 만들 수 있다. 그 규칙이 무엇을 더 표현하는지는 7.8절에서 본다. 여기서는 손 유도에 실제로 쓴 정보가 세 전제에 들어 있다.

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

일반 진술은 변수 네 개의 위치를 고정하는 대신 태그, 증거, 응답의 유도를 받는다. 정리의 문맥 그대로 읽어 보려면 가장 최근 선언부터 적는다. 응답의 저장 타입은 `T (.var 2)`다. 응답을 추가하기 직전에 모드 $`b` 앞에 증거와 다른 모드가 있기 때문이다. 증거를 추가하기 직전에는 모드 둘만 있으므로 증거의 저장 타입은 `.id .bool (.var 1) (.var 0)`이다. 문맥을 조회할 때에는 선언 하나를 지나갈 때마다 저장 타입을 올린다. 따라서 네 선언을 다 넣고 나면 `c`의 인덱스는 2이다. `h`의 인덱스는 1이고 그 두 끝점의 인덱스는 3과 2이다. `r`의 인덱스는 0이고 타입은 `T (.var 3)`이다.

```lean
example :
    Has [T (.var 2), .id .bool (.var 1) (.var 0),
      .bool, .bool]
      (moveReply (.var 2) (.var 1) (.var 0)) Packet :=
  moveReply_typed (.var (.there (.there .here)))
    (.var (.there .here)) (.var .here)
```

열린 문맥에서 증명한 정리에 닫힌 계산의 인자를 넣어 보자. 태그는 `.lit true`이고, 증거 `.refl (.lit true)`에는 `m`에서 `.lit true`로 가는 타입을 준다. 다음 증명에서 `Has.conv`의 첫째 전제는 반사성으로 얻는다. 둘째 전제는 `m_conv`를 거꾸로 써서 동일성 타입의 합동으로 얻고, 셋째 전제는 Id-Form으로 얻는다. 응답의 타입은 정리 5.3을 나타내는 `readerAt`으로 얻는다.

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

실행의 네 걸음은 호출 안쪽의 App-Arg, β, Case-True, Transport-Refl이다. 타입 유도는 계산하기 전의 호출에 `readerAt m_typed`를 쓴다.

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

`h ▸ r`에서 Lean은 기대 타입과 `r`의 타입을 보고 어느 가족을 따라 대입할지 정한다. 바꾸려던 자리와 다른 자리를 고르거나 가족을 찾지 못하면 `Eq.rec`에 모티브를 직접 준다. 출발점을 `a`에 고정하면 이 모티브는 나머지 끝점 `x`와 `a = x`의 증거를 받는다. 여기서는 끝점만 필요하므로 `fun x _ => P x`를 쓴다. 시작 값 `r`의 타입은 모티브에 반사성을 넣은 결과이고, `h`에서 얻는 결과의 타입은 `P b`다. 세 번째 정의에서 `cast`는 두 *타입*의 등식 `P a = P b`를 받는다. 이 등식은 인덱스의 등식 `a = b`를 써서 증명했다. 인덱스의 등식을 `cast`에 그대로 넣으면 옮길 값 `r`의 출발 타입이 그 등식에 들어 있지 않다.

`rw`도 목표를 바꿀 때 수송을 쓴다. 목표 `P b`에서 `rw [← h]`로 거꾸로 다시 쓰면 이제 `P a`를 채우라고 한다. 이 자리를 `r`로 채워도 최종 증명 항의 타입은 원래 목표인 `P b`여야 한다. 전술이 원래 목표로 돌아가는 수송을 만든다. 그래서 전술의 화살표는 *목표가 바뀌는 방향*을 나타내고 실제 값은 그 반대 방향으로 이동한다. `simp`도 같은 등식으로 다시 쓸 수 있다. 아래 코드에서 `Eq.mpr`를 직접 쓴 줄은 원래 목표로 돌려보내는 부분을 따로 보여 준다. 단순화가 남긴 `Eq.mpr e r`를 읽을 때는 먼저 `e`의 양쪽 타입을 본다. `e : P b = P a`이면 `r : P a`는 등식 오른쪽의 타입에서 왼쪽의 타입으로 간다. 화면에 나온 항에서는 `e` 안에 합동이나 추이의 증명이 더 들어 있을 수 있다.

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

등식의 한 끝점이 지역 변수이면 `subst`로 목표와 그 변수에 의존하는 가정 전체에서 변수를 바꿀 수 있다. 여기서 `subst b`는 `h : a = b`를 쓴다. 그러면 응답의 타입과 목표가 같은 `P`의 인스턴스가 된다. 전술을 쓰려면 바꿀 수 있는 변수 끝점이 필요하다. `h : f a = f b`처럼 양쪽이 모두 적용식이면 이 등식으로 `a`나 `b`를 없앨 수 없다. 목표에서 일치하는 적용식을 `rw`로 바꾸거나 모티브를 직접 주는 방법을 쓸 수 있다. 다른 끝점은 없앨 변수 없이도 의미가 있어야 한다. 가령 `b = f b`의 오른쪽에는 `b`가 다시 나오므로 그 식으로 변수를 대신할 수 없다.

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
tag := "ch28-s6"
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
  * `LeanSide.read true`가 `true`로 계산되므로 `rfl`로 `LeanSide.read true = true`를 증명한다.
  * Lean은 반사성 증명을 검사하면서 계산으로 양 끝점을 비교한다.
*
  * 대상 구문 트리의 Lean 등식
  * `Dep.inst (Dep.T (.var 0)) q = Dep.T q`는 성립하고 `Dep.m = .lit true`는 거짓이다.
  * Lean은 `Dep.E` 타입의 트리에 관한 명제나 증명을 검사한다. 두 등식은 모두 `Eq`로 나타내고, 첫째 등식은 `rfl`로 증명한다.
*
  * 대상 언어의 변환
  * $`m\equiv\mathsf{true}`
  * 대상 언어의 변환 규칙으로 확인한다. 부호화에서는 Lean이 `Dep.Conv`의 증명을 검사한다.
*
  * 대상 언어의 동일성 증거
  * $`\mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})`
  * 대상 언어의 타입 규칙으로 증거 항을 분류한다. 부호화에서는 Lean이 이 항의 `Dep.Has` 유도를 확인한다.
:::

입력선으로 트리의 등식과 대상 언어의 변환을 비교해 보자. Lean에서 `Dep.m`을 펼치면 자식이 셋인 `E.ite` 트리가 나온다. 생성자에는 계산식이 없다. 정의를 펼친 뒤에도 조건식 트리와 `E.lit` 트리는 다르다. 두 트리의 Lean 등식은 서로 다른 생성자를 같다고 주장하므로 거짓이다. 대상 언어의 변환 생성자 `.iteFalse`는 바로 이 두 트리를 관련짓는다. 여기서 부호화한 것은 언어의 계산 규칙이다. 규칙의 출발항과 도착항은 각각 별개의 트리로 둘 수 있다.

```lean
example (q : Dep.E) :
    Dep.inst (Dep.T (.var 0)) q = Dep.T q :=
  rfl

example : ¬ Dep.m = .lit true := by
  intro h
  nomatch h

example : Dep.Conv Dep.m (.lit true) :=
  .iteFalse

example :
    Dep.Has [] (.refl (.lit true))
      (.id .bool Dep.m (.lit true)) :=
  .conv (.refl .lit) (.id .refl (.symm Dep.m_conv) .refl)
    (.id .bool Dep.m_typed .lit)
```

마지막 예에서 증거는 트리 `.refl (.lit true)`다. 여기에 타입을 주는 증명은 `Has.conv`로 만든 Lean 항이다. 이 증명의 전제 중 하나는 두 동일성 *타입*의 변환 유도다. `Dep.m_conv`에 합동과 대칭을 써서 그 전제를 얻지만, 이런 보조 증명이 반사성 트리의 자식으로 들어가지는 않는다. 이후 수송을 실행할 때 프로그램이 보는 증거는 이 트리 또는 그때 인자로 받은 다른 대상항이다. 증거가 변수 $`h`이면 `Has` 유도는 변수 규칙으로 끝날 수 있다. 그 유도만으로도 패킷을 만드는 타입 증명을 진행할 수 있다. Transport는 유도의 마지막 규칙을 정해 두지 않고 증거의 타입을 요구한다.

# 7.7 경계 사례
%%%
tag := "ch28-s7"
number := false
%%%

2부에서는 응답 하나를 만들어 쓰기까지 따라왔다. 정리 5.3으로 $`\mathsf{read}\ q`를 호출하면 $`T(q)` 타입의 결과를 얻는다. 정리 6.3에서는 $`\mathsf{consume}`에 $`\mathsf{Packet}`에서 $`\mathsf{Bool}`로 가는 함수 타입을 준다. 저장된 태그로 응답을 어떻게 다룰지 고르는 함수다. 정리 7.3에서는 태그가 다른 이름으로 주어져도 동일성 증거로 새 패킷의 타입을 유도한다. 세 예 모두 사람이 규칙을 고르고, 올바른 바인더 아래에 가족을 적고, 변환 전제를 채웠다. Lean으로 유도 하나를 조립했다고 해서 다음 유도를 어떻게 찾을지까지 정해지지는 않는다. 3부에서는 그 결정을 프로그램에 맡긴다. 수송에서 검사 프로그램은 먼저 증거의 타입에서 두 끝점을 읽는다. 그러고 나서 출발 인스턴스로 응답을 검사하고 도착 인스턴스를 돌려준다.

*변수로 주어진 증거.* $`b,c:\mathsf{Bool}`을 열린 채로 두고 $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`를 가정하자. 변수 $`h`는 중립적이다. 나중에 실제 항이 들어올 자리라서 지금은 실행할 걸음이 없다. $`r:T(b)`가 있으면 $`\mathsf{transport}[T]\ h\ r`의 타입을 유도할 수 있다. 그런데 수송의 세 실행 규칙은 모두 전제가 맞지 않는다. $`h`가 한 걸음 가지 않고, 값도 아니어서 응답을 계산할 수도 없으며, 마지막 규칙에 필요한 반사성 생성자도 드러나지 않는다. 이 예의 항은 열려 있으므로 닫힌 항에 대한 진행 정리와 충돌하지 않는다. 변수에 실제 항을 대입하면 쓸 수 있는 규칙이 달라질 수 있다. 심지어 양 끝점이 같은 변수인 $`h:\mathrm{Id}_{\mathsf{Bool}}(b,b)`에서도 계산식은 증거 자리에 반사성 항을 요구한다. 끝점이 일치해도 증거가 변수인 동안에는 수송이 남는다.

*두 번 옮기기.* 증거가 $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`와 $`k:\mathrm{Id}_{\mathsf{Bool}}(c,d)`이면 응답을 $`d`에 옮기는 항은 $`\mathsf{transport}[T]\ k\ (\mathsf{transport}[T]\ h\ r)`이다. 타입은 안쪽부터 읽는다. 안쪽 수송의 결과 타입 $`T(c)`는 바깥 수송의 출발 타입이다. $`k`를 먼저 쓰려면 처음부터 응답의 타입이 $`T(c)`여야 한다. 두 증거가 모두 $`\mathsf{refl}\ b`이면 변환식으로 바깥 수송을 먼저 지우고 안쪽을 지워 $`r`를 얻을 수 있다. 실행에서는 바깥의 증거가 값이 되면 응답 자리에 있는 안쪽 수송부터 계산한다. 그 계산이 끝나야 바깥 수송이 응답을 돌려준다. 바깥 증거가 중립적이면 안쪽 수송의 증거가 반사성이어도 실행은 안쪽까지 들어가지 않는다.

*두 리터럴.* $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`는 형성할 수 있다. 올바른 반사성 규칙은 이 두 끝점을 잇는 원소를 도입하지 못한다. 책의 대상 언어에는 이 타입이 비었다는 부정을 적을 빈 타입이 없으므로, 언어 안에서 그런 명제를 증명하지 않는다. 이 타입의 닫힌 항이 없다는 메타정리도 여기서는 증명하지 않았다. 한 도입 규칙을 쓸 수 없다는 사실만으로는 부족하다. 메타정리를 세우려면 적용, 변환, 수송을 포함한 모든 닫힌 유도를 설명해야 한다. Lean에서는 등식 제거로 Lean 자신의 불 생성자 둘을 구별할 수 있다. 그 사실은 Lean 자체의 불 타입과 등식 제거에 관한 것이므로 대상 언어의 메타정리는 따로 증명해야 한다.

# 7.8 심화: 경로 귀납 J
%%%
tag := "ch28-s8"
number := false
%%%

동일성의 일반 제거자는 흔히 $`J`라고 부른다. 이 제거자의 결과 타입에는 동일성 증거도 나타날 수 있다. 출발점 $`a:A`를 고정하고 $`x:A`와 $`p:\mathrm{Id}_A(a,x)`를 받는 가족 $`C(x,p)`를 두자. 출발점을 고정한 경로 귀납은 각 $`b:A`와 $`h:\mathrm{Id}_A(a,b)`에서 $`C(b,h)`의 항을 만들려면 $`s:C(a,\mathsf{refl}\ a)` 하나를 주면 된다고 말한다. 제거자가 얻는 항은 반사성의 경우에 $`s`로 계산된다. $`h`를 정해진 출발점과 도착점을 잇는 경로로 읽는 데서 *경로 귀납*이라는 이름이 나왔다. 출발점만 고정한 경로 귀납에서는 도착점과 그곳에 이르는 경로가 함께 바뀐다. 양 끝점을 고정하면 두 끝점이 일치할 때만 반사성의 경우를 적형으로 쓸 수 있다.

일반 제거자로 수송을 얻으려면 $`C(x,p)=P(x)`로 두어 $`p`를 사용하지 않으면 된다. 그러면 시작 항은 $`r:P(a)`이고 일반 결론의 타입은 $`P(b)`이다. 이 책의 대상 규칙에서 모티브의 인자는 $`x` 하나다. 예를 들어 $`C(x,p)=\mathrm{Id}_{\mathrm{Id}_A(a,x)}(p,p)`라 쓰면 일반 모티브에는 무엇이 더 들어갈 수 있는지가 보인다. 바깥 동일성 타입의 끝점에 증거 항이 들어가 있다. 이 예의 결론은 직접 반사성으로도 증명된다. 여기서는 일반 모티브의 모양을 보여 주기 위해 이 예를 들었으며, 두 규칙의 표현력을 가르는 정리를 주장하지 않는다.

Lean의 `Eq`는 `Prop`에 속한다. Lean은 같은 명제의 두 증명을 정의적으로 같게 보는 증명 무관성을 쓴다. 대상 언어에서는 동일성 증거를 대상항으로 표현하며 Lean의 증명 무관성을 대상 언어의 변환 규칙으로 가져오지 않는다. 동일성 타입 하나에 속하는 임의의 두 증거가 다시 명제적으로 같은지를 묻는 원리가 동일성 증명의 유일성, 즉 UIP다. 응답을 옮기는 정리에서는 증명 무관성도 UIP도 쓰지 않았다. 특히 반사성에서 성립하는 계산식의 왼쪽에는 특정한 항이 들어 있다. 그 식으로 같은 타입의 임의의 두 원소를 비교할 수는 없다. 경로 귀납의 두 형태와 수송 유도는 [_Homotopy Type Theory_ §1.12와 보조정리 2.3.1](https://homotopytypetheory.org/book/)을 보라. UIP와 동일성 타입의 구조는 [Mimram의 _Program = Proof_ §9.1.6 ‘Uniqueness of identity proofs’](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=438)에서 더 읽을 수 있다.

# 7.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch28-s9"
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
