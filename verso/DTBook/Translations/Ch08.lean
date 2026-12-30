-- English SHA-256: c5b2bb1c97bbe6d40ee12350be6905c303d0434e053a79c0e9f0cd11f8eff7df
-- Terminology SHA-256: 4cf5c42ba988c85c007803e1839cf1cafed6c4ffbe65cae62b15730a5b14fb4a
import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch08
import DTBook.Translations.Ch07
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "양방향 타입 검사" =>
%%%
tag := "ch08"
file := "chapter-08"
number := false
%%%

:::chapterGuide
*이 장에서.* 타입 부여를 합성과 검사로 나누고, 타입 주석과 변환 증거를 돌려주는 연료 기반 머리 축약을 더해 신호 판독기를 검사한다.

*선수 지식.* 2부(4–7장: 변환, 의존 함수, 의존 쌍, 동일성).

*이어지는 내용.* 9장에서는 이 검사기의 모든 성공 응답이 적형 문맥과 타입 유도를 줌을 증명한다.
:::

*Lean 4* · [DTBook.Demo.Ch08](lean/Ch08.html) (양방향 검사기와 `compare_sound`) · [DTBook.Lang.DepMeta](lean/DepMeta.html) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [양방향 타입 검사](glossary/index.html#term-bidirectional-type-checking)
  * $`\Rightarrow, \Leftarrow`
  * 상향식 타입 합성과 하향식 타입 검사를 분리하는 알고리즘적 타입 부여 규율
  * [§8.1](chapter-08/index.html#ch08-v2-s1)
*
  * [합성](glossary/index.html#term-synthesis)
  * $`\Gamma \vdash t \Rightarrow A`
  * 문맥 $`\Gamma`와 항 $`t`로부터 출력 타입 $`A`를 계산해 내는 `infer` 모드
  * [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * [검사](glossary/index.html#term-checking)
  * $`\Gamma \vdash t \Leftarrow A`
  * 호출자가 건넨 기대 타입 $`A`에 항 $`t`가 들어맞는지 검증하는 `check` 모드
  * [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * [타입 주석](glossary/index.html#term-type-annotation)
  * $`(t : A)`
  * 합성을 검사로 전환하고 실행 시 지워지는 명시적 타입 기입 `E.ann t A`
  * [§8.3](chapter-08/index.html#ch08-v2-s3)
*
  * [머리 축약](glossary/index.html#term-head-reduction)
  * `whnf`
  * 필요할 때 바깥 타입 생성자(`Π`, `Σ`, `Id`, `Uᵢ`)를 드러내는 최외곽 변환 축약
  * [§8.4](chapter-08/index.html#ch08-v2-s4)
*
  * [변환 증거](glossary/index.html#term-conversion-certificate)
  * `Certificate A B`
  * `whnf`나 `compare`가 성공할 때마다 함께 돌려주는 증명 탑재 `Conv A B` 증인
  * [§8.5](chapter-08/index.html#ch08-v2-s5)
:::

손으로 골랐던 규칙을 검사기는 어떻게 고를까? 질의 모드의 응답에 인자를 적용하려면 응답 타입이 계산을 거쳐 함수 타입이 되는지 알아야 한다. 합성과 검사를 나누고 판독기 예에서 두 절차를 따라가며 계산 예산이 필요한 자리를 찾는다.

# 8.1 규칙에서 알고리즘으로
%%%
tag := "ch08-v2-s1"
number := false
%%%

2부는 타이핑을 귀납 관계 `Has Γ t A`로 선언적으로 진술하고, 어느 규칙과 모티브, 중간 변환을 쓸지는 사람 증명자에게 맡겼다. `Has`를 그대로 재귀 검사 함수로 옮기려 하면 두 가지 뚜렷한 이유로 막힌다. 첫째, `Has.conv`는 구문 지향적이지 않다. 결론 $`\Gamma \vdash t : B`가 *모든* 식 $`t`에 들어맞으므로, 이 규칙을 거꾸로 읽으려면 알 수 없는 출발 타입 $`A`와 변환 유도 $`A \equiv B`를 추측해야 한다. 둘째, 우리의 도입 구문에는 정의역이나 가족 주석이 없다. $`\lambda x.\,b`에는 매개변수 타입 $`A`가 적혀 있지 않고, $`\langle a, v \rangle`에는 의존 가족 $`B`가 적혀 있지 않으며, $`\mathsf{refl}\ a`에는 $`a`와 변환 가능한 대각선 밖 끝점이 적혀 있지 않다.

양방향 타입 검사는 타입이 *출력*인지 *입력*인지를 추적해 두 추측을 모두 없앤다. 적용 $`f\,a` 같은 제거 구문에서는 먼저 함수의 타입을 *합성*($`\Rightarrow`)한 뒤, 그 정의역을 써서 인자를 *검사*($`\Leftarrow`)한다. 반대로 $`\lambda x.\,b`나 $`\langle a, v \rangle`처럼 주석이 없는 도입 구문은 호출자가 기대하는 $`\Pi` 타입이나 $`\Sigma` 타입을 건네주는 검사 모드에서 처리하고, 합성이 요구되는 자리에 도입 구문이 오면 명시적 주석 $`(t : A)`가 기대 타입을 공급한다. 변환은 딱 두 자리에 국한된다. 타입의 머리에서 요구된 타입 생성자(`Π`, `Σ`, `Id`, `Uᵢ`)를 드러내는 자리와, 합성에서 검사로 넘어가는 단일 방향 전환 규칙에서 합성된 타입과 기대 타입을 비교하는 자리다.

의존 타입은 단순 타입 검사기에 없던 결정적인 고리 하나를 더 요구한다. 합성된 함수 타입이 $`T(\mathsf{false})`처럼 $`\Pi`로 시작하는 대신 $`\mathsf{Bool} \to \mathsf{Bool}`로 *계산되는* 조건식이나 제거자 식일 수 있기 때문이다. 원시 항 위의 무제한 변환 탐색은 발산할 수 있으므로, 이 장의 검사기는 머리 축약(`whnf`)과 깊은 비교(`compare`)에 자연수 연료 예산을 부여해 세 가지 응답(`ok`, `mismatch`, `exhausted`)을 구분하고, 모든 `ok` 응답 안에 명시적 `Conv` 증거를 실어 돌려준다.

# 8.2 합성과 검사
%%%
tag := "ch08-v2-s2"
number := false
%%%

$`\Gamma\vdash t\Rightarrow A`는 ‘문맥 $`\Gamma`에서 $`t`의 타입을 알아내어 $`A`를 돌려준다’로 읽는다. $`\Gamma\vdash t\Leftarrow A`는 ‘문맥 $`\Gamma`에서 $`t`가 주어진 타입 $`A`에 맞는지 본다’로 읽는다. 회전문 왼쪽에는 여전히 가정을 쓴다. 화살표는 어느 정보가 주어지는지를 나타낸다. 합성에서는 항을 입력받고 타입을 내놓는다. 검사에서는 항과 타입을 모두 입력받으며, 성공하면 맞는다는 사실을 알 수 있다. 두 방향은 검사기 안에서 정보가 흐르는 방향이다. 항이 어느 방향으로 계산되는지는 $`\to_v`의 규칙이 정한다.

응답 타입은 $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})`이고, 입력 신호 $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`는 참으로 계산된다. 판독기는 즉시 모드에서 참을, 질의 모드에서 불을 뒤집는 함수를 돌려준다. 패킷에는 모드와 응답을 함께 넣는다. $`(\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b))\ \mathsf{false}\ \mathsf{true}`를 보자. 적용은 왼쪽부터 묶인다. 바깥 적용에서 시작해 주석이 타입을 알려 주는 자리까지 들어갔다가, 이번에는 답이 돌아오는 방향으로 따라간다.

:::table +header
*
  * 요청
  * 얻거나 사용하는 타입 정보
*
  * 주석이 붙은 판독기의 타입을 합성한다.
  * $`\Pi b{:}\mathsf{Bool}.\,T(b)`를 분류하고 판독기를 그 타입에서 검사한 뒤 그 타입을 돌려준다.
*
  * 안쪽 적용의 타입을 합성한다.
  * 정의역이 $`\mathsf{Bool}`이므로 그 타입에서 $`\mathsf{false}`를 검사한다. 대입 결과는 $`T(\mathsf{false})`이다.
*
  * 바깥 적용에서 함수의 타입 모양을 드러낸다.
  * $`T(\mathsf{false})`를 계산하면 $`\mathsf{Bool}\to\mathsf{Bool}`이 된다.
*
  * 바깥 적용의 합성을 마친다.
  * $`\mathsf{true}`를 $`\mathsf{Bool}`에서 검사한다. 인자와 무관한 공역에 대입한 결과는 $`\mathsf{Bool}`이다.
:::

첫째 인자를 $`\mathsf{true}`로 바꾸면 세 번째 행이 달라진다. 안쪽 적용의 타입을 줄이면 $`\mathsf{Bool}`이 드러난다. 곱이 없으므로 바깥 인자를 검사할 정의역을 꺼낼 수 없다. 첫째 인자가 열린 변수 $`b`라면 안쪽 적용은 $`T(b)`를 돌려준다. 문맥에 $`b{:}\mathsf{Bool}`이라는 항목이 있어도 조건식의 가지는 고를 수 없다. 문맥은 모드의 타입을 알려 줄 뿐, 그 자리에 넣을 모드 값을 알려 주지 않는다. 같은 판독기를 적용했는데도 세 경우의 머리 모양이 서로 다르다.

:::figureDiagram "ch08-bidir-trace"
`(read : Π(b : Bool), T(b)) false true`의 대화형 양방향 추적: 합성 `⇒`, 검사 `⇐`, 머리 드러내기 `whnf`, 공역 인스턴스화 단계를 차례로 살펴보라.
:::

*정의 8.1 (양방향 타입 부여).* 두 판단을 합성 $`\Gamma\vdash t\Rightarrow A`와 검사 $`\Gamma\vdash t\Leftarrow A`로 나눈다. 타입 주석에서는 적어 둔 타입을 분류하고 그 타입에서 안쪽 항을 검사한다. 합성의 답은 주석에 적힌 타입이며 계산에서는 주석을 지운다. 적용은 함수의 타입을 합성하고 곱 모양이 드러날 때까지 머리를 축약한 뒤 정의역에서 인자를 검사한다. 람다를 검사하려면 기대하는 곱 타입이 필요하고, 쌍을 검사하려면 기대하는 Σ 타입이 필요하다. 가족을 명시한 불 제거자는 각 가지를 그 가족의 해당 인스턴스에서 검사한다. 사영은 쌍의 타입에서 결과 타입을 합성한다. 반사성 항을 검사할 때는 기대하는 동일성 타입의 두 끝점이 각각 그 항의 인자와 변환되는지 본다. 수송에서는 증거의 타입을 합성해 두 끝점을 읽는다.

$`\Gamma\vdash A\,\mathsf{type}_i`는 $`A`의 합성 타입을 머리 축약한 결과가 $`\mathsf{U}_i`이라는 뜻이다. 이를 *분류*라 부른다. $`A\Downarrow_h A_0`는 머리 축약이 성공하여 $`A_0`를 얻었다는 뜻이다. $`A\sim B`는 8.5절에서 정의할 비교가 성공했다는 뜻이다. 셋 모두 규칙의 전제에서 쓰는 절차다. 머리 축약은 입력과 결과 사이의 변환 증거를 준다. 비교가 성공하면 두 입력 사이의 변환 증거가 생긴다. 이렇게 한 전제에서 필요한 모양을 드러내고, 다른 전제에서 그 모양을 유도에 써도 되는 근거를 마련한다. 아래 규칙은 모두 적형 문맥을 가정한다. 검사 결론 $`\Gamma\vdash t\Leftarrow A`에는 $`A`를 분류한다는 전제도 있다. 검사기는 정의 4.1의 WF-Empty와 WF-Ext를 따라 문맥의 오래된 가정부터 최신 가정까지 차례로 확인한다.

규칙의 전제는 뒤 전제에 필요한 정보를 앞 전제가 주도록 배열했다. 규칙 이름은 선언적 체계에서 대응하는 규칙의 이름이다. Var는 문맥을 거슬러 올라가며 지나친 바인더마다 찾은 타입의 인덱스를 올린다. 항목을 찾은 자리의 바인더도 한 번 센다. Univ는 우주 층을 하나 높인다. Bool-Form은 가장 낮은 우주를 돌려주고, Lit는 불 타입을 돌려준다.

$$`\dfrac{\Gamma(i)=A}{\Gamma\vdash\#i\Rightarrow A}\ \textsf{Var}
\qquad \dfrac{}{\Gamma\vdash\mathsf{U}_i\Rightarrow\mathsf{U}_{i+1}}\ \textsf{Univ}
\qquad \dfrac{}{\Gamma\vdash\mathsf{Bool}\Rightarrow\mathsf{U}_0}\ \textsf{Bool-Form}
\qquad \dfrac{}{\Gamma\vdash\mathsf{true}\Rightarrow\mathsf{Bool}}\ \textsf{Lit}
\qquad \dfrac{}{\Gamma\vdash\mathsf{false}\Rightarrow\mathsf{Bool}}\ \textsf{Lit}`

곱과 Σ 타입을 형성할 때는 두 우주 층 중 큰 쪽을 택한다. 정의역을 분류했으면 그 타입의 변수를 문맥에 추가할 수 있다. 각 규칙에서 $`A`가 두 번 나오는 까닭이 여기에 있다. 첫째 전제에서 분류한 식을 둘째 전제의 문맥 항목으로 쓴다. Id-Form은 바탕 타입을 분류한 다음, 두 끝점을 모두 그 타입에서 검사한다. 동일성 타입의 우주 층은 바탕 타입의 층으로 정해진다.

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma,x{:}A\vdash B\,\mathsf{type}_j}{\Gamma\vdash\Pi x{:}A.\,B\Rightarrow\mathsf{U}_{\max(i,j)}}\ \textsf{Π-Form}
\qquad
\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma,x{:}A\vdash B\,\mathsf{type}_j}{\Gamma\vdash\Sigma x{:}A.\,B\Rightarrow\mathsf{U}_{\max(i,j)}}\ \textsf{Σ-Form}`

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma\vdash a\Leftarrow A\qquad\Gamma\vdash b\Leftarrow A}{\Gamma\vdash\mathrm{Id}_A(a,b)\Rightarrow\mathsf{U}_i}\ \textsf{Id-Form}`

도입 규칙에서 항에 적혀 있지 않은 정보는 기대 타입에서 얻는다. Π-Intro에서는 (1) 곱을 드러내고 (2) 드러난 곱을 분류하고 (3) 정의역을 문맥에 넣어 공역에서 몸을 검사한다. Σ-Intro에서는 (1) Σ 타입을 드러내고 분류한 뒤 (2) 정의역에서 첫째 성분을 검사하고 (3) 첫째 성분 자체를 대입해 둘째 성분의 타입을 정한다. 6.4절의 쌍 검사도 이 순서를 따른다. 저장된 태그의 값에 따라 검사기가 응답에 요구할 타입이 달라진다.

$$`\dfrac{F\Downarrow_h\Pi x{:}A.\,B\quad\Gamma\vdash(\Pi x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma,x{:}A\vdash t\Leftarrow B}{\Gamma\vdash\lambda x.\,t\Leftarrow F}\ \textsf{Π-Intro}`

$$`\dfrac{S\Downarrow_h\Sigma x{:}A.\,B\quad\Gamma\vdash(\Sigma x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma\vdash a\Leftarrow A\quad\Gamma\vdash b\Leftarrow B[a/x]}{\Gamma\vdash\langle a,b\rangle\Leftarrow S}\ \textsf{Σ-Intro}`

제거 규칙에서는 정보가 반대 방향으로 흐른다. 적용의 결과 타입은 인자 항에 의존한다. 둘째 사영에서 인자에 해당하는 것은 같은 입력의 첫째 사영이다. 입력을 실행해 두 값의 쌍을 만들 필요는 없다. 쌍을 변수로 갖고 있어도 $`\mathsf{fst}\ p`는 대입에 쓸 수 있는 식이다. 6장의 잘못된 규칙 Snd-Any는 첫째 사영 자리에 임의의 항을 넣을 수 있게 했다.

$$`\dfrac{\Gamma\vdash f\Rightarrow F\quad F\Downarrow_h\Pi x{:}A.\,B\quad\Gamma\vdash(\Pi x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma\vdash a\Leftarrow A}{\Gamma\vdash f\,a\Rightarrow B[a/x]}\ \textsf{Π-Elim}`

$$`\dfrac{\Gamma\vdash p\Rightarrow S\quad S\Downarrow_h\Sigma x{:}A.\,B\quad\Gamma\vdash(\Sigma x{:}A.\,B)\,\mathsf{type}_i}{\Gamma\vdash\mathsf{fst}\ p\Rightarrow A}\ \textsf{Σ-Fst}
\qquad
\dfrac{\Gamma\vdash p\Rightarrow S\quad S\Downarrow_h\Sigma x{:}A.\,B\quad\Gamma\vdash(\Sigma x{:}A.\,B)\,\mathsf{type}_i}{\Gamma\vdash\mathsf{snd}\ p\Rightarrow B[\mathsf{fst}\ p/x]}\ \textsf{Σ-Snd}`

일반 조건식과 의존 제거자의 차이를 보자. 일반 조건식을 합성할 때는 참 가지의 합성 타입에서 거짓 가지를 검사한다. 조건식 자체를 검사할 때는 두 가지에 같은 기대 타입을 전달한다. 따라서 곱 타입을 이미 알고 있다면 두 가지 모두 주석 없는 람다여도 검사할 수 있다. 어느 규칙에서든 조건은 불이어야 하며, 조건이 리터럴이어도 두 가지를 모두 다룬다. 실행할 때 한 가지만 고르는 것과 다르다. 이 조건을 지키므로 3장의 If-Type-Then과 같은 실수를 피할 수 있다. 의존 제거자에는 가족이 적혀 있어 별도의 합성 규칙을 줄 수 있다.

$$`\dfrac{\Gamma\vdash c\Leftarrow\mathsf{Bool}\quad\Gamma\vdash t\Rightarrow A\quad\Gamma\vdash e\Leftarrow A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\Rightarrow A}\ \textsf{If}
\qquad
\dfrac{\Gamma\vdash c\Leftarrow\mathsf{Bool}\quad\Gamma\vdash t\Leftarrow A\quad\Gamma\vdash e\Leftarrow A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\Leftarrow A}\ \textsf{If}`

$$`\dfrac{\Gamma\vdash c\Leftarrow\mathsf{Bool}\quad\Gamma,z{:}\mathsf{Bool}\vdash P\,\mathsf{type}_i\quad\Gamma\vdash t\Leftarrow P[\mathsf{true}/z]\quad\Gamma\vdash e\Leftarrow P[\mathsf{false}/z]}{\Gamma\vdash\mathsf{case}\ c\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\Rightarrow P[c/z]}\ \textsf{Bool-Elim}`

판독기의 두 가지에서 검사가 필요한 이유가 드러난다. 즉시 모드의 응답은 리터럴이다. 타입을 비교하면 가족의 참 인스턴스에 맞는다. 질의 모드의 응답은 람다다. 가족의 거짓 인스턴스를 축약하면 이 람다의 곱 타입이 드러난다. 이 람다만 보고 타입을 합성하려면 정의역을 골라야 한다. 여기서는 가족이 정의역을 정해 준다. 두 가지를 모두 검사한 다음, 실제 분기 대상을 가족에 대입한다. 분기 대상이 변수여도 그대로 넣는다.

반사성 항은 동일성 타입에서 검사한다. 인자를 바탕 타입에서 검사하고 인자와 왼쪽 끝점, 인자와 오른쪽 끝점을 각각 비교한다. 예를 들어 $`\mathsf{refl}\ \mathsf{true}`를 $`\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})`에서 검사할 때 왼쪽 비교는 $`m`에 If-False를 적용한다. 오른쪽 비교에서는 구문 트리가 처음부터 같다. Id-Refl은 한 항에서 두 끝점을 얻는다. 검사기는 그 항을 주어진 두 끝점과 각각 비교한다. 7.4절의 잘못된 규칙이 빠뜨린 전제를 검사 규칙에서 요구하는 셈이다.

$$`\dfrac{I\Downarrow_h\mathrm{Id}_A(a,b)\quad\Gamma\vdash\mathrm{Id}_A(a,b)\,\mathsf{type}_i\quad\Gamma\vdash t\Leftarrow A\quad t\sim a\quad t\sim b}{\Gamma\vdash\mathsf{refl}\ t\Leftarrow I}\ \textsf{Id-Refl}`

수송에 필요한 타입 정보는 동일성 증거에서 읽는다. (1) 증거의 타입을 합성하고 동일성 타입을 드러내어 분류한다. (2) 바탕 타입의 바인더 하나를 두고 그 아래에서 가족을 분류한다. (3) 응답을 출발점의 인스턴스에서 검사하고 도착점의 인스턴스를 돌려준다. 정리 7.3의 열린 문맥에서는 변수 $`h`의 동일성 타입을 Var로 합성한다. 어느 끝점을 찾을 때도 $`h`를 계산할 필요가 없다. 닫힌 예에서 증거를 반사성 항으로 직접 쓴다면, 이렇게 합성이 필요한 자리에는 그 증거에 주석을 붙인다.

$$`\dfrac{\Gamma\vdash h\Rightarrow I\quad I\Downarrow_h\mathrm{Id}_A(a,b)\quad\Gamma\vdash\mathrm{Id}_A(a,b)\,\mathsf{type}_i\quad\Gamma,x{:}A\vdash P\,\mathsf{type}_j\quad\Gamma\vdash r\Leftarrow P[a/x]}{\Gamma\vdash\mathsf{transport}[P]\ h\ r\Rightarrow P[b/x]}\ \textsf{Transport}`

합성할 수 있는 항은 그 답을 이용해 검사할 수 있다. 그때는 변환 전제에 필요한 두 입력을 모두 안다. 형성 전제에서 목표 타입의 우주를 얻으면 뒤에서 선언적 Conv를 적용할 수 있다. 구현은 전용 검사 규칙이 없는 경우에 이 규칙을 쓰며, 검사 중 만난 람다·쌍·반사성 항·일반 조건식은 각각 앞에서 본 규칙으로 처리한다.

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\quad\Gamma\vdash t\Rightarrow B\quad B\sim A}{\Gamma\vdash t\Leftarrow A}\ \textsf{Conv}`

합성 요청에서는 도착 타입 $`A`가 아직 정해지지 않았다. Conv를 거꾸로 적용하려면 분류에 앞서 그 타입부터 골라야 한다. 검사는 도착 타입을 입력으로 받고, 합성이 필요한 자리에서는 주석으로 그 타입을 건넨다.

:::annotatedFormula
알고리즘적 함수 적용과 방향 전환 규칙의 구조 해부

$$`\dfrac{\overbrace{\Gamma \vdash f \Rightarrow F}^{\text{1. synth fn}} \quad \overbrace{F \Downarrow_h \Pi x{:}A.\,B}^{\text{2. expose Π}} \quad \Gamma \vdash (\Pi x{:}A.\,B)\,\mathsf{type}_i \quad \overbrace{\Gamma \vdash a \Leftarrow A}^{\text{3. check arg}}}{\Gamma \vdash f\,a \Rightarrow B[a/x]}\;\textsf{Π-Elim} \qquad \dfrac{\Gamma \vdash A\,\mathsf{type}_i \quad \Gamma \vdash t \Rightarrow B \quad \overbrace{B \sim A}^{\text{4. certified compare}}}{\Gamma \vdash t \Leftarrow A}\;\textsf{Conv}`

* *1 & 2. 합성 후 머리 드러내기:* `inferCore`가 $`f`에 대해 $`F`를 계산하면, `whnf`가 바깥 `E.pi A B`가 나타날 때까지만 $`F`를 줄이며 `Conv F (.pi A B)`를 보증한다.
* *3. 정의역을 안쪽으로 전달:* 정의역 $`A`를 알게 되므로 `checkCore`는 주석 없는 `λ`나 쌍 인자 $`a`도 검증한 뒤 `inst B a`를 돌려줄 수 있다.
* *4. 국소화된 변환 검사:* 모든 곳에서 변환을 추측하는 대신, 합성된 $`B`에서 미리 분류된 목표 타입 $`A`로 전환할 때만 `compare`를 실행한다.
:::

*표 8.2 (합성 모드 vs 검사 모드).*

:::table +header
*
  * 비교 축
  * 합성 $`\Gamma \vdash t \Rightarrow A` (`infer`)
  * 검사 $`\Gamma \vdash t \Leftarrow A` (`check`)
*
  * 입력 및 출력
  * 입력: $`\Gamma, t` · 출력: `.ok A`
  * 입력: $`\Gamma, t, A` · 출력: `.ok ()`
*
  * 주요 담당 구문
  * 변수, 우주, 타입 형성, 제거 구문(`app`, `fst`, `snd`, `elim`, `transport`), `(t : A)`
  * 주석 없는 도입 구문(`lam`, `pair`, `refl`), `ite`, 그리고 `Conv`를 통한 전환
*
  * 변환 연산 역할
  * `whnf`가 합성된 부분항 타입에서 `Π`, `Σ`, `Id`, `Uᵢ`를 드러냄
  * `whnf`가 기대 타입 $`A`의 머리를 드러내거나 `compare`가 $`B \sim A`를 시험함
*
  * 맨 `λx. b`에 대한 동작
  * 즉시 `.mismatch` (정의역 $`A`를 알 수 없음)
  * $`A \Downarrow_h \Pi x{:}D.\,C`이고 몸이 $`C`에서 통과하면 성공
:::

# 8.3 주석
%%%
tag := "ch08-v2-s3"
number := false
%%%

$`(t:A)`의 규칙은 식에 적힌 $`A`를 꺼내 분류한 뒤 $`t`를 검사한다. 검사에 성공하면 다른 트리와 변환할 수 있더라도 적혀 있던 $`A`를 그대로 돌려준다. 주석을 약속이라고 읽으면 두 검사가 필요하다는 점이 분명해진다. 먼저 약속에 적힌 것이 실제 타입이어야 한다. 다음으로 항이 그 약속을 지켜야 한다. 가령 항의 타입 자리에 리터럴을 적었다면 아직 항의 타입을 비교하기도 전에 첫째 검사에서 실패할 수 있다.

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma\vdash t\Leftarrow A}{\Gamma\vdash(t:A)\Rightarrow A}\ \textsf{Ann}`

구현에서는 검사 함수를 부르는 것만으로 분류 전제까지 확인한다. 그래서 주석을 처리할 때 같은 형성 검사를 두 번 수행할 필요가 없다. 대응하는 선언적 타입 규칙은 `Has.ann`이다. 변환에는 `Conv.annErase`가 있고 실행에는 `Step.annErase`가 있다. 두 계산 규칙을 나란히 쓰면 다음과 같다.

$$`(t:A)\equiv t\qquad (t:A)\to_v t`

실행할 때는 $`A`의 값을 구하지 않고 주석을 지운 뒤 항을 계산한다. 타입 가족 $`T`의 조건처럼 식 안쪽에 놓인 주석은 변환 방정식으로 지울 수 있다. 주석을 지워도 호출자가 받는 응답은 같다.

$`(\mathsf{read}\ \mathsf{false}:T(\mathsf{false}))`의 주석은 적용 전체의 기대 타입을 준다. 그 적용의 함수 자리에서는 판독기를 여전히 합성해야 한다. 판독기에 직접 주석을 붙이면 곱 타입을 전달할 수 있다. $`\mathsf{Packet}`에서 쌍을 검사할 때는 이미 기대 타입이 있으므로 두 성분을 그에 맞춰 검사한다.

# 8.4 곱 모양 드러내기
%%%
tag := "ch08-v2-s4"
number := false
%%%

함수를 적용하려면 검사기가 곱의 정의역과 공역을 따로 꺼낼 수 있어야 한다. 합성한 타입이 계산을 포함할 수도 있다. 판독기 호출의 $`T(\mathsf{false})`는 바깥이 조건식이지만, 변환의 If-False를 쓰면 화살표가 드러난다. 화살표는 공역이 인자에 의존하지 않는 곱이다. 반면 함수의 타입이 $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}`이라면 머리부터 곱이다. 적용 규칙은 즉시 $`T(\mathsf{true})`에서 인자 검사를 시작할 수 있다. 리터럴의 타입을 이 정의역과 비교하는 일은 나중에 별도 예산으로 처리한다.

*정의 8.2 (머리 축약과 세 응답).* 머리 축약은 식의 바깥 모양을 드러낼 만큼 계산한다. 바깥 모양을 드러내는 데 필요한 부분이 더 이상 한 걸음도 가지 못하면 그 자리에서 멈춘다. 예산을 받는 절차는 결과와 함께 `ok`를 돌려주거나, 요구한 검사에 실패하면 `mismatch`를 돌려주거나, 다음 걸음이나 재귀 호출이 필요하지만 예산이 없으면 `exhausted`를 돌려준다. `whnf` 자체는 변수에 걸려 더 줄일 수 없어도 `ok`를 준다. 곱·Σ 타입·동일성 타입·우주를 요구한 호출 쪽에서 돌아온 모양을 살피고 `mismatch`를 낼 수 있다.

적용의 머리에서 한 걸음을 찾으려면 함수 자리를 살핀다. 람다가 있으면 변환의 β를 곧바로 쓴다. 그 외에는 함수 자리에서 머리 걸음을 찾는다. 일반 조건식이나 의존 제거자는 조건부터 살핀다. 조건이 리터럴이면 맞는 변환 방정식을 적용한다. 그 외에는 조건의 머리에서 걸음을 찾는다. 사영에서는 인자가 쌍을 드러내야 하고 수송에서는 증거가 반사성 항을 드러내야 한다. 주석은 즉시 지운다. 람다, 쌍, 곱, 동일성 타입처럼 항을 만들거나 타입을 형성하는 생성자에는 머리 걸음이 없다. 변수도 그대로 둔다. 이렇게 얻은 결과에는 바깥 모양과 그 모양으로 변환할 근거가 함께 있다.

$`T(m)`를 손으로 줄여 보자. 조건식 안에 조건식이 조건으로 들어 있다. 먼저 정의 4.2의 If-False를 안쪽 조건에 쓴다. 이 걸음을 바깥 조건식으로 올릴 때는 Cong-If가 필요하다. 다음 걸음에서는 바깥 조건에 If-True를 쓴다. 결과는 $`\mathsf{Bool}`이다. 이제 정의역을 꺼내려 하면 실패한다. 머리 축약 자체는 성공하여 어떤 모양인지 정확히 알려 주었다. 모드가 변수였다면 머리 축약은 원래 조건식을 돌려준다. 조건 자리에 리터럴을 드러낼 머리 규칙이 없기 때문이다.

여기에서 쓰는 걸음은 변환에 속한다. 값 호출 실행에서는 인자가 값이 될 때까지 기다리지만, 변환의 β는 함수 자리에 람다가 드러나면 인자가 아직 값이 아니어도 대입한다. 2장과 3장의 실행 App-Arg와 β에는 값에 관한 전제가 있다. 쌍의 두 성분에도 같은 차이가 있다. 변환에서는 쌍이 보이자마자 성분을 꺼낼 수 있다. 실행의 Fst-Pair와 Snd-Pair는 값인 성분을 요구한다. 변환의 Transport-Refl은 응답을 실행하기 전에도 수송을 없앨 수 있다. 이 차이 덕분에 검사기는 열린 식에서도 필요한 만큼 계산한다.

머리 모양을 드러냈으면 타입의 형성을 요구하는 규칙에 쓰기 전에 그 타입을 다시 분류한다. Π-Elim의 곱을 예로 보자. 선언적 유도를 만들려면 함수가 바로 그 곱 타입에 속한다는 유도가 필요하다. Conv를 적용하려면 변환이 도착하는 곱 자체에 우주가 있어야 한다. 입력과 드러난 곱 사이의 변환 증거는 Conv의 가운데 전제를 채운다. 곱의 형성을 직접 검사하여 셋째 전제를 채운다. 9장에서는 두 전제를 모두 써서 적용의 유도를 조립한다.


# 8.5 증거를 남기는 비교
%%%
tag := "ch08-v2-s5"
number := false
%%%

비교기가 두 식의 뿌리 생성자가 같으면 자식을 보지 않고 성공한다고 하자. 생성자가 다를 때만 양쪽의 머리를 축약한 뒤 생성자를 다시 맞춰 본다. 이 예에서는 판독기 자체에도 곱 타입 주석을 붙인다. $`\mathsf{true}\Leftarrow T(\mathsf{true})`는 머리를 축약해 $`\mathsf{Bool}`을 드러내면 통과한다. 그런데 $`T(\mathsf{true})`와 $`T(\mathsf{false})`는 둘 다 조건식이다. 비교기는 어느 쪽도 축약하지 않고 응답이 주석의 타입에 맞는다고 답한다. 검사기는 그 타입에서 곱을 드러내고 $`(\mathsf{read}\ \mathsf{true}:T(\mathsf{false}))\ \mathsf{true}`를 받아들인다. 주석 지우기와 다음 두 걸음에는 모두 바깥 적용의 App-Fun을 쓴다.

$$`\begin{aligned}
(\mathsf{read}\ \mathsf{true}:T(\mathsf{false}))\ \mathsf{true}
    &\to_v(\mathsf{read}\ \mathsf{true})\ \mathsf{true}\\
    &\to_v(\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\\
    &\to_v\mathsf{true}\ \mathsf{true}.
\end{aligned}`

마지막 항의 두 리터럴은 값이다. App-Fun과 App-Arg로 들어 올릴 걸음이 없고, 실행의 β를 쓰려면 함수 자리에 람다가 있어야 한다. 적용 자체도 값이 아니다. 따라서 잘못된 비교를 허용하면 닫힌 항이 실행 중 막힐 수 있다. 8.7절에서 이 지름길을 실행하고 항이 어디서 막히는지 Lean으로 증명한다.

반대쪽 실수도 있다. 두 머리 축약 경로가 같은 트리에 도착할 때만 변환으로 보는 방법이다. 경로를 따라 얻은 변환을 대칭과 추이로 이을 수 있으므로 성공한 답은 건전하다. 하지만 4.9절의 $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}`과 $`\Pi z{:}\mathsf{Bool}.\,\mathsf{Bool}`를 놓친다. 머리 축약은 곱의 정의역에 들어가지 않으므로 두 경로가 모두 처음 자리에서 멈춘다. 멈춘 트리는 서로 다르지만 변환의 If-True와 Cong-Π로 둘을 이을 수 있다. 검사기는 생성자를 찾을 때 머리 축약을 쓰고 두 식을 비교할 때는 생성자 안쪽도 순회한다.

*정의 8.3 (증거를 남기는 비교).* 구문 트리가 같으면 즉시 성공한다. 다르면 양쪽을 각각 예산 안에서 축약한다. 바깥 계산 규칙을 먼저 쓰고, 머리에서 쓸 규칙이 없으면 왼쪽 자식부터 들어간다. 제거자의 바깥 모양을 드러내는 데 필요한 자식은 우선 살핀다. 순회에는 인자, 곱의 정의역과 공역, 람다의 몸, 제거자와 수송의 가족이 포함된다. 어디서 일어난 걸음인지 정의 4.2의 합동 규칙으로 증거를 남긴다. 두 순회가 끝나고 결과 트리가 같으면 변환 증거를 돌려준다. 두 트리가 멈췄는데 서로 다르면 `mismatch`다. 예산을 다 썼는데 아직 걸음이 남아 있으면 `exhausted`다.

먼저 살피는 자식은 적용의 함수, 두 불 구문의 조건, 사영의 인자, 수송의 증거다. 그 자리에서 한 걸음 가면 부모의 계산 규칙을 쓸 수 있게 될 수도 있다. 걸음마다 부모부터 다시 살핀다. 먼저 본 자식이 멈추었고 부모에도 적용할 방정식이 없으면 나머지 자식을 적힌 순서로 살핀다. 예를 들어 의존 불 제거자가 변수 때문에 멈추면 참 가지나 거짓 가지보다 가족을 먼저 본다. 가족에는 자기 바인더 아래에 놓인 계산이 있을 수 있다. 쌍·곱·Σ 타입의 생성자에서는 앞 성분부터 살핀다. 4.9절의 곱을 축약할 때는 변환의 If-True로 왼쪽 성분을 바꾼다. Cong-Π는 그 증거와 공역의 Refl을 합친다.

이 검사는 드브루인 트리를 비교한다. 우주 층, 생성자, 자식이 같으면 변수 이름을 따로 맞출 필요가 없다. 같은 바인더를 가리키는 변수는 인덱스도 같다. 자유 변수는 열린 채로 남으며, 동일성 증거를 가정해도 계산 규칙이 추가되지는 않는다. 예를 들어 서로 다른 열린 변수의 $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`를 갖고 있다는 사실만으로 $`T(b)`와 $`T(c)`를 비교할 수는 없다. 7장의 프로그램은 수송으로 $`h`를 쓴다. 수송의 타입 규칙을 적용하면 증거를 써서 응답 타입을 바꿀 수 있다.

*보조정리 8.4 (비교의 건전성).* `Dep.Check.compare`가 `ok`를 돌려주면 두 입력 사이에 `Conv` 증거가 있다. 어떤 예산에서든 성립하며, 입력이 적형 타입이어야 한다는 가정도 없다. Lean의 비교 결과에서는 증명에 두 입력 식을 인덱스로 붙인다. `Dep.Check.compare_sound`는 그 결과에서 증명 필드를 꺼낸다. 성공할 때마다 구현이 그 필드를 채울 수 있는 이유를 경우별로 살펴보자.

*증명 전략.* `reduce`의 연료 기반 걸음마다 변환 증거 `Conv A a`를 불변식으로 유지한다. `next`의 구조적 탐색은 각 뿌리 계산 등식을 합동 생성자(`Conv.pi`, `Conv.ite` 등)로 감싸고, `reduce`는 걸음들을 `Conv.trans`로 이으며, `compare`는 멈춘 두 정규형 경로 $`A \equiv a = b \equiv B`를 `Conv.symm`과 `Conv.trans`로 합친다.

_처음부터 트리가 같은 경우._ Lean 데이터의 등식으로 목표의 둘째 입력을 첫째 입력으로 바꾼다. 같은 트리 사이의 변환은 Refl이다. 트리가 다르면 두 축약 경로를 따로 구한다. $`A`에서 출발하는 경로에서는 결과 $`a`에 $`A\equiv a`가 붙는다는 사실을 유지한다. 다음 걸음이 없으면 Refl을 준다. 뿌리에서 방정식을 쓸 수 있으면 그 방정식 자체가 `Conv`의 생성자다. 거짓 조건에 놓인 제거자에서 Case-False를 쓰는 경우가 한 예다. 자식에서 걸음이 일어나면 해당 자리에는 자식의 변환을 넣고 나머지 자리에는 Refl을 넣어 합동을 만든다. 가령 적용의 인자에서 $`s\equiv s'`가 일어나면 적용의 합동으로 $`f\,s\equiv f\,s'`를 얻는다. 제거자에서 가족이 한 걸음 가면 합동 규칙의 가족 전제를 쓴다. 바인더는 트리에 그대로 남고 두 몸은 같은 바인더 아래에 있다. 두 경우 모두 한 걸음의 증명과 새 식에서 시작한 나머지 경로의 증명을 합성한다. 대입으로 식이 커져도 재귀 호출의 연료는 줄어든다.

_두 경로가 모두 성공한 경우._ 증거를 각각 $`A\equiv a`와 $`B\equiv b`라고 하자. 끝 트리가 같으면 Lean 등식으로 $`a`와 $`b`를 같은 식으로 바꾼다. 둘째 증거의 방향을 뒤집어 Trans로 잇고 $`A\equiv B`를 얻는다. 끝 트리가 다르거나 어느 한쪽이 아직 끝나지 않았다면 성공 증거를 만들 경우 자체가 없다. 이 논증은 바인더 아래에서 계산했거나 입력 타입 자체가 형성 검사를 통과하지 못해도 증명을 준다. 형성은 타입 규칙이 다루므로 9장에서는 그쪽에서 형성의 근거를 따로 얻어야 한다.

:::disclosure
Lean 4 형식화 · `Dep.Check.compare_sound`

동반 모듈 `DTBook.Demo.Ch08`이 `whnf`, `compare`, 그리고 증거 건전성 보조정리 `compare_sound`를 정의한다. [전체 증명 보기](lean/Ch08.html#compare_sound).
:::

# 8.6 연료와 세 응답 ok, mismatch, exhausted
%%%
tag := "ch08-v2-s6"
number := false
%%%

축약에서 연료는 순회가 밟을 수 있는 걸음의 수다. 한 걸음을 찾는 탐색은 현재 트리의 구조를 따른다. 계산 방정식을 적용할 수 있는 식을 축약 가능식이라 부른다. 이를 찾으려고 자식 여럿을 살펴볼 수 있지만 탐색 자체는 축약 걸음으로 세지 않는다. 축약 가능식을 찾으면 실제로 한 걸음 갈 때 연료를 하나 쓰고, 새 트리에서 다시 탐색한다. 검사에서는 같은 숫자를 다르게 쓴다. 안쪽의 타입 부여나 분류 호출에는 더 작은 한도를 넘긴다. 같은 규칙의 여러 전제는 각각 남은 한도를 사본으로 받는다. 연료 32는 전체 검사 시간이 32단위라는 뜻도, 규칙을 모두 합쳐 32번만 본다는 뜻도 아니다.

시작 예산을 잡으려면 손으로 적은 유도에서 가장 깊이 들어가는 전제와 비교에 필요한 축약 걸음을 세어 보자. 문맥을 확인하고 기대 타입을 분류하는 호출에도 여유를 둔다. 빈 문맥의 리터럴은 그런 호출이 적고 판독기의 의존 가지에는 더 많다. 성공할 것으로 예상한 예가 `exhausted`를 내면 한도를 키워 보고, 축약 중인 식이나 확인 중인 전제를 따로 살핀다. 계속 `exhausted`가 나오더라도 그 답은 주어진 한도 안에 특정 계산을 끝내지 못했다는 뜻이다. 이를 `mismatch`로 바꾸면 올바른 호출이 예산이 작다는 이유로 타입 오류처럼 보일 수 있다.

연료가 0이면 `infer`와 `check`는 빈 문맥의 리터럴에도 `exhausted`를 답한다. 축약은 연료가 0이어도 걸음을 밟지 않고 머리가 더 줄어들지 않는지 알아볼 수 있다. $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}`의 머리는 이미 곱이라서 머리 축약은 0에서도 성공한다. 그러나 $`\Pi z{:}\mathsf{Bool}.\,\mathsf{Bool}`와 비교하려면 정의역에서 한 걸음 가야 한다. 처음부터 같은 트리라면 어느 쪽도 축약하기 전에 성공하므로 0으로 충분하다. 이런 경계는 함수마다 무엇을 한 걸음으로 세는지에 따라 정해진다. 한 식을 따라가 보면 연료를 한꺼번에 세려고 할 때보다 차이가 잘 드러난다.

`mismatch`는 이 절차가 요청받은 검사에서 실패했다는 뜻이다. 머리를 드러냈는데 요구한 곱이 아닐 수도 있고, 비교에서 두 순회가 멈춘 뒤 서로 다른 트리가 남을 수도 있다. 선언적 규칙으로 타입을 유도할 수 있는 모든 항이 이 절차를 통과한다는 정리는 아직 없다. 그 정리와 별개로 두 응답의 동작은 다르다. 실패한 검사는 끝까지 수행했고, 예산을 소진한 탐색에는 현재 전략을 따라 할 일이 남아 있다.

평가 결과는 실행 한 번의 답을 보여 준다. `rfl`이나 `decide`로 Lean의 등식을 증명하면 기대 결과를 진술에 고정한다. 그 진술은 다른 증명의 전제가 될 수도 있다. 나중에 구현을 바꿔 응답이 `mismatch`에서 `ok`로 달라지면 등식 선언의 정교화가 실패한다. 이런 등식을 여러 개 모으면 구현의 구체적인 동작을 확인할 수 있다. 비교의 일반 성질에서는 입력과 연료가 임의이므로 보조정리 8.4의 논증이 필요하다.

# 8.7 Lean: 검사기를 함수로
%%%
tag := "ch08-v2-s7"
number := false
%%%

동반 모듈 `DTBook.Demo.Ch08`는 두 방향에서 같은 `E`를 쓴다. 아래 선언은 결과 타입을 보여 준다. 이 타입의 매개변수는 성공했을 때 실어 보낼 데이터의 종류다. 합성은 식을 돌려주고 검사는 `Unit`을 돌려주며, 비교는 변환 증거를 돌려준다. `ResultIllustration`은 `Result`의 생성자와 결과를 잇는 연산을 별도 이름으로 옮긴 것이다.

```lean -keep
namespace Dep.Check

inductive ResultIllustration (α : Type) where
  | ok (value : α)
  | mismatch
  | exhausted
  deriving DecidableEq, Repr

def ResultIllustration.bind (r : ResultIllustration α)
    (next : α → ResultIllustration β) :
    ResultIllustration β :=
  match r with
  | .ok a => next a
  | .mismatch => .mismatch
  | .exhausted => .exhausted

instance : Monad ResultIllustration where
  pure := .ok
  bind := ResultIllustration.bind

end Dep.Check
```

`deriving DecidableEq, Repr` 절은 Lean에 구현 두 가지를 만들라고 요청한다. `DecidableEq`는 등식의 성립 여부를 결정하는 절차를, `Repr`는 결과를 표시하는 방법을 준다. 성공 값에 대해서는 그 값의 타입이 제공하는 기능을 쓴다. `Result E`를 출력할 수 있는 것은 `E`가 `Repr`를 만들기 때문이다. 비교에서 `E`의 등식 결정 절차를 이용하면 `if h : a = b then … else …`를 쓸 수 있다. 참 가지에서 Lean은 `h`를 등식의 증거로 주므로 변환 증거의 끝점을 바꿔 쓸 수 있다. 거짓 가지에서는 서로 다르다는 증거가 된다. 여기서 다루는 것은 Lean 데이터의 등식이다. 객체언어에는 별도로 `Conv`가 있다. `Conv`에는 자동으로 얻는 결정 절차가 없다.

연료를 받는 구조적 재귀는 재귀 호출의 식이 입력보다 커질 수 있을 때 쓴다. 이 책에서는 변환의 결정 가능성을 증명하지 않는다. 연료에 한도를 두면 제한 없는 탐색이 계속될 경우에도 비교 절차가 응답을 돌려준다. β를 적용하면 인자가 여러 번 들어갈 수 있다. 따라서 새 식의 크기가 작아진다는 근거로 재귀를 정당화할 수 없다. 동반 파일의 `reduce`는 `next`에 한 걸음과 그 증거를 요청한다. `n+1`인 경우에는 `n`과 변환된 새 식을 넘겨 자신을 다시 부른다. 받은 증거를 첫 걸음의 증거와 잇는다. 아래 등식은 바로 이 가지를 보여 준다. 성공한 걸음은 부분타입에 담는다. 첫째 필드는 축약한 식이고 둘째 필드는 그 식으로 이어지는 변환이다. 실행 코드를 만들 때 Lean은 증명 필드를 지운다.

```lean -keep
namespace Dep.Check

example (deep : Bool) (n : Nat) (t : E) :
    reduce deep (n+1) t =
      match next deep t with
      | none => .ok ⟨t, .refl⟩
      | some ⟨u, h⟩ =>
          (reduce deep n u).bind
            (fun ⟨v, k⟩ => .ok ⟨v, .trans h k⟩) := by
  rw [reduce] <;> cases next deep t <;> rfl

end Dep.Check
```

`Result.bind`는 `ok`일 때만 그 값을 받아 다음 계산으로 진행한다. 나머지 두 생성자를 받으면 그대로 돌려준다. `instance : Monad Result` 선언은 결과를 잇는 데 Lean이 사용할 연산을 정한다. 여기서 `pure`는 성공 값을 `.ok`로 감싸고 `bind`는 `Result.bind`를 사용한다. `do` 블록에서 `let x ← e` 뒤에 `rest`가 오면 `Result.bind e (fun x => rest)`로 읽는다. 전제가 성공하지 못하면 그 응답을 그대로 돌려주고 블록이 끝난다. 위 증명에서는 3장에서 쓴 `<;>`로 전술을 잇는다. `rw [reduce]`가 남긴 목표마다 다음 걸음의 답으로 경우를 나누고, 각 경우에 `rfl`을 적용한다. 한 걸음을 찾는 `next`는 `E` 자체의 구조를 따라 재귀한다. 자식이 한 걸음 가면 합동 증거를 써서 바깥 생성자로 감싼다. 플래그가 순회의 범위를 고른다. `whnf`에서는 머리만 살피고 `compare`에서는 안쪽까지 간다.

`compare`의 등식에는 등식을 검사하는 두 자리가 모두 드러난다. 성공 값에 `Conv`를 담으면 `ok`를 돌려줄 때마다 Lean이 증거를 확인한다. 9장에서는 이 증거를 복원할 유도의 전제로 쓴다.

```lean -keep
namespace Dep.Check

example (fuel : Nat) (A B : E) :
    compare fuel A B =
      (if h : A = B then .ok ⟨h ▸ Conv.refl⟩
       else do
         let ⟨a, ha⟩ ← reduce true fuel A
         let ⟨b, hb⟩ ← reduce true fuel B
         if h : a = b then
           .ok ⟨.trans ha (.symm (h.symm ▸ hb))⟩
         else .mismatch) := rfl

example {c : Certificate A B}
    (h : compare fuel A B = .ok c) : Conv A B :=
  compare_sound h

end Dep.Check
```

축약을 거치는 경우 두 증거는 마지막에 얻은 같은 트리에서 만난다.

`inferCore`와 `checkCore`, `classify`를 하나의 `mutual` 블록에 쓴다. 블록 안의 각 `def`는 나머지 함수를 부를 수 있다. Lean은 블록 전체의 호출에서 재귀 인자가 줄어드는지 확인한다. 따라서 합성에서 검사로 바꾸었다가 합성으로 돌아와도 인자는 계속 작아져야 한다. 연료가 양수인 가지의 재귀적 타입 부여 호출에는 그 바로 앞 수를 넘긴다. 적용에서는 함수의 합성 답을 얻어 인자를 검사한다. 일반 검사에서는 합성 답을 얻어 기대 타입과 비교한다. 분류에서는 합성 답의 머리를 살핀다. 방향을 바꾸는 호출에 처음 받은 연료를 넘기면 그 호출에서 인자가 줄어드는 조건을 잃는다.

아래 두 등식은 방향이 바뀌는 자리를 보여 준다. 적용 가지는 `whnf`가 돌려준 곱을 저장한다. 그 곱을 `classify`에 넘기고, 드러난 정의역에서 인자를 검사한다. 람다 가지는 기대 타입에서 정의역을 읽고 그 정의역을 문맥에 추가해 몸을 검사한다. 두 경우 모두 드러난 식을 분류한다. 입력 타입과 글자 그대로 같더라도 같은 절차를 거친다. 바깥에서 호출하는 `infer`와 `check`는 먼저 `context`를 부른다. 문맥 검사가 성공한 뒤에만 핵심 함수를 실행한다.

```lean -keep
namespace Dep.Check

example (n : Nat) (Γ : List E) (f a : E) :
    inferCore (n+1) Γ (.app f a) = (do
      let F ← inferCore n Γ f
      let ⟨head, _⟩ ← whnf n F
      match head with
      | .pi A B =>
          let _ ← classify n Γ head
          let _ ← checkCore n Γ a A
          pure (inst B a)
      | _ => .mismatch) := rfl

example (n : Nat) (Γ : List E) (body F : E) :
    checkCore (n+1) Γ (.lam body) F = (do
      let _ ← classify n Γ F
      let ⟨head, _⟩ ← whnf n F
      match head with
      | .pi A B =>
          let _ ← classify n Γ head
          checkCore n (A :: Γ) body B
      | _ => .mismatch) := rfl

end Dep.Check
```

`#eval`은 닫힌 실행 가능 식을 계산해 출력한다. 비교 결과를 보려면 응답의 생성자만 표시해도 된다. 여기서는 합성이 출력 가능한 구문을 돌려준다. 두 호출은 같은 판독기를 받아 서로 다른 모드를 준다. 둘째 호출은 응답에 주석을 하나 더 붙인다.

```lean
namespace Dep

def readerSignature : E := .pi .bool (T (.var 0))

def checkedReaderCall (reader : E) : E :=
  .app (.app (.ann reader readerSignature) (.lit false))
    (.lit true)

def misannotatedReaderCall (reader : E) : E :=
  let immediate := .app (.ann reader readerSignature)
    (.lit true)
  .app (.ann immediate (T (.lit false))) (.lit true)

end Dep
```

두 유도를 모두 처리할 여유가 있는 한도를 주고 5장의 판독기를 합성해 보자.

```lean -keep
namespace Dep

#eval Check.infer 32 [] (checkedReaderCall read)
#eval Check.infer 32 [] (misannotatedReaderCall read)

example : Check.infer 32 [] (checkedReaderCall read) =
    .ok .bool := by decide

example : Check.infer 32 [] (misannotatedReaderCall read) =
    .mismatch := rfl

end Dep
```

첫 답은 `ok`와 `.bool`이고 둘째 답은 `mismatch`다. 잘못된 항에서도 안쪽 함수 자리의 판독기에는 올바른 주석을 붙였다. 그래서 주석 없는 람다에서 먼저 실패하지 않고 잘못된 주석을 확인하는 자리까지 합성이 진행된다. 아래는 8.5절의 실행에 그 안쪽 주석까지 적은 것이다. 안쪽 주석 때문에 β 전에 `Step.annErase`를 한 번 더 쓴다. `unfold f` 전술은 목표에서 지정한 정의를 그 몸으로 바꾼다. 호출과 판독기만 펼치면 보조 정의까지 전부 열지 않고도 적용할 실행 규칙이 드러난다. 마지막 적용이 막혔다는 증명에서는 `constructor`로 논리곱의 생성자를 적용한다. 그러면 두 주장이 각각 목표가 된다. 각 목표에서 값과 실행에 해당하는 생성자를 역전한다.

```lean -keep
namespace Dep

example : Steps (misannotatedReaderCall read)
    (.app (.lit true) (.lit true)) := by
  unfold misannotatedReaderCall
  apply Steps.head (.appFun .annErase)
  apply Steps.head (.appFun (.appFun .annErase))
  unfold read
  apply Steps.head (.appFun (.beta .lit))
  exact .head (.appFun .elimTrue) .refl

example (u : E) : ¬ Value (.app (.lit true) (.lit true)) ∧
    ¬ Step (.app (.lit true) (.lit true)) u := by
  constructor
  · intro h
    cases h
  · intro h
    cases h with
    | appFun h => cases h
    | appArg _ h => cases h

end Dep
```

응답의 주석에서 잘못된 비교를 쓰고 Ann과 바깥 Π-Elim을 다시 따라가 보자. 다른 전제는 기존 검사기로 처리한다. Lean의 `ctorIdx`는 필드를 보지 않고 생성자의 번호를 준다. 두 번호가 같으면 머리 축약을 건너뛴다.

```lean -keep
namespace Dep

def compareReaderRoots (fuel : Nat) (A B : E) :
    Check.Result Unit := do
  if A.ctorIdx == B.ctorIdx then
    pure ()
  else
    let ⟨a, _⟩ ← Check.whnf fuel A
    let ⟨b, _⟩ ← Check.whnf fuel B
    if a.ctorIdx == b.ctorIdx then pure () else .mismatch

def inferReplyWithRootShortcut (t : E) : Check.Result E :=
  match t with
  | .app (.ann reply A) arg => do
      let _ ← Check.classify 32 [] A
      let B ← Check.infer 32 [] reply
      let _ ← compareReaderRoots 32 B A
      let ⟨head, _⟩ ← Check.whnf 32 A
      match head with
      | .pi dom cod =>
          let _ ← Check.classify 32 [] head
          let _ ← Check.check 32 [] arg dom
          pure (inst cod arg)
      | _ => .mismatch
  | _ => .mismatch

#eval inferReplyWithRootShortcut
  (misannotatedReaderCall read)
example : inferReplyWithRootShortcut
    (misannotatedReaderCall read) = .ok .bool := rfl

end Dep
```

축약 전에 두 조건식의 생성자가 같으므로 이 경로는 `ok .bool`을 돌려준다. 위 실행 유도는 막힌 적용에서 끝난다.

이 검사기의 자연수 관련 경우는 [10.7절](chapter-10/index.html#ch10-v2-s7)에서 다룬다.

# 8.8 판독기 검사 따라가기
%%%
tag := "ch08-v2-s8"
number := false
%%%

이제 표의 첫째 행부터 유도를 채우고 나머지 행을 잇는다. $`F=\Pi b{:}\mathsf{Bool}.\,T(b)`와 $`f=(\mathsf{read}:F)`로 쓰자. 판독기 몸에서 조건은 $`b`이고 가족은 $`z.T(z)`다. $`b`가 이미 들어 있는 문맥을 $`z`까지 넣어 확장한 뒤 가족을 분류한다. 두 변수 자리는 역할이 다르다. 분기 대상은 판독기의 매개변수를 가리킨다. 가족에는 그 가족이 바인딩한 자리가 있다. 그 자리에 분기 대상을 대입하면 $`T(b)`를 얻는다. 각 가지의 인스턴스를 구할 때 열린 변수 $`b`를 계산할 필요는 없다.

$$`\dfrac{b{:}\mathsf{Bool}\vdash b\Leftarrow\mathsf{Bool}\quad
 b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z)\,\mathsf{type}_0\quad
 b{:}\mathsf{Bool}\vdash\mathsf{true}\Leftarrow T(\mathsf{true})\quad
 b{:}\mathsf{Bool}\vdash\mathsf{flip}\Leftarrow T(\mathsf{false})}
 {b{:}\mathsf{Bool}\vdash
 \mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}
 \Rightarrow T(b)}\ \textsf{Bool-Elim}`

트리의 첫째 전제에는 Var를 쓰고, 불 타입끼리 트리가 같으므로 Conv로 방향을 바꾼다. 둘째 전제의 가족에는 If의 합성 규칙을 쓴다. 참 가지 $`\mathsf{Bool}`의 합성 답은 $`\mathsf{U}_0`이다. 거짓 가지 $`\mathsf{Bool}\to\mathsf{Bool}`은 Π-Form으로 합성한 뒤 방향을 바꾸어 $`\mathsf{U}_0`에서 검사한다. 판독기의 참 가지에서는 Lit가 $`\mathsf{Bool}`을 주고, 비교에서는 변환의 If-True를 거꾸로 써서 $`T(\mathsf{true})`에 도착한다. 거짓 가지에서는 머리 축약으로 곱을 드러낸다. Π-Intro로 불 변수를 넣은 문맥에서 뒤집기 함수의 몸을 검사한다. 조건에는 Var를 쓴다. 두 응답 리터럴은 Lit를 쓴 뒤 방향을 바꾸면 $`\mathsf{Bool}`에서 검사된다.

트리가 같으므로 Conv를 한 번 더 써서 제거자 전체가 $`T(b)`에 맞는다고 판정한다. 이제 Π-Intro로 `read`를 $`F`에서 검사한다. $`F`는 $`b`만 들어 있는 더 작은 문맥에서 가족을 계산해 분류한다. 주석은 $`F`를 합성하므로 안쪽 적용의 왼쪽 위 전제가 생긴다. 그 적용의 결과 타입은 바깥 적용의 함수 타입이 된다. 아래 트리에는 도착점인 곱을 분류하는 두 전제를 모두 적었다. 둘 다 우주 층이 0이다.

$$`\dfrac{
 \dfrac{\vdash f\Rightarrow F\quad F\Downarrow_h F\quad\vdash F\,\mathsf{type}_0\quad
        \vdash\mathsf{false}\Leftarrow\mathsf{Bool}}
       {\vdash f\,\mathsf{false}\Rightarrow T(\mathsf{false})}\ \textsf{Π-Elim}
 \qquad T(\mathsf{false})\Downarrow_h(\mathsf{Bool}\to\mathsf{Bool})
 \qquad\vdash(\mathsf{Bool}\to\mathsf{Bool})\,\mathsf{type}_0
 \qquad\vdash\mathsf{true}\Leftarrow\mathsf{Bool}}
 {\vdash f\,\mathsf{false}\,\mathsf{true}\Rightarrow\mathsf{Bool}}\ \textsf{Π-Elim}`

두 리터럴 검사에는 Lit와 Refl을 쓴 Conv가 들어간다. 두 적용에서 대입하는 일도 빠질 수 없다. 첫 대입은 가족에 묶인 모드를 바꾼다. 둘째 대입은 화살표의 사용하지 않는 인자 바인더를 없애고 일정한 공역을 남긴다. 이 절차는 5.4절의 손 유도와 5.6절의 Lean 유도에 대응한다. 결과는 합성의 성공 응답이다. 9장에서는 앞서 손으로 만든 증명을 다시 가져오는 대신, 이 성공 응답에서 4–7장의 타입 규칙에 따른 `Has` 유도를 복원한다.

인자를 하나도 주지 않아도 두 방향의 차이를 볼 수 있다. 맨 판독기는 람다다. 빈 문맥에서 양수 연료로 합성하면 `mismatch`가 나온다. 반면 $`F`를 기대 타입으로 주면 검사에 성공한다. 또 다른 경계 사례는 $`\mathsf{U}_0:\mathsf{U}_0`이다. $`\mathsf{U}_0`를 $`\mathsf{U}_0`에서 검사하려면 $`\mathsf{U}_1`와 $`\mathsf{U}_0`을 비교해야 한다. 둘 다 머리에 우주가 드러나지만 층이 다르다. 이것은 이 항에 대한 검사기의 답이다. 선언적 규칙으로 자기 소속을 유도할 수 없다는 일반 정리에는 별도 논증이 필요하다.

```lean -keep
namespace Dep

#eval Check.infer 32 [] read
#eval Check.check 32 [] read readerSignature
#eval Check.infer 0 [] (checkedReaderCall read)

example : Check.infer 32 [] read = .mismatch := rfl
example : Check.check 32 [] read readerSignature =
    .ok () := rfl
example : Check.infer 0 [] (checkedReaderCall read) =
    .exhausted := rfl
example : Check.check 32 [] (.univ 0) (.univ 0) =
    .mismatch := rfl

end Dep
```

가정이 있는 문맥에서도 검사기는 같은 규칙을 쓴다. 열린 $`p:\mathsf{Packet}`를 받는 정리 6.3의 소비자는 사영으로 응답 타입을 합성할 수 있다. 몸 안에서 $`\mathsf{snd}\ p`는 $`T(\mathsf{fst}\ p)`를 합성한다. 같은 태그를 대상으로 하는 제거자는 명시된 가족을 써서 함수 타입을 합성한다. 태그 자체를 실행할 수 없어도 그 함수의 정의역과 응답 타입이 맞는다. 정리 7.3의 열린 문맥에서는 새 쌍을 $`\mathsf{Packet}`에서 검사한다. 태그 $`c`를 넣으면 둘째 성분에 필요한 타입이 $`T(c)`로 정해진다. $`h`의 증거 타입을 읽어서 응답을 $`T(b)`에서 $`T(c)`로 수송한다. 두 예에서 가족에 무엇을 넣을지 구문에 드러난다.

아래에는 소비자의 구문을 직접 적었다. 둘째 예에서는 가장 최근에 넣은 응답과 동일성 증거가 앞에 오고, 도착 모드와 출발 모드가 뒤따른다.

```lean -keep
namespace Dep

def checkerConsumerExample : E :=
  .lam (.app
    (.elim (arr (T (.var 0)) .bool) (.fst (.var 0))
      (.lam (.var 0)) (.lam (.app (.var 0) (.lit true))))
    (.snd (.var 0)))

example : Check.check 32 [] checkerConsumerExample
    (arr Packet .bool) = .ok () := rfl

example : Check.check 32
    [T (.var 2), .id .bool (.var 1) (.var 0), .bool, .bool]
    (moveReply (.var 2) (.var 1) (.var 0)) Packet =
      .ok () := rfl

end Dep
```

*단계별 추적: 태그와 응답 타입이 축약 뒤에만 만나는 의존 쌍 검사하기.* 저장된 태그는 리터럴 $`\mathsf{true}`인 반면 응답은 아직 줄이지 않은 회로 $`m`에서 만들어진 패킷 $`\langle\mathsf{true},\,(\mathsf{read}:F)\ m\rangle`을 $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`에서 검사하는 과정을 따라가 보자.

1. *목표 분류와 Σ 머리 드러내기:* `checkCore`는 `.univ 0`에서 `Packet`을 분류하고 `Packet`에 `whnf`를 호출하며, 걸음 0번 만에 증거 `Conv.refl`과 함께 `.sigma .bool (T (.var 0))`에서 멈춘다.
2. *태그 검사와 가족 인스턴스화:* `checkCore`는 첫째 성분 `.lit true`를 `.bool`에서 검사한 뒤(`Lit`가 `.bool`을 합성하고 `compare`가 같은 트리 빠른 분기로 통과함), 바로 그 첫째 성분에서 가족을 인스턴스화해 `inst (T (.var 0)) (.lit true) = T (.lit true)`를 만든다.
3. *방향 전환과 양방향 `compare`:* `(.app (.ann read F) m)`을 `T (.lit true)`에서 검사하는 호출은 `Conv`로 넘어간다. `classify`가 `T (.lit true) : .univ 0`을 검증하고, `inferCore`가 판독기 호출에서 `T m`을 합성하며, `compare`가 `T m`과 `T (.lit true)`를 넘겨받는다. 두 구문 트리가 다르므로 `reduce true`는 `T m`에서 두 걸음(`m`을 `true`로, 이어서 `T(true)`를 `Bool`로)을 밟아 증거 `ha : Conv (T m) .bool`을 얻고 `T (.lit true)`에서 한 걸음을 밟아 `hb : Conv (T (.lit true)) .bool`을 얻은 뒤, `.bool`에서 `Conv.trans ha (.symm hb)`로 두 증거를 잇는다. 연료가 `1`이면 두 걸음이 필요한 왼쪽 경로가 예산을 다 써 `.exhausted`를 내고, 연료가 `2`이면 `compare`가 성공한다.

```lean -keep
namespace Dep

example : Check.compare 1 (T m) (T (.lit true)) =
    .exhausted := rfl

example : (∃ c, Check.compare 2 (T m) (T (.lit true)) =
    .ok c) := ⟨_, rfl⟩

example : Check.check 32 []
    (.pair (.lit true)
      (.app (.ann read readerSignature) m)) Packet =
    .ok () := rfl

end Dep
```

보조정리 8.4로 비교의 건전성을 보였다. 이제 남은 질문은 검사기의 성공 답에서 유도를 얻을 수 있느냐다. 문맥이 적형이라는 증거와 목표 타입을 분류한 증거도 얻어야 한다. 9장은 성공한 응답으로부터 유도를 얻는 방향을 증명한다. 완전성이나 제한 없는 변환 절차의 종료는 이 장의 범위를 벗어난다. 평가에 의한 정규화라는 별도의 방법도 있다. 의미 영역에서 계산한 값을 다시 구문으로 읽어 비교하는 방법이다. 구현 예와 값을 읽어 낼 때 중립 식이 하는 일은 Christiansen의 [§5, 21–25쪽](https://davidchristiansen.dk/tutorials/implementing-types-hs.pdf#page=21)에 나온다.

*단계별 해설: 평가에 의한 정규화(`eval`로 클로저 만들기와 새 레벨 아래의 `quote`).* 구문 축약(`reduce true`)을 되풀이하면 `inst` 걸음마다 de Bruijn 트리를 순회하며 인덱스를 밀어 올려야 한다. Lean 4와 Agda를 비롯한 실제 커널·정교화기는 *평가에 의한 정규화(Normalization by Evaluation, NbE)* 로 반복적인 인덱스 이동을 피한다. NbE는 정규화를 `eval`(de Bruijn *인덱스*를 쓰는 구문에서 의미 영역 `Val`로 평가)과 `quote`(`Val`에서 바인더 깊이 `l`의 de Bruijn *레벨*을 거쳐 정규형 구문으로 되읽기) 두 단계로 나눈다.

1. *의미론적 클로저와 중립 척추(`eval ρ t`):* λ 본체에 곧바로 치환하는 대신 `eval ρ (.lam b)`는 본체와 의미 환경 `ρ : List Val`을 묶은 *클로저* `vlam ρ b`를 만들고, 열린 변수에 막힌 제거 구문들은 가장 가까운 바인더에서 바깥으로 세는 대신 *문맥의 뿌리에서 안쪽으로* 세는 *de Bruijn 레벨* `k`를 지닌 *중립* 값 `vneu`(`nvar k`, `napp n v`)로 쌓아 둔다.
2. *인덱스 이동 없는 되읽기(`quote l v`):* 바인더 깊이 `l`에서 `vlam ρ b`를 구문으로 되읽을 때, `quote`는 레벨 `l`짜리 새 중립 변수 `x_l = vneu (nvar l)`을 만들어 `x_l :: ρ`에서 `b`를 평가한 뒤 `quote (l + 1) …` 바깥에 `.lam`을 감싼다. 레벨 `k`는 문맥의 뿌리에 고정되어 있으므로 안쪽 바인더 `l + 1, l + 2, …`로 들어가도 `k`가 절대 바뀌지 않아 의미 환경에는 `ren Nat.succ`이 전혀 필요 없다! 오직 `quote l`이 변수 잎 `vneu (nvar k)`에 닿을 때만 레벨 `k`를 de Bruijn 인덱스 `l - k - 1`로 되돌린다.
3. *두 바인더를 가로지르는 단계별 추적:* de Bruijn 인덱스로 `.lam (.lam (.app (.lam (.var 2)) (.var 0)))`라 적히는 $`t = \lambda x.\,\lambda z.\,(\lambda y.\,x)\ z`를 보자(`λy` 안에서 `#0`은 `y`, `#1`은 `z`, `#2`는 `x`이다). `l = 0`에서 시작하면 `eval [] t`는 `vlam [] (.lam …)`을 돌려준다. 바깥 `quote 0`이 `x₀ = vneu (nvar 0)`을 넣고(`l`은 `1`이 됨), 안쪽 `quote 1`이 `z₁ = vneu (nvar 1)`을 넣는다(`l`은 `2`, 환경은 `[z₁, x₀]`). `(.lam (.var 2))`를 평가하면 `[z₁, x₀]`을 포착한 클로저가 되고, 이를 `z₁`에 적용하면 환경이 `[z₁, z₁, x₀]`으로 확장되어 `.var 2`가 트리 순회 없이 단번에 `x₀ = vneu (nvar 0)`을 조회한다. 마지막으로 `quote 2 (vneu (nvar 0))`이 인덱스 `2 - 0 - 1 = 1`을 계산해 `.lam (.lam (.var 1))`($`\lambda x.\,\lambda z.\,x`)을 돌려준다. 타입 지향 NbE에서는 타입이 $`\Pi x{:}A.\,B`인 *모든* 값 `v`를 `.lam (quote (l + 1) (vapp v x_l))`로 되읽어 η 정규형($`f \mapsto \lambda x.\,f\,x`)까지 한꺼번에 얻는다.

```lean -keep
namespace NbEWalkthrough

inductive Tm where
  | var (i : Nat)
  | lam (b : Tm)
  | app (f a : Tm)
  deriving DecidableEq, Repr

mutual
  inductive Neu where
    | nvar (lvl : Nat)
    | napp (fn : Neu) (arg : Val)

  inductive Val where
    | vneu (n : Neu)
    | vlam (env : List Val) (body : Tm)
end

def eval : Nat → List Val → Tm → Option Val
  | 0, _, _ => none
  | _ + 1, ρ, .var i => ρ[i]?
  | _ + 1, ρ, .lam b => some (.vlam ρ b)
  | n + 1, ρ, .app f a => do
      let vf ← eval n ρ f
      let va ← eval n ρ a
      match vf with
      | .vlam ρ' b => eval n (va :: ρ') b
      | .vneu neu => some (.vneu (.napp neu va))

mutual
  def quote : Nat → Nat → Val → Option Tm
    | 0, _, _ => none
    | n + 1, l, .vneu neu => quoteNeu n l neu
    | n + 1, l, .vlam ρ b => do
        let vb ← eval n (.vneu (.nvar l) :: ρ) b
        let tb ← quote n (l + 1) vb
        some (.lam tb)

  def quoteNeu : Nat → Nat → Neu → Option Tm
    | 0, _, _ => none
    | _ + 1, l, .nvar k => some (.var (l - k - 1))
    | n + 1, l, .napp fn arg => do
        let tf ← quoteNeu n l fn
        let ta ← quote n l arg
        some (.app tf ta)
end

def nbe (fuel : Nat) (t : Tm) : Option Tm := do
  let v ← eval fuel [] t
  quote fuel 0 v

example : nbe 8 (.lam (.app (.lam (.var 0)) (.var 0))) =
    some (.lam (.var 0)) := rfl

example :
    nbe 8 (.lam (.lam (.app (.lam (.var 2)) (.var 0)))) =
      some (.lam (.lam (.var 1))) := rfl

end NbEWalkthrough
```

연습 8.1에서는 주석 붙은 판독기 호출의 선언적 유도를 만들고 검사기 실행과 대조한다. 연습 8.2와 8.3에서는 비교 결과를 먼저 예측한 뒤 Lean을 실행한다. 과제 8.4에서는 쌍으로 펼쳐 `Packet`에서 검사하는 전송 구문을 추가한다. 과제 8.5에서는 같은 명세를 불 부정에 적용한다. 두 과제의 일반 등식은 모든 문맥과 예산에서 검사 결과를 보존한다. 실행 예로 특정 입력에서 그 등식이 요구하는 결과를 확인할 수 있다.

::::proofExercise
*칠판 연습 8.1 (주석 없는 `(λx. x) true`가 두 모드 모두에서 실패하는 이유).* `Check.infer 8 [] (.app (.lam (.var 0)) (.lit true))`와 `Check.check 8 [] (.app (.lam (.var 0)) (.lit true)) .bool`을 각각 추적하여 바깥 적용에 기대 타입 `.bool`을 주어도 여전히 실패하는 이유를 설명하고, 합성이 `.ok .bool`을 돌려주게 만드는 최소 `E.ann` 위치를 적어라.

:::disclosure
증명 개요

1. `infer`에서 `.app f a`는 곧바로 함수 `f = .lam (.var 0)`에 대해 `inferCore`를 호출한다. 맨 `.lam`에는 합성 규칙이 없으므로 `inferCore`가 `.mismatch`를 돌려주고 `Result.bind`가 이를 적용 바깥으로 전파한다.
2. 목표 `.bool`에 대한 `check`에서 `.app`은 전용 검사 절이 없으므로 `checkCore`가 방향 전환 규칙으로 넘어가 `.bool`을 분류한 뒤 `.app (.lam (.var 0)) (.lit true)`에 `inferCore`를 호출한다. `.bool`은 함수의 미지 정의역이 아니라 *공역*만 제약하므로, 똑같이 맨 람다에서 `.mismatch`에 부딪힌다.
3. 함수 자리에 주석을 둔 `.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)`에서는 `Ann`이 `.lam (.var 0)`을 `arr .bool .bool`에 대한 검사 모드로 전환해 전체 적용이 `.ok .bool`을 합성한다.
:::
::::

# 8.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch08-v2-s9"
number := false
%%%

다음 구성 요소로 걸음의 한도를 정하고, 두 방향의 함수를 연결하고, 구체적인 실행 결과를 표시했다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * 연료를 받는 구조적 재귀
  * 구문 인자가 커져도 연료를 하나 줄여 재귀 호출한다.
  * 8.7
*
  * `mutual` 정의
  * 서로 호출하는 함수를 한 블록에 두고 함수 사이의 호출에서도 재귀 인자가 줄어드는지 확인한다.
  * 8.7
*
  * `Result`의 `ok`, `mismatch`, `exhausted`
  * 성공할 때만 값을 싣고, 실패한 검사와 끝나지 않은 탐색을 구분한다.
  * 8.7
*
  * `if h : a = b then … else …`
  * 결정 절차로 등식을 검사하고 각 가지 안에서 쓸 증거에 이름을 준다.
  * 8.7
*
  * `deriving DecidableEq, Repr`
  * 필드에서 지원하는 등식 검사와 출력용 표현을 자동으로 만든다.
  * 8.7
*
  * `instance : Monad Result`
  * 여러 응답을 잇는 연산과 성공 값을 감싸는 연산을 Lean에 알려 준다.
  * 8.7
*
  * `do`와 `let … ← …`
  * 성공한 전제의 값에 이름을 붙이고 처음 받은 실패나 연료 소진을 그대로 돌려준다.
  * 8.7
*
  * `unfold`
  * 목표에서 지정한 정의를 그 몸으로 바꾼다.
  * 8.7
*
  * `constructor`
  * 목표 타입의 생성자를 적용하고 필요한 필드를 각각 새 목표로 만든다.
  * 8.7
*
  * `#eval`
  * 실행 가능한 Lean 코드를 돌리고 결과를 표시한다.
  * 8.7
:::

연습 시트와 과제 시트, 해답은 별도의 Lean 파일로 이 장 아래 패널에서 제공한다.

두 방향을 구별하고 타입 주석으로 연결하는 방식은 Löh·McBride·Swierstra의 [§§2.3–2.4, 1004–1007쪽](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=4)을 따른다. 규칙을 적용하는 절차에 사용자가 주석으로 단서를 주는 방식은 _The Hitchhiker's Guide to Logical Verification_ §10.6, 148–150쪽에서도 볼 수 있다. 그곳에서는 반복문 불변식이 검증 조건 생성기를 이끈다.
