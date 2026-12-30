-- English SHA-256: 48bfb1377081d3864ad123199cd2f14f34ba039bc7a9677d546e3ee9b4034e71
-- Terminology SHA-256: 496d00462400977337e626f9829fb1b30bdb9acf5169a1a4466c23d8ea75f803
import VersoManual
import DTBook.Disclosure
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch05
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "의존 함수" =>
%%%
tag := "ch05"
file := "chapter-05"
number := false
%%%

:::chapterGuide
*이 장에서.* 의존 곱과 가족을 명시한 의존 제거자를 도입하고, 신호 판독기에 타입을 붙이며, 치환이 타입 안까지 닿는 방식을 살펴본다.

*선수 지식.* 4장(우주, 적형 문맥, 변환).

*이어지는 내용.* 6장에서는 모드와 응답을 의존 쌍으로 함께 묶는다.
:::

*Lean 4* · [DTBook.Lang.Dep](lean/Dep.html) · [DTBook.Lang.DepMeta](lean/DepMeta.html) (치환) · [DTBook.Demo.Ch05](lean/Ch05.html) (반례) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [의존 곱](glossary/index.html#term-dependent-product)
  * $`\Pi x{:}A.\,B`
  * 공역 $`B`가 입력 매개변수 $`x : A`를 언급할 수 있는 함수 타입
  * [§5.1](chapter-05/index.html#ch05-v2-s1)
*
  * [제거자](glossary/index.html#term-eliminator)
  * `E.elim`
  * 명시한 타입 가족을 각 가지에 특수화해 불 값을 사용하는 원리
  * [§5.3](chapter-05/index.html#ch05-v2-s3)
*
  * [모티브](glossary/index.html#term-motive)
  * $`z.P`
  * 각 가지와 분기 대상의 기대 타입을 지정하기 위해 제거자가 지니는 타입 가족
  * [§5.3](chapter-05/index.html#ch05-v2-s3)
*
  * [동시 치환](glossary/index.html#term-simultaneous-substitution)
  * `inst B a`
  * 항과 의존 결과 타입 양쪽에 인자를 한 번에 대입하는 단일 패스 치환
  * [§5.7](chapter-05/index.html#ch05-v2-s7)
:::

응답에 인자를 적용해도 되는 때는 언제일까? 신호 판독기는 질의 모드에서 호출할 수 있는 응답을 돌려준다. 판독기에 의존 곱 타입을 부여하고 그 유도를 만든 뒤, 호출할 때 인자를 결과 타입에 치환한다.

# 5.1 결과 타입이 입력에 의존하는 이유
%%%
tag := "ch05-v2-s1"
number := false
%%%

판독기는 두 모드 중 하나로 응답한다. 즉시 모드의 응답은 불 값 $`\mathsf{true}`다. 질의 모드의 응답은 함수 $`\mathsf{flip}`이고, 호출자는 $`(\mathsf{read}\ \mathsf{false})\ \mathsf{true}`처럼 그 함수에 다음 신호를 넣을 수 있다. 호출자가 응답을 바르게 쓰는 것은 자신이 어느 모드를 요청했는지 알기 때문이다. 즉시 모드의 응답에 같은 일을 하면 함수 자리에 불 값이 와서 $`\mathsf{true}\ \mathsf{true}`가 실행된다. 이것은 3장에서 말한 막힌 항이다.

가장 먼저 떠오르는 프로그램 $`\lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip}`은 1부의 조건식 규칙이 거부한다. 이 규칙은 두 가지가 같은 타입이기를 요구하는데, 두 가지의 타입은 $`\mathsf{Bool}`과 $`\mathsf{Bool}\to\mathsf{Bool}`로 다르고 둘 다 맞는 단순 타입 $`\mathsf{Bool}\to A`는 없다. 단순 타입에는 항이 들어 있지 않아서 $`b`를 언급할 수 없고, 따라서 어느 가지를 골랐는지도 말할 수 없다. 올바른 결과 타입 $`T(b)`는 4장에서 이미 썼다. 아직 없는 것은 결과 타입이 자기 인자 $`b`에 대한 $`T(b)`인 함수의 타입, 곧 의존 곱 $`\Pi b{:}\mathsf{Bool}.\,T(b)`이다.

판단 $`\Gamma\vdash f:\Pi x{:}A.\,B`는 이렇게 읽는다. $`A`의 모든 원소 $`a`에 대해, $`f`를 $`a`에 적용한 결과는 $`B`에서 $`x` 자리에 $`a`를 넣은 타입의 원소다. 변수 $`x`는 $`B` 안에서 묶인다. 결과 타입이 인자를 언급할 수 있도록 인자에 이름을 붙인 것이다. 판독기에서는 모든 모드 $`q`에 대해 $`\mathsf{read}\ q`가 $`T(q)`의 원소다. 변환을 거치면 $`q=\mathsf{true}`일 때 이 타입은 $`\mathsf{Bool}`이 되고, $`q=\mathsf{false}`일 때는 $`\mathsf{Bool}\to\mathsf{Bool}`이 된다. 호출자가 모드를 안다면, 이 타입은 응답으로 무엇을 해도 되는지 알려 준다.

이 항을 쓰려면 결과 타입이 조건에 의존할 수 있는 조건식이 필요하다. 이를 $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e`로 쓴다. 계산 방식은 $`\mathsf{if}`와 같지만 *가족* $`z.P`를 함께 적는다. 가족에서 $`z`는 조건의 값을 나타내고, $`P`에는 이 변수가 나타날 수 있다. 가족을 $`z.T(z)`로 잡으면 판독기는 다음과 같다.

$$`\mathsf{read}=\lambda b.\,\mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}`

*예 5.1.* 실행은 2장과 같은 값 호출이다. β 단계 전에 함수를 먼저, 이어서 인자를 값이 될 때까지 계산한다. $`\mathsf{true}`는 이미 값이므로 $`\mathsf{read}\ \mathsf{true}`는 곧바로 β 단계를 밟는다.

$$`\mathsf{read}\ \mathsf{true}\ \to_v\ \mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}\ \to_v\ \mathsf{true}`

β 단계는 조건 $`b`를 $`\mathsf{true}`로 바꾼다. 가족의 $`z`는 다른 변수이고 두 가지에는 자유 변수가 없으므로 그 밖에는 바뀌는 것이 없다. 두 번째 단계는 첫 번째 가지를 고른다.

*예 5.2.* 질의 모드의 호출자는 응답에 신호 $`\mathsf{true}`를 적용한다.

$$`\begin{aligned}(\mathsf{read}\ \mathsf{false})\ \mathsf{true}&\to_v(\mathsf{case}\ \mathsf{false}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\\&\to_v\mathsf{flip}\ \mathsf{true}\\&\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\\&\to_v\mathsf{false}\end{aligned}`

바깥쪽 적용은 함수 자리가 값이 아닌 동안 β 단계를 밟을 수 없다. 그래서 처음 두 단계는 함수 자리 안에서 일어난다. $`\mathsf{read}\ \mathsf{false}`의 β 단계와 두 번째 가지의 선택이다. 마지막 두 단계는 2장에서 본 $`\mathsf{flip}\ \mathsf{true}`의 β 단계와 조건식 단계다. 두 실행 모두 가족을 계산하지 않는다. 조건을 계산한 뒤 고른 가지만 실행한다. 가족은 타입 검사기만 쓴다.

# 5.2 의존 곱의 규칙
%%%
tag := "ch05-v2-s2"
number := false
%%%

아래의 형성 규칙 Π-Form은 4.3절에서 이미 나왔다. 거기서는 화살표 $`\mathsf{Bool}\to\mathsf{Bool}`의 우주를 정하는 데 썼다. 정의 5.1은 이 규칙을 함수를 만들고 적용하는 두 규칙과 함께 다시 진술한다. 새로운 점은 둘째 전제로, 이 전제 덕분에 $`B`에 $`x`가 나타날 수 있다.

*정의 5.1 (의존 곱).* 곱 $`\Pi x{:}A.\,B`에서 변수 $`x`는 $`B` 안에서 묶이고, 추상화 $`\lambda x.\,b`에서는 $`b` 안에서 묶인다. λ 추상화에는 인자의 타입 주석이 없다. 타입 규칙은 형성, 도입, 제거의 세 가지다.

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash B:\mathsf{U}_j}{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_{\max(i,j)}}\;\Pi\textsf{-Form}\qquad\dfrac{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash b:B}{\Gamma\vdash\lambda x.\,b:\Pi x{:}A.\,B}\;\Pi\textsf{-Intro}`

$$`\dfrac{\Gamma\vdash f:\Pi x{:}A.\,B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B[a/x]}\;\Pi\textsf{-Elim}`

적용의 실행은 2장과 같다. 변환은 $`(\lambda x.\,b)\,a\equiv b[a/x]`를 포함하고, 세 생성자 모두에 대해 합동이다(4장).

$$`\dfrac{f\to_v f'}{f\,a\to_v f'\,a}\;\textsf{App-Fun}\qquad\dfrac{v\ \text{value}\qquad a\to_v a'}{v\,a\to_v v\,a'}\;\textsf{App-Arg}\qquad\dfrac{v\ \text{value}}{(\lambda x.\,b)\,v\to_v b[v/x]}\;\beta`

Π-Form의 두 번째 전제는 늘린 문맥 $`\Gamma,x{:}A`에서의 판단이다. 이 덕분에 $`B`가 $`x`를 언급할 수 있다. 곱의 레벨은 두 레벨 중 큰 쪽이다. 판독기에서는 둘 다 $`0`이므로 $`\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_0`이다.

Π-Intro는 가정 $`x{:}A`를 빌려 그 아래에서 본문을 검사하고, $`x`를 묶으면서 그 가정을 해소한다. 첫 번째 전제는 곱 전체가 타입이라고 요구한다. 추상화에는 타입 주석이 없으므로, 이 전제가 없으면 $`A`가 타입인지도, 모든 $`x`에 대해 $`B`가 타입인지도 검사할 곳이 없다.

Π-Elim은 2장에 없던 새 규칙이다. 풀어 읽으면 이렇다. (1) $`f`가 $`A`의 모든 $`x`에 대해 $`B`의 원소를 돌려주고 (2) $`a`가 $`A`의 원소이면, $`f\,a`는 $`B`에서 $`x` 자리에 인자 $`a`를 넣은 타입의 원소다. 적용의 결과 타입은 함수의 타입에서 그대로 읽어 내는 것이 아니라, 그 타입과 인자로 계산한다. 치환이 없으면 무엇이 잘못되는지는 5.7절에서 보인다.

곱은 일반화된 화살표로 볼 수도 있다. 4장의 화살표 $`A\to B`는 $`B`에 $`x`가 나타나지 않는 곱이다. 이름 표기에서는 $`B[a/x]=B`이므로 Π-Elim은 2장의 적용 규칙이 되고, Π-Intro는 정의역 검사를 명시한 λ 규칙이 된다. de Bruijn 인덱스로 쓰면 $`A\to B`는 $`B`의 자유 인덱스를 모두 하나씩 올린 식을 공역으로 하는 곱이다. 그래야 $`B`가 새로 묶인 변수를 보지 않는다. 이 공역에 실제 인자를 넣으면 인덱스가 다시 내려가 원래 타입 $`B`가 나온다(5.9절). $`B`에 자유 변수가 있으면 두 관점이 갈린다. 올린 공역을 그대로 베끼면 틀린다는 것을 5.7절에서 본다.

# 5.3 타입이 다른 가지
%%%
tag := "ch05-v2-s3"
number := false
%%%

*정의 5.2 (Bool의 의존 제거).* 제거자 $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e`는 $`P` 안에서만 $`z`를 바인딩한다. 타입 규칙은 다음과 같다.

$$`\dfrac{\Gamma,z{:}\mathsf{Bool}\vdash P:\mathsf{U}_i\qquad\Gamma\vdash q:\mathsf{Bool}\qquad\Gamma\vdash t:P[\mathsf{true}/z]\qquad\Gamma\vdash e:P[\mathsf{false}/z]}{\Gamma\vdash\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e:P[q/z]}\;\textsf{Bool-Elim}`

실행은 조건을 먼저 계산하고 그다음에 가지를 고른다.

$$`\dfrac{q\to_v q'}{\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ \mathsf{case}\ q'\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e}\;\textsf{Case-Cond}`

$$`\dfrac{}{\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ t}\;\textsf{Case-True}\qquad\dfrac{}{\mathsf{case}\ \mathsf{false}\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ e}\;\textsf{Case-False}`

변환은 두 선택을 등식으로 포함하고, 가족을 포함한 네 구성 요소 모두에 대해 합동이다(4장).

Bool-Elim을 풀어 읽으면 이렇다. (1) $`P`가 모든 불 값 $`z`에 대해 타입이고 (2) $`q`가 불 값이며 (3) $`t`가 $`P`가 $`\mathsf{true}`에 대해 주는 타입의 원소이고 (4) $`e`가 $`P`가 $`\mathsf{false}`에 대해 주는 타입의 원소이면, 제거자는 $`P`가 $`q`에 대해 주는 타입의 원소다. 각 가지는 가족의 자기 인스턴스에 대해 검사하므로 가지마다 타입이 달라도 된다. 결론에 조건이 남는 것은, 열린 $`q`에서는 어느 가지가 실행될지 아직 아무도 모르기 때문이다.

가족 안이나 가지 안을 계산하는 실행 규칙은 없으므로, 고르지 않은 가지는 실행되지 않는다. 1부의 조건식은 상수 가족인 특수한 경우다. $`P=A`에 $`z`가 나타나지 않아도 첫 번째 전제는 $`z`로 늘린 문맥에서 $`A`가 타입이기를 요구한다. 그리고 가족의 세 인스턴스가 모두 $`A`이므로, 옛 규칙처럼 두 가지와 결론의 타입이 모두 $`A`다.

:::annotatedFormula
의존 함수 적용과 불 의존 제거 규칙의 구조 해부

$$`\dfrac{\overbrace{\Gamma \vdash f : \Pi x{:}A.\,B}^{\text{1. dependent function}} \quad \overbrace{\Gamma \vdash a : A}^{\text{2. argument}}}{\Gamma \vdash f\,a : \underbrace{B[a/x]}_{\text{3. substituted codomain}}}\;\Pi\textsf{-Elim} \qquad \dfrac{\Gamma,z{:}\mathsf{Bool} \vdash P : \mathsf{U}_i \quad \Gamma \vdash q : \mathsf{Bool} \quad \overbrace{\Gamma \vdash t : P[\mathsf{true}/z] \quad \Gamma \vdash e : P[\mathsf{false}/z]}^{\text{4. branch-specialized motive}}}{\Gamma \vdash \mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t \mid \mathsf{false}\Rightarrow e : P[q/z]}`

* *1 & 2. 정의역 확인:* $`f`가 $`A` 위의 의존 곱 타입을 가지고 인자 $`a`가 $`A`에 속함을 확인한다.
* *3. 공역 인스턴스화:* 묶인 매개변수 $`\#0`을 $`a`로 바꾸고 바깥 인덱스를 하나씩 내리는 `inst B a`($`B[a/x]`)를 계산한다.
* *4. 모티브 특수화:* `true` 가지와 `false` 가지를 각각 `inst P (.lit true)`, `inst P (.lit false)`로 검사하고 전체 `case`의 타입으로 `inst P q`를 돌려준다.
:::

*표 5.1 (단순 함수·조건식 vs 의존 곱·의존 제거자).*

:::table +header
*
  * 비교 항목
  * 단순 화살표와 조건식(1부)
  * 의존 곱과 의존 제거자(5장)
*
  * 함수 타입
  * $`A \to B` (공역이 인자를 언급할 수 없음)
  * $`\Pi x{:}A.\,B` (`E.pi A B`, 공역이 `#0`을 바인딩)
*
  * 적용 결과 타입
  * 고정된 정적 공역 $`B`
  * 인자를 치환한 공역 $`B[a/x]` (`inst B a`)
*
  * 분기 구문
  * $`\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e` (단일 공유 타입 $`A`)
  * $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \cdots` (`E.elim P q t e`)
*
  * 가지별 의무
  * $`t : A` 및 $`e : A`
  * $`t : P[\mathsf{true}/z]` 및 $`e : P[\mathsf{false}/z]`
:::

# 5.4 판독기의 타입 유도
%%%
tag := "ch05-v2-s4"
number := false
%%%

*정리 5.3 (판독기의 타입).* 모든 문맥 $`\Gamma`와 모든 항 $`q`에 대해, $`\Gamma\vdash q:\mathsf{Bool}`이면 $`\Gamma\vdash\mathsf{read}\ q:T(q)`이다.

이 진술에는 $`\Gamma`에 대한 전제가 없다. 변수 규칙은 문맥에서 타입을 찾지만 문맥 전체가 적형인지는 확인하지 않는다. 적형성은 4장의 별도 판단 `WF`가 판단한다. 따라서 이 정리는 모든 문맥에서 성립하고, 특히 적형 문맥에서 성립한다. 유도가 우리가 뜻하는 프로그램을 설명하는 것은 적형 문맥에서뿐이다.

*증명 전략.* 네 단계로 아래에서 위로 유도를 조립한다. (1) 곱 $`\Pi b{:}\mathsf{Bool}.\,T(b) : \mathsf{U}_0`을 형성하고, (2) `Has.conv`로 각 가지를 특수화된 모티브 $`T(\mathsf{true})`와 $`T(\mathsf{false})`에 맞추며, (3) `Bool-Elim`으로 `case` 본문에 타입을 준 뒤, (4) `Π-Intro`로 묶고 `Π-Elim`으로 $`q`에서 인스턴스화한다.

*증명.* (1) 타입. $`\Gamma,b{:}\mathsf{Bool}`에서 변수 규칙으로 $`b:\mathsf{Bool}`이고, 정리 4.3으로 $`T(b):\mathsf{U}_0`이다. $`\mathsf{Bool}:\mathsf{U}_0`이므로 Π-Form에서 $`\Gamma\vdash\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_{\max(0,0)}=\mathsf{U}_0`을 얻는다.

(2) $`\Gamma,b{:}\mathsf{Bool}`에서의 가지. $`\mathsf{true}:\mathsf{Bool}`, $`\mathsf{Bool}\equiv T(\mathsf{true})`(정리 4.3과 대칭성), $`T(\mathsf{true}):\mathsf{U}_0`이므로 변환 규칙에서 $`\mathsf{true}:T(\mathsf{true})`를 얻는다. 거짓 가지도 같다. $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`와 $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`를 쓴다. 두 변환은 조건식의 서로 다른 계산 규칙을 쓴다.

(3) 본문. $`\mathsf{body}`를 $`\mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}`로 쓴다. 변수 규칙에서 $`b:\mathsf{Bool}`을, 정리 4.3에서 가족 $`\Gamma,b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z):\mathsf{U}_0`를 얻는다. 여기에 (2)의 가지를 넣어 Bool-Elim을 적용하면 본문의 타입은 $`T(z)[b/z]=T(b)`이다.

$$`\dfrac{\Gamma,b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z):\mathsf{U}_0\qquad\Gamma,b{:}\mathsf{Bool}\vdash b:\mathsf{Bool}\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{true}:T(\mathsf{true})\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{flip}:T(\mathsf{false})}{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{body}:T(b)}\;\textsf{Bool-Elim}`

(4) 함수와 호출. (1)과 (3)에 Π-Intro를 적용하면 $`\Gamma\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)`이다. 여기에 $`\Gamma\vdash q:\mathsf{Bool}`로 Π-Elim을 적용하면 $`\mathsf{read}\ q`의 타입은 $`T(b)[q/b]`이다. $`T(b)`에서 $`b`가 자유롭게 나타나는 곳은 조건뿐이므로 이것은 $`T(q)`이다.

$$`\dfrac{\dfrac{\Gamma\vdash\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_0\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{body}:T(b)}{\Gamma\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)}\;\Pi\textsf{-Intro}\qquad\Gamma\vdash q:\mathsf{Bool}}{\Gamma\vdash\mathsf{read}\ q:T(q)}\;\Pi\textsf{-Elim}`

이 정리로 각 호출자가 할 수 있는 일이 정해진다. 변환을 거치면 $`\mathsf{read}\ \mathsf{true}:T(\mathsf{true})`는 $`\mathsf{read}\ \mathsf{true}:\mathsf{Bool}`이 되고, $`\mathsf{read}\ \mathsf{false}:T(\mathsf{false})`는 $`\mathsf{read}\ \mathsf{false}:\mathsf{Bool}\to\mathsf{Bool}`가 된다. 후자에는 Π-Elim으로 $`\mathsf{true}`를 적용할 수 있다. 입력선에서는 $`T(m)\equiv T(\mathsf{true})\equiv\mathsf{Bool}`이므로 $`\mathsf{read}\ m`의 타입은 $`\mathsf{Bool}`이다. 이 타입을 유도하는 데는 아무것도 실행하지 않는다. $`\mathsf{read}\ m`을 실행하면 App-Arg가 $`m`을 먼저 줄인다(연습 5.1). 문맥의 변수 $`c{:}\mathsf{Bool}`에 대해서는 $`\mathsf{read}\ c:T(c)`까지만 얻는다. 조건이 변수이면 조건식의 두 계산식 어느 것도 적용되지 않기 때문이다. 응답의 타입은 모드를 아는 만큼만 알려진다.

:::figureDiagram "ch05-pi-reader"
의존 곱 타입 `read : Π(b : Bool), T(b)`는 인자가 `true`이면 공역 `T(b)`를 `Bool`로, `false`이면 `Bool → Bool`로 특수화하고, 변수 `c`에서는 열린 타입 `T(c)`로 유지한다.
:::

# 5.5 Lean 인코딩
%%%
tag := "ch05-v2-s5"
number := false
%%%

공유 언어는 `E`, `Has`, `Conv`, `Step`을 4–9장에서 쓰도록 한 번만 선언한다. 5.2절과 5.3절의 타입 규칙은 각각 `Has`의 생성자 하나다. 각 규칙을 `example`로 보이되, 증명은 생성자 그 자체다. 코드는 3장의 점 생성자 표기를 쓴다. 이 표기는 이름을 기대 타입의 네임스페이스에서 찾는다. `.univ i`와 `.pi A B`는 `E.univ i`와 `E.pi A B`이고, 타입 유도 안의 `.conv`는 `Has.conv`, 조회 안의 `.here`는 `Lookup.here`이다.

```lean
namespace Dep

example (hA : Has Γ A (.univ i))
    (hB : Has (A :: Γ) B (.univ j)) :
    Has Γ (.pi A B) (.univ (max i j)) :=
  Has.pi hA hB

example (hP : Has Γ (.pi A B) (.univ i))
    (hb : Has (A :: Γ) b B) :
    Has Γ (.lam b) (.pi A B) :=
  Has.lam hP hb

example (hf : Has Γ f (.pi A B)) (ha : Has Γ a A) :
    Has Γ (.app f a) (inst B a) :=
  Has.app hf ha

example (hP : Has (.bool :: Γ) P (.univ i))
    (hq : Has Γ q .bool)
    (ht : Has Γ t (inst P (.lit true)))
    (he : Has Γ e (inst P (.lit false))) :
    Has Γ (.elim P q t e) (inst P q) :=
  Has.elim hP hq ht he
```

문맥은 가장 새로운 가정이 머리에 오는 리스트이므로 `A :: Γ`가 $`\Gamma,x{:}A`이고, 곱·추상화·가족이 묶는 변수는 `.var 0`이다. Π-Form처럼 `Has.pi`의 첫 번째 전제는 `Γ`에서, 두 번째 전제는 `A :: Γ`에서 성립한다. `Has.lam`의 첫 번째 전제는 곱 전체의 형성이다. `Has.app`의 결론 `inst B a`는 공역의 인덱스 `#0`을 `a`로 바꾸고, 바인더가 하나 없어졌으므로 다른 자유 인덱스를 모두 하나씩 낮춘다. `Has.elim`의 가족은 `#0`이 $`z`인 `.bool :: Γ`에서 성립하고, 가족의 세 인스턴스는 모두 `inst P _` 꼴이다.

설계 결정 두 가지는 이유를 밝혀 둘 만하다. 첫째, 제거자에는 가족을 명시해 둔다. Lean의 제거자는 이 가족을 *모티브*(motive)라 부른다. 가지만으로는 가족이 하나로 정해지지 않기 때문이다. 가지 $`\mathsf{true}`와 $`\mathsf{false}`는 상수 가족 $`z.\mathsf{Bool}`에도, $`z.\,\mathsf{if}\ z\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{Bool}`에도 맞는다. 조건이 변수이면 두 가족은 서로 다른 결과 타입을 준다.

```lean
example : Has [.bool]
    (.elim .bool (.var 0) (.lit true) (.lit false))
    .bool :=
  .elim .bool (.var .here) .lit .lit

example : Has [.bool]
    (.elim (.ite (.var 0) .bool .bool) (.var 0)
      (.lit true) (.lit false))
    (.ite (.var 0) .bool .bool) :=
  .elim (.ite (.var .here) .bool .bool) (.var .here)
    (.conv .lit (.symm .iteTrue) (.ite .lit .bool .bool))
    (.conv .lit (.symm .iteFalse) (.ite .lit .bool .bool))
```

두 번째 결과 타입은 변수에 대한 조건식이다. 여기에는 계산 규칙이 적용되지 않으므로 $`\mathsf{Bool}`로 계산되지 않는다. 프로그램의 타입이 무엇인지는 우리가 어느 가족을 뜻했는지에 달려 있다. 가족을 적어 두면 결과 타입이 프로그램의 일부가 된다.

둘째, $`\mathsf{read}`는 가정하지 않고 정의한다. 가정 $`f:\Pi b{:}\mathsf{Bool}.\,T(b)`가 있으면 Π-Elim 한 번으로 $`f\,q:T(q)`를 얻는다. 그러나 이 가정은 그런 함수가 있는지에 대해 아무것도 말하지 않고, 가정한 $`f`는 실행되지 않는다. $`\mathsf{read}`를 정의하면 곱의 원소를 실제로 보이고, 같은 항이 실행된다.

Lean은 그 자체로 의존 타입 언어여서 판독기를 Lean에서 직접 쓸 수 있다. 비교하면 Lean이 우리 대신 하는 일이 보인다. 다음 블록은 `Dep` 밖에 있고, Lean 자신의 `Bool`과 `Type`을 쓴다.

```lean
end Dep

namespace LeanSide

def T (b : Bool) : Type := if b then Bool else (Bool → Bool)

def flip : Bool → Bool := fun x => if x then false else true

def read : (b : Bool) → T b
  | true => true
  | false => flip

noncomputable def readRec : (b : Bool) → T b :=
  fun b => Bool.rec (motive := fun z => T z) flip true b

noncomputable def readInferred : (b : Bool) → T b :=
  fun b => Bool.rec flip true b

example : read true = true := rfl
example : read false true = false := rfl

end LeanSide
```

`(b : Bool) → T b`는 Lean의 의존 함수 타입이다. 결과가 `b`를 언급하지 않으면 `Bool → …`로 쓴다. Lean은 정의를 펼쳐 `T true`를 `Bool`로 계산하므로 `read true = true`가 `rfl`로 성립하고 `read false`도 적용할 수 있다. 대상 언어에서는 $`T(\mathsf{true})\equiv\mathsf{Bool}`가 우리가 직접 만드는 `Conv` 유도다.

`Bool.rec`는 Lean의 의존 제거자다. 인자로 모티브, `false`의 경우, `true`의 경우(Lean 생성자의 순서), 불 값을 받는다. 이 예에서는 기대 타입 `(b : Bool) → T b`가 모티브를 정해 주므로 Lean이 모티브를 스스로 추론할 수 있다. `readInferred`는 모티브 없이도 정교화된다. 그래도 모티브를 *이름 붙인 인자*(named argument)로 넘기는 것은 어느 인자가 객체언어의 가족에 대응하는지 보이기 위해서다. `f (x := e)`는 `f`의 매개변수 중 이름이 `x`인 것에, 명시적이든 암시적이든 인자를 준다. Lean 4.36의 코드 생성기는 `Bool.rec`를 직접 부르는 정의를 컴파일하지 않으므로 `readRec`에는 `noncomputable`을 붙인다. 실행 코드는 만들어지지 않지만 증명 안에서는 정의가 계산된다.

# 5.6 Lean으로 쓴 판독기
%%%
tag := "ch05-v2-s6"
number := false
%%%

정리 5.3의 Lean 증명은 종이 증명을 한 단계씩 따른다. de Bruijn 표기로 쓴 판독기는 다음과 같다.

```lean
namespace Dep

def read : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)
```

λ는 본문에서 `#0`을 바인딩하므로 조건 `.var 0`이 $`b`이다. 가족 `T (.var 0)`은 바인더 하나, 곧 가족 자신의 $`z` 아래에 있다. 그래서 거기서는 `#0`이 $`z`이고 $`b`는 `#1`일 것이다.

증명은 `have` 연쇄다. 전술 `have name : type := proof`는 `type`을 증명하고 `name`이라는 이름으로 지역 문맥에 넣는다. 이런 줄을 이어 쓰면 규칙의 전제를 하나씩 쌓을 수 있다. 마지막 `exact`가 규칙을 적용하고, 틀린 전제가 있으면 오류가 그곳을 가리킨다. 이후 줄에서는 이렇게 붙인 이름을 써서 이미 얻은 유도를 전제로 넘긴다. `have`는 진술만 남기고 증명의 내용은 남기지 않으므로, 나중 단계가 쓰기만 하고 들여다보지 않는 유도에 알맞다.

```lean
theorem read_typed :
    Has Γ read (.pi .bool (T (.var 0))) := by
  have piTyped : Has Γ (.pi .bool (T (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  have family :
      Has (.bool :: .bool :: Γ) (T (.var 0)) (.univ 0) :=
    T_typed (.var .here)
  have onBranch : Has (.bool :: Γ) (.lit true)
      (inst (T (.var 0)) (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have offBranch : Has (.bool :: Γ) flipBit
      (inst (T (.var 0)) (.lit false)) :=
    .conv flipBit_typed (.symm T_false) (T_typed .lit)
  exact .lam piTyped
    (.elim family (.var .here) onBranch offBranch)

theorem readerAt (h : Has Γ q .bool) :
    Has Γ (.app read q) (T q) :=
  .app read_typed h
```

`piTyped`는 (1)이다. 이름 붙인 인자 `(i := 0)`와 `(j := 0)`가 `Has.pi`의 암시적 레벨을 채우므로, 결론의 `max 0 0`이 목표의 레벨 `0`이 된다. 이름 붙인 인자는 매개변수 이름에 의존하고, 이름은 타입의 일부가 아니다. 공유 파일에서 `i`의 이름을 바꾸면 이 줄이 깨진다.

`family`는 Bool-Elim의 전제 (1)로, 머리가 $`z`인 문맥 `.bool :: .bool :: Γ`에서 성립한다. `onBranch`와 `offBranch`는 (2)다. Lean이 `.conv .lit (.symm T_true) (T_typed .lit)`를 `inst (T (.var 0)) (.lit true)` 타입으로 받아들이는 것은 `inst`가 그 식을 `T (.lit true)`로 계산하기 때문이다. 이것은 Lean이 구문 트리 위의 함수를 계산하는 것이고, 객체언어의 변환은 가운데 인자 `.symm T_true`이다. 마지막 `exact`는 (3)에 이어 Π-Intro를 적용한다. `readerAt`은 정리 5.3이며 `Has.app`을 한 번 쓴다. 결론 `inst (T (.var 0)) q`는 `T q`로 계산된다. 5.4절의 쓰임은 다음과 같다.

```lean
example : Has [] (.app read (.lit true)) .bool :=
  .conv (readerAt .lit) T_true .bool

example : Has []
    (.app (.app read (.lit false)) (.lit true)) .bool :=
  .app (B := .bool)
    (.conv (readerAt .lit) T_false arr_bool_typed) .lit

example : Has [] (.app read m) .bool :=
  .conv (readerAt m_typed) (.trans T_m T_true) .bool

example : Has [.bool] (.app read (.var 0)) (T (.var 0)) :=
  readerAt (.var .here)
```

첫 번째 예에서 마지막 인자 `.bool`은 변환 규칙의 세 번째 전제다. 두 번째 예에서는 이름 붙인 인자 `(B := .bool)`가 화살표의 공역을 정한다. 이 인자가 없으면 Lean이 `inst ?B (.lit true) = .bool`을 풀어야 하는데, 이것은 5.8절에서 다룰 종류의 등식이다. 세 번째 예는 `T_m`과 `T_true`를 잇는다. 이 타입은 $`m`을 실행하지 않고 유도된다. 네 번째 예에서 모드는 문맥 $`[\mathsf{Bool}]`의 변수 $`\#0`이고 타입은 $`T(\#0)`로 남는다.

예 5.1과 5.2의 실행은 유한한 단계열이다. `Steps.head s rest`는 단계 `s`를 `rest` 앞에 놓고, `Steps.refl`은 단계열을 끝맺는다.

```lean
theorem run_true :
    Steps (.app read (.lit true)) (.lit true) :=
  .head (.beta .lit) (.head .elimTrue .refl)

theorem run_false :
    Steps (.app (.app read (.lit false)) (.lit true))
      (.lit false) :=
  .head (.appFun (.beta .lit))
    (.head (.appFun .elimFalse)
      (.head (.beta .lit) (.head .iteTrue .refl)))
```

`.head` 하나가 손으로 한 계산의 한 줄이고, `.beta .lit`에서 인자는 리터럴이 값임을 증명한다. `run_false`에서 처음 두 단계가 `.appFun`으로 감싸인 것은 함수 자리에서 일어나기 때문이다. Lean이 중간 항을 모두 `inst`로 계산하므로, 증명에 중간 항을 적을 필요가 없다.

# 5.7 치환은 타입에 닿는다
%%%
tag := "ch05-v2-s7"
number := false
%%%

Π-Elim의 치환을 특이한 타입을 위한 장부 정리쯤으로 보고 싶어질 수 있다. 현실적인 실수 하나가 그렇지 않다는 것을 보여 준다. 이름으로 쓴 화살표에서는 $`B[a/x]=B`이다. 그래서 화살표를 주로 생각하는 저자가 치환을 생략하는 두 번째 적용 규칙을 추가할 수 있다.

$$`\dfrac{\Gamma\vdash f:\Pi x{:}A.\,B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B}\;\textsf{App-Shortcut}`

de Bruijn 인덱스로 쓰면 지름길은 공역이 닫힌 화살표, 예를 들어 $`\mathsf{Bool}\to\mathsf{Bool}`에서만 Π-Elim과 일치한다. 문맥 $`c{:}\mathsf{Bool}`에서 함수 $`\lambda y.\,\mathsf{read}\ c`의 타입은 화살표 $`\mathsf{Bool}\to T(c)`다. 그런데 화살표 자신의 바인더가 공역과 $`c` 사이에 있으므로, 화살표는 공역을 $`T(\#1)`로 저장한다. Π-Elim은 이 공역에 인자를 넣어 인덱스를 $`T(\#0)`, 곧 $`T(c)`로 내린다. 지름길은 $`T(\#1)`을 그대로 베끼므로 문맥 밖을 가리킨다.

```lean
example : arr .bool (T (.var 0)) = .pi .bool (T (.var 1)) :=
  rfl

example : inst (T (.var 1)) (.lit true) = T (.var 0) :=
  rfl
```

의존 곱에서는 사정이 더 나쁘다. 지름길 때문에 묶인 변수가 문맥으로 새어 나온다.

*예 5.3.* 문맥 $`c{:}\mathsf{Bool}`에서 정리 5.3 증명의 (4)는 $`\mathsf{read}:\Pi c{:}\mathsf{Bool}.\,T(c)`를 준다. App-Shortcut으로 $`\mathsf{true}`에 적용하면 $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ \mathsf{true}:T(c)`가 나온다. 결과 타입이 문맥의 변수를 언급한다. Π-Intro를 적용하면 $`\vdash\lambda c.\,\mathsf{read}\ \mathsf{true}:\Pi c{:}\mathsf{Bool}.\,T(c)`이다. 이제 올바른 규칙으로 $`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}:T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`를 얻고, 한 번 더 적용하면 $`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}\ \mathsf{true}:\mathsf{Bool}`이다. 그런데 실행은 다른 결과를 낸다.

$$`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}\ \mathsf{true}\ \to_v\ \mathsf{read}\ \mathsf{true}\ \mathsf{true}\ \to_v\ (\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\ \to_v\ \mathsf{true}\ \mathsf{true}`

이 프로그램은 모드를 무시하고 언제나 즉시 모드로 응답한다. 그런데 지름길 때문에 타입은 $`\mathsf{false}`를 넣으면 질의 모드가 된다고 약속했다. 마지막 항은 값이 아니고 적용할 수 있는 규칙도 없다.

지름길은 Π-Elim을 대신하지 않고 그 곁에 추가된다. 지름길이 Π-Elim을 대체했다면 실수가 곧바로 드러났을 것이다. 빈 문맥에서 $`\mathsf{read}\ \mathsf{false}`가 존재하지 않는 변수를 언급하는 타입 $`T(\#0)`를 얻고, $`(\mathsf{read}\ \mathsf{false})\ \mathsf{true}`는 필요한 타입을 잃기 때문이다. 추가한 규칙이 위험한 것은 올바른 유도가 모두 그대로 남고 새 유도 중 일부만 틀리기 때문이다. 이 장의 동반 파일 `DTBook/Demo/Ch05.lean`은 `Has`를 복사해 모든 규칙을 두고 규칙 하나를 더한 `HasBadApp`을 정의한다. 또 `Has`의 각 유도를 복사본의 같은 이름 규칙으로 보내는 `ofHas`를 증명한다. 더한 규칙은 다음과 같다.

```lean
namespace BadApp

example (hf : HasBadApp Γ f (.pi A B))
    (ha : HasBadApp Γ a A) :
    HasBadApp Γ (.app f a) B :=
  HasBadApp.appShortcut hf ha
```

따라서 `read_typed`를 비롯한 모든 올바른 유도는 잘못된 체계의 유도이기도 하다. 예 5.3의 유도와 그 실행은 다음과 같다.

```lean
def ignoresMode : E := .lam (.app read (.lit true))

def stuckCall : E :=
  .app (.app ignoresMode (.lit false)) (.lit true)

theorem ignoresMode_typed :
    HasBadApp [] ignoresMode (.pi .bool (T (.var 0))) := by
  have inner : HasBadApp [.bool]
      (.app read (.lit true)) (T (.var 0)) :=
    .appShortcut (ofHas read_typed) .lit
  have piTyped :
      Has [] (.pi .bool (T (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  exact .lam (ofHas piTyped) inner

theorem stuckCall_typed : HasBadApp [] stuckCall .bool := by
  have half : HasBadApp [] (.app ignoresMode (.lit false))
      (arr .bool .bool) :=
    .conv (.app ignoresMode_typed .lit) T_false
      (ofHas arr_bool_typed)
  exact .app (B := .bool) half .lit

theorem stuckCall_runs :
    Steps stuckCall (.app (.lit true) (.lit true)) :=
  .head (.appFun (.beta .lit))
    (.head (.appFun (.beta .lit))
      (.head (.appFun .elimTrue) .refl))

theorem stuck_not_value :
    ¬ Value (.app (.lit true) (.lit true)) := by
  intro h
  cases h

theorem stuck_no_step :
    ¬ Step (.app (.lit true) (.lit true)) u := by
  intro h
  cases h with
  | appFun h => cases h
  | appArg _ h => cases h

end BadApp
```

`inner`에서 타입 `T (.var 0)`은 `read`의 공역을 그대로 가져온 것이다. 그래서 곱이 묶은 변수를 뜻하던 인덱스가 이제 문맥의 머리인 $`c`를 뜻한다. 그 뒤로는 모두 올바른 규칙을 쓴다. `stuck_no_step`에서 후보는 `appFun`과 `appArg`뿐인데, 둘 다 리터럴에서 출발하는 단계가 있어야 하고 그런 생성자는 없다. β에는 함수 자리에 λ 추상화가 있어야 한다.

이것은 지름길이 타입과 실행 사이의 연결을 깬다는 것을 보일 뿐, 올바른 규칙이 그 연결을 지킨다는 것은 보이지 않는다. 후자는 5.10절의 안전성 정리다. 우리가 증명하는 것은 Π-Elim을 올바르게 만드는 재료다.

*보조정리 5.4 (의존 치환).* $`\Gamma\vdash a:A`이고 $`\Gamma,x{:}A\vdash t:B`이면 $`\Gamma\vdash t[a/x]:B[a/x]`이다. 특히 $`\Gamma,x{:}A\vdash B:\mathsf{U}_j`이면 $`\Gamma\vdash B[a/x]:\mathsf{U}_j`이다.

이 보조정리 덕분에 Π-Elim의 결론이 실행과 일치한다. $`\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i`, $`\Gamma,x{:}A\vdash b:B`, $`\Gamma\vdash a:A`이면 Π-Intro와 Π-Elim이 $`(\lambda x.\,b)\,a`에 타입 $`B[a/x]`를 준다. 보조정리는 $`b[a/x]`에도 같은 타입을 준다. $`a`가 값이면 $`b[a/x]`가 바로 β 단계의 결과다. 둘째 문장은 가족의 인스턴스가 타입이어야 할 때마다 쓰인다. 변환 규칙의 세 번째 전제가 그 예다.

이 보조정리는 동시 치환에 관한 진술의 특수한 경우이고, 동시 치환에 관한 진술은 귀납이 통한다. 치환 $`\sigma`는 각 인덱스 $`\#i`를 식 $`\sigma(i)`로 보내고, $`t[\sigma]`는 그 작용이다. $`\Gamma`의 모든 가정 $`\#i:C`에 대해 $`\Delta\vdash\sigma(i):C[\sigma]`이면 “$`\sigma`가 $`\Gamma`를 $`\Delta`로 보낸다”고 한다. 일반적인 진술은 이렇다. $`\Gamma\vdash t:S`이고 $`\sigma`가 $`\Gamma`를 $`\Delta`로 보내면 $`\Delta\vdash t[\sigma]:S[\sigma]`이다. 보조정리 5.4는 $`\#0`을 $`a`로, $`\#(i+1)`을 $`\#i`로 보내는 치환을 쓴다. 이 치환은 $`\Gamma,x{:}A`를 $`\Gamma`로 보낸다.

*증명 전략.* 타입 유도 $`\Gamma \vdash t : S`에 대한 구조적 귀납법이다. 각 항목의 타입 $`C[\sigma]` 자체도 치환되는 `SubOK Δ σ Γ`를 만족하는 도착 문맥 $`\Delta`와 동시 치환 $`\sigma` 전체에 대해 보편 양화하고, 바인더 아래에서는 `SubOK.lift`를, `Π-Elim`과 `Bool-Elim`에서는 교환 법칙 `sub_inst`를 쓴다.

*증명.* $`\Gamma\vdash t:S`의 유도에 대한 귀납으로, 모든 $`\Delta`와 $`\sigma`에 대해 보인다. 우주, $`\mathsf{Bool}`, 리터럴의 규칙에는 변수가 없다. 조건식은 귀납가정에서 곧바로 나온다.

*경우 var.* $`\sigma`가 $`\Gamma`를 $`\Delta`로 보낸다는 것이 바로 $`\Delta\vdash\sigma(i):S[\sigma]`라는 뜻이다. 여기서 $`S`는 문맥에 저장된 원래 항목이 아니라, 변수 규칙이 문맥 전체에서 읽은 타입이다. $`\Gamma,x{:}A`의 머리에서는 인덱스를 하나씩 올린 $`A`가 나오고, 여기에 $`a`를 넣으면 다시 $`A`가 된다(`inst_ren_succ`). 그래서 보조정리 5.4의 치환은 $`\Gamma,x{:}A`를 $`\Gamma`로 보낸다.

*경우 Π-Form과 Π-Intro.* 두 번째 전제는 $`\Gamma,x{:}A`에서 성립하므로, 귀납가정은 들어 올린 치환 $`\sigma^{\uparrow}`로 쓴다. 이 치환은 $`\#0`을 그대로 두고, $`\#(i+1)`은 $`\sigma(i)`의 자유 인덱스를 하나씩 올린 식으로 보낸다. 따라서 $`\Gamma,x{:}A`를 $`\Delta,x{:}A[\sigma]`로 보낸다. 새 변수의 타입이 맞는 것은 이름 바꾸기와 치환이 서로 교환된다는 법칙 덕분이다. 옛 변수 $`\#(i+1)`이 더 큰 문맥에서도 타입을 유지하는 것은 *약화*(weakening) 덕분이다. 약화는 가정을 하나 더하는 이름 바꾸기 보조정리의 사례다. 둘 다 치환 보조정리 바로 앞에서 같은 귀납으로 증명하며, `DTBook/Lang/DepMeta.lean`의 `Has.rename`과 `Has.weaken`이다.

*경우 Π-Elim.* 귀납가정에서 $`f[\sigma]:\Pi x{:}A[\sigma].\,B[\sigma^{\uparrow}]`와 $`a[\sigma]:A[\sigma]`를 얻으므로, Π-Elim은 타입 $`B[\sigma^{\uparrow}][a[\sigma]/x]`를 준다. 목표는 $`B[a/x][\sigma]`이고, 둘은 교환 법칙 $`B[a/x][\sigma]=B[\sigma^{\uparrow}][a[\sigma]/x]`로 같다. Π-Elim의 치환이 보조정리의 치환과 만나는 곳이 여기다.

*경우 Bool-Elim.* 가족은 공역처럼 $`\sigma^{\uparrow}`로 처리하고, 가족의 세 인스턴스는 같은 교환 법칙으로 고쳐 쓴다. 리터럴은 대입해도 변하지 않는다.

*경우 Conv.* 이 규칙에는 $`A[\sigma]\equiv B[\sigma]`가 필요하다. 변환이 치환으로 깨지지 않는다는 것은 $`A\equiv B`에 대한 귀납으로 보인다. 합동과 동치 단계, 조건식의 등식은 그대로 보존되고 β는 교환 법칙으로 보존된다.

Lean 증명은 `DTBook/Lang/DepMeta.lean`에 있다. `Has.subst`가 일반 진술이며 `SubOK Δ σ Γ`는 “$`\sigma`가 $`\Gamma`를 $`\Delta`로 보낸다”는 뜻이다. `SubOK.lift`는 들어 올린 치환이고 `Has.weaken`을 쓴다. 교환 법칙은 `sub_inst`이고, `Conv.sub`는 변환이 치환으로 깨지지 않는다는 사실이다. 보조정리 5.4는 `Has.inst`이며 그 둘째 문장은 `Has.inst_type`이다.

```lean
example (ha : Has Γ a A) (h : Has (A :: Γ) t B) :
    Has Γ (inst t a) (inst B a) :=
  Has.inst ha h

example :
    Has [] (.app read (.lit false)) (T (.lit false)) :=
  Has.inst .lit (readerAt (Γ := [.bool]) (.var .here))
```

:::disclosure
Lean 4 형식화 · `Dep.Has.subst`

공유 메타이론 모듈 `DTBook.Lang.DepMeta`가 들어 올린 동시 치환 아래에서의 의존 타입 보존(`Has.subst`)을 증명하고, 단일 인자 치환(`Has.inst`)과 가족 인스턴스화(`Has.inst_type`)를 유도한다. [전체 증명 보기](lean/DepMeta.html#Has.subst).
:::

두 번째 예는 $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ c:T(c)`에 $`\mathsf{false}`를 넣는다. 같은 치환을 지름길의 판단 $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ \mathsf{true}:T(c)`에 적용하면 $`\mathsf{read}\ \mathsf{true}:T(\mathsf{false})`가 나온다. 이 타입이 있으면 예 5.3의 막힌 호출을 다시 만들 수 있다. 보조정리의 잘못은 아니다. 그 전제가 지름길에서 왔기 때문이다. 올바른 규칙이 그런 전제를 유도하지 않는다는 것은 부정 명제이고, 이 장에서는 증명하지 않는다. 5.9절의 부정 명제처럼 변환의 합류성이 필요하다(5.10절).

# 5.8 실용적인 보조정리와 함정
%%%
tag := "ch05-v2-s8"
number := false
%%%

*λ의 역전은 한 걸음이 아니다.* 1부에서는 $`\lambda x.\,b:A`의 유도가 반드시 λ 규칙으로 끝났고 `cases`가 그 규칙을 바로 찾았다. 여기서는 변환 규칙이 어떤 유도의 끝에든 올 수 있다. 예를 들어 $`\mathsf{flip}`의 타입 $`T(\mathsf{false})`는 조건식이다.

```lean
example : Has [] flipBit (T (.lit false)) :=
  .conv flipBit_typed (.symm T_false) (T_typed .lit)
```

`Has Γ (.lam b) C`를 경우로 나누면 `lam`과 `conv` 두 경우가 나온다. `conv` 경우에는 같은 항에 대한 다른 유도가 들어 있고, 그 유도도 `conv`로 끝날 수 있다. 성립하는 것은 어떤 곱이 그 타입으로 변환된다는 것이다. 유도에 대한 귀납에서 `lam` 경우는 곱 자신과 `Conv.refl`을 준다. `conv` 경우에는 옛 타입 $`A`에 대한 귀납가정과 $`A`에서 $`C`로 가는 변환이 있으므로 둘을 잇는다. 나머지 규칙은 모두 λ 추상화가 아닌 항을 만든다.

```lean
theorem Has.lam_inv (h : Has Γ (.lam b) C) :
    ∃ A B, Conv (.pi A B) C ∧ Has (A :: Γ) b B := by
  generalize ht : E.lam b = t at h
  induction h with
  | lam _ hb => cases ht; exact ⟨_, _, .refl, hb⟩
  | conv _ hc _ ih _ =>
    obtain ⟨A, B, hAB, hb⟩ := ih ht
    exact ⟨A, B, hAB.trans hc, hb⟩
  | _ => cases ht
```

`generalize ht : E.lam b = t at h`는 `h` 안의 `.lam b`를 새 변수 `t`로 바꾸고 `ht`를 기록한다. 유도에 대한 귀납은 항이 변수여야 하기 때문이다. 이후 항이 λ 추상화가 아닌 각 경우에는 `E.lam b = E.var i` 같은 불가능한 등식이 남고, `cases ht`가 이를 닫는다. `conv` 경우의 귀납가정은 옛 타입으로 변환되는 곱을 주고, `Conv.trans`가 그 변환을 늘려 준다. `at h`를 빼먹으면 목표만 일반화되어 귀납이 실패한다.

이 보조정리는 $`\Pi x{:}A'.\,B'\equiv C`를 준다. $`C=\Pi x{:}A.\,B`이면 $`A'\equiv A`와 $`B'\equiv B`를 얻고 싶지만, 이것은 변환 아래에서 Π가 단사라는 성질이고 이 책은 증명하지 않는다(5.10절). 그러므로 “$`\lambda x.\,b:\Pi x{:}A.\,B`이면 $`x{:}A\vdash b:B`”를 `sorry`로 진술해 simp 집합에 넣지 않는다. 증명하지 않은 재작성은 이후의 모든 `simp` 증명을 그만큼 믿을 수 없게 만든다. `Has.lam_inv`는 `obtain`으로 직접 쓴다.

*적용의 결과 타입은 계산된다.* `Has.app`의 결론 `inst B a`는 함수 적용이다. 그래서 목표 `Has [] (.app read (.lit true)) (T (.lit true))`에 `apply Has.app`을 쓰면 미지의 `?B`에 대해 `inst ?B ?a = T (.lit true)`를 풀어야 하고, 실패한다. Lean의 단일화는 재귀 함수를 거꾸로 풀지 못한다.

`exact .app read_typed .lit`는 성공한다. 타입을 비교하기 전에 `read_typed`가 `?B`를 정하기 때문이다. 순서가 이렇게 유리하지 않으면 `change e`로 목표를 고쳐 쓸 수 있다. 두 식이 정의상 같을 때, 곧 Lean이 정의를 펼치고 계산하면 같아질 때 목표를 `e`로 바꾼다. 증명하는 내용은 바꾸지 못한다.

```lean
example :
    Has [] (.app read (.lit true)) (T (.lit true)) := by
  change Has [] (.app read (.lit true))
    (inst (T (.var 0)) (.lit true))
  exact .app read_typed .lit
```

정의상 같음은 Lean이 구문 트리 위에서 하는 계산이며 대상 언어의 변환이 아니다. `inst (T (.var 0)) (.lit true)`는 `T (.lit true)`로 계산되므로 `change`는 위의 블록을 받아들인다. 반면 `T (.lit true)`와 `.bool`은 `Conv`로만 이어지는 서로 다른 트리이므로 `change`가 거부한다.

```lean -keep +error
example : Has [] (.lit true) (T (.lit true)) := by
  change Has [] (.lit true) .bool
  exact .lit
```

변환 가능한 타입은 `Has.conv`로 잇는다. 다른 처방은 결과 타입을 등식과 함께 인자로 받는 것이다.

```lean
theorem Has.app' (hf : Has Γ f (.pi A B)) (ha : Has Γ a A)
    (hC : Dep.inst B a = C) : Has Γ (.app f a) C := by
  rw [← hC]
  exact .app hf ha

example :
    Has [] (.app read (.lit true)) (T (.lit true)) := by
  apply Has.app' read_typed .lit
  rfl
```

네임스페이스 `Has` 안에서 짧은 이름 `inst`는 보조정리 5.4의 `Has.inst`를 뜻하므로, 진술에는 `Dep.inst`를 쓴다. 등식은 별도의 목표가 되며, 구체적인 식이면 `rfl`로, 변수가 들어 있으면 5.9절처럼 `inst_ren_succ` 같은 법칙으로 닫는다.

# 5.9 경계 사례와 한계
%%%
tag := "ch05-v2-s9"
number := false
%%%

정리 5.3은 이 장의 한계도 보여 준다. 응답의 타입 $`T(q)`는 모드 $`q`를 언급한다. 많은 호출의 로그처럼 응답만 받는 구성 요소는 $`q`를 잃었으므로, 저장된 모든 응답에 맞는 단일 타입 $`T(\ldots)`는 없다. 6장은 모드와 응답을 의존 쌍 $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`로 함께 보관하고 함수 $`\mathsf{consume}`으로 소비한다. 이어지는 문단들은 정의를 경계에서 시험한다.

*변수가 나타나지 않는 곱은 화살표다.* `arr A B`는 공역이 `B`를 하나 올린 식인 곱이다. 이 공역에 인자를 넣으면 법칙 `inst_ren_succ`로 `B`가 돌아오므로, Π-Elim은 1부의 적용 규칙으로 특수화된다.

```lean
example (hf : Has Γ f (arr A B)) (ha : Has Γ a A) :
    Has Γ (.app f a) B :=
  Has.app' hf ha (inst_ren_succ B a)
```

여기서 `rfl`로는 되지 않는다. `B`가 변수이므로 인스턴스화를 계산할 수 없고, 이 법칙은 `B`에 대한 귀납으로 증명한다.

*상수 가족에서는 두 가지의 타입이 같아야 한다.* 상수 가족 `.bool`에서는 두 가지가 모두 불 값이어야 하고, 가족은 여전히 $`z`로 늘린 문맥에서 타입이어야 한다. 아래 유도의 첫 인자 `.bool`이 그 형성 전제다. 이 제거자는 $`\mathsf{flip}`의 본문과 같은 방식으로 실행되지만 다른 항이다. `flipBit`의 본문은 조건식 `.ite`이기 때문이다.

```lean
example (h : Has Γ c .bool) :
    Has Γ (.elim .bool c (.lit false) (.lit true)) .bool :=
  .elim .bool h .lit .lit

example : flipBit ≠
    .lam (.elim .bool (.var 0) (.lit false) (.lit true)) := by
  decide
```

이 가족을 쓰면 판독기의 가지 $`\mathsf{flip}`에는 $`\mathsf{Bool}\to\mathsf{Bool}\equiv\mathsf{Bool}`가 필요해진다. 곱과 $`\mathsf{Bool}`을 연결하는 변환 등식은 없다. 어떤 등식의 연쇄로도 연결되지 않는다는 사실도 합류성의 결과다(5.10절).

*열린 조건은 두 계산 규칙을 모두 막는다.* Case-Cond는 조건이 한 걸음 나아가야 하는데 변수는 그렇지 않다. Case-True와 Case-False는 리터럴이 필요하다.

```lean
theorem elim_var_no_step :
    ¬ Step (.elim P (.var i) t e) u := by
  intro h
  cases h with
  | elimCond h => cases h
```

타입에서도 사정은 비슷하지만 다르게 말해야 한다. 변환은 걸음의 연쇄가 아니라 대칭이고 추이적인 관계이기 때문이다. 조건식의 두 계산식 어느 것도 $`T(b)`에 바로 적용되지 않는다. 응답을 불 값이나 함수로 써야 하는 프로그램은 $`b`로 다시 가지를 나눠야 한다. 이때 $`\mathsf{case}\ b`의 가지는 원래 문맥에서 검사되므로, 가지 안에서도 $`b`는 여전히 변수다. 바뀌는 것은 가족의 인스턴스뿐이다. 과제 5.6의 $`\mathsf{post}`처럼 $`T(b)`를 그대로 받는 함수에는 가지를 나누지 않고 $`\mathsf{read}\ b`를 넘길 수 있다.

*예 5.4.* 바인더 아래의 치환은 끼워 넣는 식의 자유 인덱스를 올린다. $`B=\Pi z{:}\mathsf{U}_0.\,\#1`에서 $`z` 아래의 $`\#1`은 $`B[a/x]`가 바꿀 변수다. 인자가 바깥 문맥의 자유 변수 $`\#2`이면 같은 변수가 $`z` 아래에서는 바인더 하나만큼 더 멀리 있으므로 $`B[\#2/x]=\Pi z{:}\mathsf{U}_0.\,\#3`이다.

```lean
example : inst (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := rfl
```

들어 올린 치환 `lift (single (.var 2))`는 `1`을 `ren Nat.succ (.var 2)`, 곧 `.var 3`으로 보낸다. 올리지 않으면 결과는 $`\Pi z{:}\mathsf{U}_0.\,\#2`가 된다. 이 $`\#2`는 여전히 자유 변수지만, 바깥 문맥에서 $`\#1`이라 부르는 다른 바깥 변수를 가리킨다.

*뒤집힌 문맥은 적형이 아니지만 타입 판단은 이를 검사하지 않는다.* 문맥 $`b{:}\mathsf{Bool},\ r{:}T(b)`는 가장 새로운 가정이 앞에 오는 `[T (.var 0), .bool]`이다. 이를 뒤집은 `[.bool, T (.var 0)]`에서는 가장 오래된 항목 `T (.var 0)`이 빈 문맥에서 타입이어야 한다. 동반 파일은 이 부정 명제 `reversed_not_wf`를 5.8절의 기법을 두 번 써서 증명한다. `Has [] (T (.var 0)) _`의 유도가 변환으로 끝날 수 있기 때문이다.

```lean
example : WF [T (.var 0), .bool] :=
  .cons (.cons .nil .bool) (T_typed (.var .here))

example : ¬ WF [.bool, T (.var 0)] :=
  reversed_not_wf

example : Has [.bool, T (.var 0)] (.var 1) (T (.var 2)) :=
  .var (.there .here)

end Dep
```

마지막 예는 경고다. `Has`는 문맥 전체가 적형인지 검사하지 않으므로 뒤집힌 문맥에서도 `#1`은 타입 `T (.var 2)`를 받는다. 이 타입은 문맥에 없는 위치를 가리킨다. 유도는 유효하지만 의미가 없다. 그래서 정리는 모든 문맥에 대해 진술하고 적형 문맥에서만 해석한다.

# 5.10 이 장 너머
%%%
tag := "ch05-v2-s10"
number := false
%%%

5.7절에서는 지름길 때문에 타입이 붙은 프로그램이 막힐 수 있음을 보였다. 올바른 규칙으로 타입이 붙은 닫힌 프로그램은 막히지 않는다는 것이 의존 언어 전체의 안전성 정리이고, 이 장은 이를 증명하지 않는다. 진행 성질부터 실행의 세부에 달려 있다. $`\Pi X{:}\mathsf{U}_0.\,\mathsf{Bool}:\mathsf{U}_1`이므로 $`(\lambda X.\,\mathsf{true})\ \mathsf{Bool}:\mathsf{Bool}`은 닫혀 있고 타입이 붙는다. 리터럴과 λ 추상화만 값이라면 어떤 규칙도 적용되지 않는다. App-Arg에는 인자 $`\mathsf{Bool}`의 걸음이 필요한데 그런 걸음이 없고, β에는 인자가 값이라는 증거가 필요한데 그 증거도 없다. 그래서 공유 언어는 우주, $`\mathsf{Bool}`, 곱도 값으로 치고, 타입 인자는 그대로 넘어간다.

```lean
namespace Dep

example : Has [] (.app (.lam (.lit true)) .bool) .bool :=
  .app (A := .univ 0) (B := .bool)
    (.lam (Has.pi (i := 1) (j := 0) .univ .bool) .lit) .bool

example : Step (.app (.lam (.lit true)) .bool) (.lit true) :=
  .beta .bool

end Dep
```

그래도 진행 성질에는 “타입이 곱으로 변환되는 닫힌 값은 λ 추상화다” 같은 정준형 성질이 필요하고, 이것은 $`\mathsf{Bool}\to\mathsf{Bool}\not\equiv\mathsf{Bool}` 같은 분리를 요구한다. 보존 성질은 3장을 따르고 β 경우에 보조정리 5.4를 쓰겠지만, 의무가 세 가지 더 있다. `Has.lam_inv`가 돌려주는 것은 $`x{:}A'\vdash b:B'`와 $`\Pi x{:}A'.\,B'\equiv\Pi x{:}A.\,B`뿐이다. 그래서 β 경우에는 $`A\equiv A'`와 $`B'\equiv B`, 곧 변환 아래에서 Π가 단사라는 성질과, $`x`의 타입을 변환 가능한 타입으로 바꿔도 된다는 보조정리가 필요하다. Case-Cond는 결과 타입 $`P[q/z]` 안의 조건을 바꾸므로, 실행의 한 걸음 $`q\to_v q'`가 변환 $`q\equiv q'`이라는 것과, 변환 가능한 인자를 같은 가족에 넣으면 변환 가능한 타입 $`P[q/z]\equiv P[q'/z]`가 나온다는 것이 필요하다(β를 거꾸로 쓰고, 적용의 합동을 쓰고, 다시 β를 쓴다). 단사성과 분리는 합류성(Church–Rosser 성질)에서 나온다. 변환 가능한 식은 계산하면 공통 식에 이르고, 곱은 곱으로만 계산된다. β, 조건식, 제거자에 대한 합류성은 보통 병렬 환원으로 증명한다. Masako Takahashi의 “Parallel Reductions in λ-Calculus”(_Information and Computation_, 1995)가 그 방법이다. 이 언어에 대한 증명은 [11장](chapter-11/index.html#ch11-v2-s5)에 있다.

3장의 안전성 정리는 1부의 단순한 조각에서만 성립한다. 4장의 매장(embedding)은 1부의 유도를 이 언어로 옮길 뿐, 이 언어에서만 타입이 붙는 $`\mathsf{read}` 같은 프로그램에 그 정리를 옮겨 주지 않는다.

곱은 타입에 대한 양화도 한다. 다형 항등 함수의 타입 $`\Pi X{:}\mathsf{U}_0.\,X\to X`는 정의역도 그 우주의 원소이므로 $`\mathsf{U}_1`에 속한다. 반면 System F의 $`\forall X.\,X\to X`는 비술어적(impredicative)이어서, 양화하는 타입들과 같은 종류의 타입이다. 비교는 Pierce의 _Types and Programming Languages_ 23장과 Aspinall·Hofmann의 “Dependent Types”(_Advanced Topics in Types and Programming Languages_)를 보라.

::::proofExercise
*칠판 연습 5.1 (의존 역전이 변환을 남기는 이유).* `Dep.Has`에서 $`\Gamma \vdash \lambda x.\,b : \Pi x{:}A.\,B`가 성립한다고 하자. 한 단계 경우 분석(`cases`)만으로 곧바로 $`\Gamma, x{:}A \vdash b : B`를 결론지을 수 없는 이유를 설명하고, `Has.lam_inv`가 실제로 돌려주는 결론과 11장에서 증명할 빠진 메타정리를 짚어라.

:::disclosure
증명 개요

1. `Has Γ (.lam b) (.pi A B)`의 유도는 반드시 `Has.lam`으로 끝날 필요가 없으며, 중간 변환 가능한 식들을 거치는 임의 개수의 `Has.conv` 단계로 끝날 수 있다.
2. `Has.lam_inv`의 귀납은 그 변환 사슬을 모아 `Conv (.pi A' B') (.pi A B)`와 `Has (A' :: Γ) b B'`를 만족하는 증인 $`A', B'`를 돌려준다.
3. `Has (A' :: Γ) b B'`에서 `Has (A :: Γ) b B`로 넘어가려면 *Π 단사성*($`\Pi x{:}A'.\,B' \equiv \Pi x{:}A.\,B \implies A' \equiv A \land B' \equiv B`)과 문맥 변환 보조정리가 필요하며, 둘 다 11장에서 합류성으로 증명한다.
:::
::::

# 5.11 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch05-v2-s11"
number := false
%%%

뒤의 장들은 이 구성 요소를 따로 설명하지 않고 쓴다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `have h : A := p`
  * `A`를 증명해 지역 문맥에 `h`라는 이름으로 넣는다. `have` 줄을 이어 쓰면 유도의 전제를 쌓을 수 있다.
  * 5.6
*
  * `f (x := e)`
  * 이름 붙인 인자. `f`의 매개변수 중 이름이 `x`인 것(명시적이든 암시적이든)에 인자를 준다.
  * 5.5
*
  * `change e`
  * 목표를 정의적으로 같은 목표로 바꾼다. 이것은 Lean의 계산이며 대상 언어의 변환이 아니다.
  * 5.8
*
  * `generalize h : e = x at h'`
  * 귀납을 진행할 수 있도록 `h'` 안의 `e`를 새 변수 `x`로 바꾸고 `h`를 기록한다.
  * 5.8
*
  * `(b : Bool) → T b`
  * Lean의 의존 함수 타입. 결과가 `b`를 언급하지 않으면 `Bool → …`로 쓴다.
  * 5.5
*
  * `Bool.rec (motive := …)`
  * `Bool`의 Lean 의존 제거자. 모티브를 이름으로 주고 `false` 경우가 먼저 온다.
  * 5.5
*
  * `noncomputable def`
  * 실행 코드가 없는 정의. `Bool.rec` 같은 재귀자를 직접 쓸 때 필요하다.
  * 5.5
:::

이 장의 연습 시트, 과제 시트와 그 해답은 별도의 Lean 파일이며, 장 아래의 패널에서 볼 수 있다.

규칙은 Samuel Mimram의 _Program = Proof_를 따른다. 곱은 [§8.1.10 “Rules for Π-types”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)을, 제거자는 [§8.3.6 “Booleans”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=398)을 따르며, 그 규칙 $`\mathrm{ite}(t, x\mapsto A, u, v):A[t/x]`가 이 장의 의존 제거자다. _The Hitchhiker's Guide to Logical Verification_ §4.6의 규칙 App′와 Fun′도 의존 공역을 같은 방식으로 다룬다. 다만 그 책의 추상화에는 타입 주석이 붙고 이 장의 추상화에는 붙지 않는다.
