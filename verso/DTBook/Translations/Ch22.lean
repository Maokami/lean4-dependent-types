-- English SHA-256: 1ffd298b69e46f8fb80bb9654b07bde6c747bdc15f32ab6e6e7aa0843c12248a
-- Terminology SHA-256: 42b89dad4ebb3b7d22b6dd0b5d8706ba57ab470864d1cc3eee72995c5f513826
import VersoManual
import DTBook.Disclosure
import DTBook.Lang.DepMeta
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "의존 함수" =>
%%%
tag := "ch22"
file := "chapter-22"
number := false
%%%

4장의 변환이 타입 안에서 계산을 돌리는 실행기라면, 의존 곱은 함수의 결과 타입이 그 함수 자신의 인자에 따라 계산되도록 허용하는 계약이다. 단순 함수 타입은 “$`A`의 원소를 주면 $`B`의 원소를 돌려준다”고 약속한다. 의존 함수 타입은 “$`A`의 원소 $`a`를 주면 $`a`가 고르는 타입의 원소를 돌려준다”고 약속한다. 4장에서는 판독기의 모드 $`b`로 응답의 타입을 고르는 식 $`T(b)`를 만들었다. 이 장에서는 그 타입의 응답을 돌려주는 함수 $`\mathsf{read}`를 만들고, 모든 모드 $`q`에 대해 $`\Gamma\vdash\mathsf{read}\ q:T(q)`를 증명한다. 이어서 적용 규칙이 인자를 결과 타입에 대입해야 하는 이유를 보인다. 규칙은 Samuel Mimram의 _Program = Proof_에서 곱을 다루는 [§8.1.10 “Rules for Π-types”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)와 제거자를 다루는 [§8.3.6 “Booleans”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=398)를 따른다. 후자의 규칙 $`\mathrm{ite}(t, x\mapsto A, u, v):A[t/x]`가 이 장의 의존 제거자다. 같은 적용·추상화 규칙이 _The Hitchhiker's Guide to Logical Verification_의 §4.6에 App′와 Fun′로 나온다.

:::disclosure
1–4장의 표기

항과 타입은 하나의 문법(Lean의 `E`)으로 쓴다. 이 문법에는 가장 안쪽 바인더부터 바깥으로 세는 de Bruijn 인덱스 $`\#0,\#1,\ldots`, 우주 $`\mathsf{U}_0,\mathsf{U}_1,\ldots`, 타입 $`\mathsf{Bool}`과 그 값 $`\mathsf{true}`, $`\mathsf{false}`, 곱 $`\Pi x{:}A.\,B`, 추상화 $`\lambda x.\,b`, 적용 $`f\,a`, 조건식 $`\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e`, 그리고 이 장의 제거자가 들어 있다. 치환 $`B[a/x]`는 `inst B a`이고 화살표 $`A\to B`는 `arr A B`이다. Lean 이름은 모두 네임스페이스 `Dep`에 있다.

이 책 전체에서 쓰는 예는 다음과 같다. 입력선 $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`(`m`, 타입은 `m_typed`)이 있다. 함수 $`\mathsf{flip}=\lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`(`flipBit`, $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`는 `flipBit_typed`)도 있다. 타입 $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})`(`T`)는 대상 언어의 조건식으로, 조건에는 어떤 항이든 올 수 있다.

판단 $`\Gamma\vdash t:A`는 `Has Γ t A`이다. 문맥은 가장 새로운 가정이 맨 앞에 오는 리스트이고, 변수 규칙은 그 위치를 찾아본다(`Lookup`). 적형 문맥은 별도의 판단 `WF`로 나타낸다. 변환 $`A\equiv B`(`Conv A B`)는 β와 조건식의 계산 규칙을 포함하는 가장 작은 합동 관계이자 동치 관계다. 실행 $`t\to_v u`(`Step t u`)는 값 호출이다. 값(`Value`)은 리터럴과 λ 추상화이고, $`t\to_v^{*}u`(`Steps t u`)는 유한 번의 실행이다. 변환 규칙(`Has.conv`)은 다음과 같다.

$$`\dfrac{\Gamma\vdash t:A\qquad A\equiv B\qquad\Gamma\vdash B:\mathsf{U}_i}{\Gamma\vdash t:B}\;\textsf{Conv}`

4장은 정리 4.3을 증명한다. $`\Gamma\vdash b:\mathsf{Bool}`이면 $`\Gamma\vdash T(b):\mathsf{U}_0`이고(`T_typed`), $`T(\mathsf{true})\equiv\mathsf{Bool}`(`T_true`), $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`(`T_false`)이다. 또 $`T(m)\equiv T(\mathsf{true})`도 계산한다(`T_m`). 4장은 이 정리를 적형 문맥에서 말하지만, Lean 형태에는 그런 전제가 필요 없다. 그 이유는 5.4절에서 설명한다.
:::

# 5.1 호출자의 두 종류
%%%
tag := "ch22-s1"
number := false
%%%

판독기는 두 가지 모드로 응답한다. 즉시 모드에서는 불 값 $`\mathsf{true}`를 돌려준다. 질의 모드에서는 함수 $`\mathsf{flip}`을 돌려주고, 호출자는 여기에 $`(\mathsf{read}\ \mathsf{false})\ \mathsf{true}`처럼 다음 신호를 넘겨준다. 각 호출자가 옳은 것은 자신이 어느 모드를 요청했는지 알기 때문이다. 즉시 모드의 호출자가 응답을 함수처럼 적용하면 $`\mathsf{true}\ \mathsf{true}`가 실행되는데, 이것은 3장에서 말한 막힌 항이다.

가장 먼저 떠오르는 프로그램 $`\lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip}`은 1부의 조건식 규칙이 거부한다. 이 규칙은 두 가지가 같은 타입이기를 요구하는데, 두 가지의 타입은 $`\mathsf{Bool}`과 $`\mathsf{Bool}\to\mathsf{Bool}`로 다르고 둘 다 맞는 단순 타입 $`\mathsf{Bool}\to A`는 없다. 단순 타입에는 항이 들어 있지 않아서 $`b`를 언급할 수 없고, 따라서 어느 가지를 골랐는지도 말할 수 없다. 올바른 결과 타입 $`T(b)`는 4장에서 이미 썼다. 아직 없는 것은 결과 타입이 자기 인자 $`b`에 대한 $`T(b)`인 함수의 타입, 곧 의존 곱 $`\Pi b{:}\mathsf{Bool}.\,T(b)`이다.

판단 $`\Gamma\vdash f:\Pi x{:}A.\,B`는 이렇게 읽는다. $`A`의 모든 원소 $`a`에 대해, $`f`를 $`a`에 적용한 결과는 $`B`에서 $`x` 자리에 $`a`를 넣은 타입의 원소다. 변수 $`x`는 $`B` 안에서 바인딩된다. 결과 타입이 인자를 언급할 수 있도록 인자에 이름을 붙인 것이다. 판독기에서는 모든 모드 $`q`에 대해 $`\mathsf{read}\ q`가 $`T(q)`의 원소다. 변환을 거치면 $`q=\mathsf{true}`일 때 이 타입은 $`\mathsf{Bool}`이 되고, $`q=\mathsf{false}`일 때는 $`\mathsf{Bool}\to\mathsf{Bool}`이 된다. 호출자가 모드를 안다면, 이 타입은 응답으로 무엇을 해도 되는지 알려 준다.

이 항을 쓰려면 결과 타입이 조건에 의존할 수 있는 조건식이 필요하다. 이를 $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e`로 쓴다. 계산 방식은 $`\mathsf{if}`와 같지만 *가족* $`z.P`를 함께 싣는다. 가족은 조건의 값을 나타내는 바인딩 변수 $`z`가 들어 있는 타입이다. 가족을 $`z.T(z)`로 잡으면 판독기는 다음과 같다.

$$`\mathsf{read}=\lambda b.\,\mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}`

가족은 자신의 변수 $`z`를 쓴다. 가족은 어떤 조건에 대해서든 결과 타입이 무엇인지 설명하고, 여기서는 그 조건이 마침 $`b`일 뿐이다.

*예 5.1.* 실행은 2장과 같은 값 호출이다. β 단계 전에 함수를 먼저, 이어서 인자를 값이 될 때까지 계산한다. $`\mathsf{true}`는 이미 값이므로 $`\mathsf{read}\ \mathsf{true}`는 곧바로 β 단계를 밟는다.

$$`\mathsf{read}\ \mathsf{true}\ \to_v\ \mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}\ \to_v\ \mathsf{true}`

β 단계는 조건 $`b`를 $`\mathsf{true}`로 바꾼다. 가족의 $`z`는 다른 변수이고 두 가지에는 자유 변수가 없으므로 그 밖에는 바뀌는 것이 없다. 두 번째 단계는 첫 번째 가지를 고른다.

*예 5.2.* 질의 모드의 호출자는 응답에 신호 $`\mathsf{true}`를 적용한다.

$$`\begin{aligned}(\mathsf{read}\ \mathsf{false})\ \mathsf{true}&\to_v(\mathsf{case}\ \mathsf{false}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\\&\to_v\mathsf{flip}\ \mathsf{true}\\&\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\\&\to_v\mathsf{false}\end{aligned}`

바깥쪽 적용은 함수 자리가 값이 아닌 동안 β 단계를 밟을 수 없다. 그래서 처음 두 단계는 함수 자리 안에서 일어난다. $`\mathsf{read}\ \mathsf{false}`의 β 단계와 두 번째 가지의 선택이다. 마지막 두 단계는 2장에서 본 $`\mathsf{flip}\ \mathsf{true}`의 β 단계와 조건식 단계다. 두 실행 모두 가족을 들여다보지 않았다. 실행은 가족을 계산하지 않고 그대로 가지고 다니며, 고르지 않은 가지에는 들어가지도 않는다. 가족은 타입 검사기만을 위한 것이다.

# 5.2 의존 곱의 규칙
%%%
tag := "ch22-s2"
number := false
%%%

*정의 5.1 (의존 곱).* 곱 $`\Pi x{:}A.\,B`에서 변수 $`x`는 $`B` 안에서 바인딩되고, 추상화 $`\lambda x.\,b`에서는 $`b` 안에서 바인딩된다. 추상화에는 타입 표기가 붙지 않는다. 타입 규칙은 형성, 도입, 제거의 세 가지다.

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash B:\mathsf{U}_j}{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_{\max(i,j)}}\;\Pi\textsf{-Form}\qquad\dfrac{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash b:B}{\Gamma\vdash\lambda x.\,b:\Pi x{:}A.\,B}\;\Pi\textsf{-Intro}`

$$`\dfrac{\Gamma\vdash f:\Pi x{:}A.\,B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B[a/x]}\;\Pi\textsf{-Elim}`

적용의 실행은 2장과 같다. 변환은 $`(\lambda x.\,b)\,a\equiv b[a/x]`를 포함하고, 세 생성자 모두에 대해 합동이다(4장).

$$`\dfrac{f\to_v f'}{f\,a\to_v f'\,a}\;\textsf{App-Fun}\qquad\dfrac{v\ \text{value}\qquad a\to_v a'}{v\,a\to_v v\,a'}\;\textsf{App-Arg}\qquad\dfrac{v\ \text{value}}{(\lambda x.\,b)\,v\to_v b[v/x]}\;\beta`

Π-Form의 두 번째 전제는 확장된 문맥 $`\Gamma,x{:}A`에서의 판단이다. 이 덕분에 $`B`가 $`x`를 언급할 수 있다. 곱의 레벨은 두 레벨 중 큰 쪽이다. 판독기에서는 둘 다 $`0`이므로 $`\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_0`이다. $`\Pi X{:}\mathsf{U}_0.\,X\to X`에서는 정의역 $`\mathsf{U}_0`가 $`\mathsf{U}_1`의 원소이므로 곱은 $`\mathsf{U}_{\max(1,0)}=\mathsf{U}_1`에 속한다.

Π-Intro는 가정 $`x{:}A`를 빌려 그 아래에서 본문을 검사하고, $`x`를 바인딩하면서 그 가정을 해소한다. 첫 번째 전제는 곱 전체가 타입이라고 요구한다. 추상화에는 표기가 없으므로, 이 전제가 아니면 $`A`가 타입이라는 것도, 모든 $`x`에 대해 $`B`가 타입이라는 것도 검사할 곳이 없다.

Π-Elim은 2장에 없던 새 규칙이다. 풀어 읽으면 이렇다. (1) $`f`가 $`A`의 모든 $`x`에 대해 $`B`의 원소를 돌려주고 (2) $`a`가 $`A`의 원소이면, $`f\,a`는 $`B`에서 $`x` 자리에 인자 $`a`를 넣은 타입의 원소다. 적용의 결과 타입은 함수의 타입에서 그대로 읽어 내는 것이 아니라, 그 타입과 인자로 계산한다. 치환이 없으면 무엇이 잘못되는지는 5.7절에서 보인다.

곱은 일반화된 화살표로 볼 수도 있다. 4장의 화살표 $`A\to B`는 $`B`에 $`x`가 나타나지 않는 곱이다. 이때 $`B[a/x]=B`이므로 Π-Elim은 2장의 적용 규칙이 되고, Π-Intro는 정의역 검사를 명시한 λ 규칙이 된다. de Bruijn 인덱스로 쓰면 $`A\to B`는 공역이 $`B`의 모든 자유 인덱스를 하나씩 올린 식인 곱이다. $`B`가 새로 바인딩된 변수를 보지 못하게 하려는 것이다. 이런 공역에 인스턴스화하면 $`B`가 그대로 나온다는 것은 5.9절에서 확인한다.

타입에 변수가 들어가므로 문맥의 순서가 중요해진다. $`b{:}\mathsf{Bool},\ r{:}T(b)`에서 $`r`의 타입은 $`b`를 언급한다. 이 문맥이 적형인 것은 각 타입이 그보다 앞선 가정들의 문맥에서 타입이기 때문이다. 순서를 뒤집은 $`r{:}T(b),\ b{:}\mathsf{Bool}`에서는 $`T(b)`가 빈 문맥에서 타입이어야 하는데, 빈 문맥에는 찾아볼 $`b`가 없다. 이 문맥이 적형이 아님은 5.9절에서 증명한다.

# 5.3 타입이 다른 가지
%%%
tag := "ch22-s3"
number := false
%%%

*정의 5.2 (Bool의 의존 제거).* 제거자 $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e`는 $`P` 안에서만 $`z`를 바인딩한다. 타입 규칙은 다음과 같다.

$$`\dfrac{\Gamma,z{:}\mathsf{Bool}\vdash P:\mathsf{U}_i\qquad\Gamma\vdash q:\mathsf{Bool}\qquad\Gamma\vdash t:P[\mathsf{true}/z]\qquad\Gamma\vdash e:P[\mathsf{false}/z]}{\Gamma\vdash\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e:P[q/z]}\;\textsf{Bool-Elim}`

실행은 조건을 먼저 계산하고 그다음에 가지를 고른다.

$$`\dfrac{q\to_v q'}{\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ \mathsf{case}\ q'\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e}\;\textsf{Case-Cond}`

$$`\dfrac{}{\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ t}\;\textsf{Case-True}\qquad\dfrac{}{\mathsf{case}\ \mathsf{false}\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ e}\;\textsf{Case-False}`

변환은 두 선택을 등식으로 포함하고, 가족을 포함한 네 구성 요소 모두에 대해 합동이다(4장).

Bool-Elim을 풀어 읽으면 이렇다. (1) $`P`가 모든 불 값 $`z`에 대해 타입이고 (2) $`q`가 불 값이며 (3) $`t`가 $`P`가 $`\mathsf{true}`에 대해 주는 타입의 원소이고 (4) $`e`가 $`P`가 $`\mathsf{false}`에 대해 주는 타입의 원소이면, 제거자는 $`P`가 $`q`에 대해 주는 타입의 원소다. 각 가지는 가족의 자기 인스턴스에 대해 검사하므로 가지마다 타입이 달라도 된다. 결론에 조건이 남는 것은, 열린 $`q`에서는 어느 가지가 실행될지 아직 아무도 모르기 때문이다.

판독기의 가족은 $`z.T(z)`이다. 전제 (1)은 정리 4.3이다. 전제 (3)은 $`\mathsf{true}:T(\mathsf{true})`를, 전제 (4)는 $`\mathsf{flip}:T(\mathsf{false})`를 요구한다. 두 가지 모두 변환 규칙을 거쳐야만 이 타입에 이른다. 조건이 $`b`일 때의 결론은 $`T(z)[b/z]=T(b)`이다.

가족 안이나 가지 안을 계산하는 실행 규칙은 없으므로, 고르지 않은 가지는 실행되지 않는다. 1부의 조건식은 상수 가족인 특수한 경우다. $`P=A`에 $`z`가 나타나지 않으면 가족의 세 인스턴스가 모두 $`A`이므로, 이 규칙은 두 가지가 타입 $`A`를 갖는 옛 규칙과 같다. 의존 제거자는 조건식의 원칙을 지키면서, 그것을 가족이 허용하는 만큼만 완화한다.

# 5.4 판독기의 타입 유도
%%%
tag := "ch22-s4"
number := false
%%%

*정리 5.3 (판독기의 타입).* 모든 문맥 $`\Gamma`와 모든 항 $`q`에 대해, $`\Gamma\vdash q:\mathsf{Bool}`이면 $`\Gamma\vdash\mathsf{read}\ q:T(q)`이다.

이 진술에는 $`\Gamma`에 대한 전제가 없다. 변수 규칙은 위치를 찾아볼 뿐이므로 타입 판단은 문맥을 검사하지 않는다. 적형성은 4장의 별도 판단이다. 따라서 이 정리는 모든 문맥에서 성립하고, 특히 유도가 제 뜻을 갖는 모든 적형 문맥에서 성립한다.

*증명.* (1) 타입. $`\Gamma,b{:}\mathsf{Bool}`에서 변수 규칙으로 $`b:\mathsf{Bool}`이고, 정리 4.3으로 $`T(b):\mathsf{U}_0`이다. $`\mathsf{Bool}:\mathsf{U}_0`이므로 Π-Form에서 $`\Gamma\vdash\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_{\max(0,0)}=\mathsf{U}_0`을 얻는다.

(2) $`\Gamma,b{:}\mathsf{Bool}`에서의 가지. $`\mathsf{true}:\mathsf{Bool}`, $`\mathsf{Bool}\equiv T(\mathsf{true})`(정리 4.3과 대칭성), $`T(\mathsf{true}):\mathsf{U}_0`이므로 변환 규칙에서 $`\mathsf{true}:T(\mathsf{true})`를 얻는다. 거짓 가지도 같다. $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`와 $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`를 쓴다. 두 변환은 조건식의 서로 다른 계산 규칙을 쓴다.

$$`\dfrac{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{true}:\mathsf{Bool}\qquad\mathsf{Bool}\equiv T(\mathsf{true})\qquad\Gamma,b{:}\mathsf{Bool}\vdash T(\mathsf{true}):\mathsf{U}_0}{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{true}:T(\mathsf{true})}\;\textsf{Conv}`

$$`\dfrac{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}\qquad\mathsf{Bool}\to\mathsf{Bool}\equiv T(\mathsf{false})\qquad\Gamma,b{:}\mathsf{Bool}\vdash T(\mathsf{false}):\mathsf{U}_0}{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{flip}:T(\mathsf{false})}\;\textsf{Conv}`

(3) 본문. $`\mathsf{body}`를 $`\mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}`로 쓴다. 변수 규칙에서 $`b:\mathsf{Bool}`을, 정리 4.3에서 가족 $`\Gamma,b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z):\mathsf{U}_0`를 얻는다. 여기에 (2)의 가지를 넣어 Bool-Elim을 적용하면 본문의 타입은 $`T(z)[b/z]=T(b)`이다.

$$`\dfrac{\Gamma,b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z):\mathsf{U}_0\qquad\Gamma,b{:}\mathsf{Bool}\vdash b:\mathsf{Bool}\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{true}:T(\mathsf{true})\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{flip}:T(\mathsf{false})}{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{body}:T(b)}\;\textsf{Bool-Elim}`

(4) 함수와 호출. (1)과 (3)에 Π-Intro를 적용하면 $`\Gamma\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)`이다. 여기에 $`\Gamma\vdash q:\mathsf{Bool}`로 Π-Elim을 적용하면 $`\mathsf{read}\ q`의 타입은 $`T(b)[q/b]`이다. $`T(b)`에서 $`b`가 자유롭게 나타나는 곳은 조건뿐이므로 이것은 $`T(q)`이다.

$$`\dfrac{\dfrac{\Gamma\vdash\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_0\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{body}:T(b)}{\Gamma\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)}\;\Pi\textsf{-Intro}\qquad\Gamma\vdash q:\mathsf{Bool}}{\Gamma\vdash\mathsf{read}\ q:T(q)}\;\Pi\textsf{-Elim}`

이 정리로 각 호출자가 할 수 있는 일이 정해진다. 변환을 거치면 $`\mathsf{read}\ \mathsf{true}:T(\mathsf{true})`는 $`\mathsf{read}\ \mathsf{true}:\mathsf{Bool}`이 되고, $`\mathsf{read}\ \mathsf{false}:T(\mathsf{false})`는 $`\mathsf{read}\ \mathsf{false}:\mathsf{Bool}\to\mathsf{Bool}`가 된다. 후자에는 Π-Elim으로 $`\mathsf{true}`를 적용할 수 있다. 입력선에서는 $`T(m)\equiv T(\mathsf{true})\equiv\mathsf{Bool}`이므로, 호출자는 $`m`을 실행하지 않고도 $`\mathsf{read}\ m`을 불 값으로 쓸 수 있다. 문맥의 변수 $`c{:}\mathsf{Bool}`에 대해서는 $`\mathsf{read}\ c:T(c)`까지만 얻는다. 변수인 조건에 맞는 계산 규칙이 없기 때문이다. 응답의 타입은 모드를 아는 만큼만 알려진다.

# 5.5 Lean 인코딩
%%%
tag := "ch22-s5"
number := false
%%%

공유 언어는 `E`, `Has`, `Conv`, `Step`을 4–9장에서 쓰도록 한 번만 선언한다. 5.2절과 5.3절의 타입 규칙은 각각 `Has`의 생성자 하나다. 각 규칙을 `example`로 보이되, 증명은 생성자 그 자체다.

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

문맥은 가장 새로운 가정이 머리에 오는 리스트이므로 `A :: Γ`가 $`\Gamma,x{:}A`이고, 곱·추상화·가족이 바인딩하는 변수는 `.var 0`이다. `Has.pi`의 첫 번째 전제는 `Γ`에서, 두 번째 전제는 `A :: Γ`에서 성립한다. Π-Form과 같다. `Has.lam`의 첫 번째 전제는 곱 전체의 형성이다. `Has.app`의 결론 `inst B a`는 공역의 인덱스 `#0`을 `a`로 바꾸고, 바인더가 하나 없어졌으므로 다른 자유 인덱스를 모두 하나씩 낮춘다. `Has.elim`의 가족은 `#0`이 $`z`인 `.bool :: Γ`에서 성립하고, 가족의 세 인스턴스는 모두 `inst P _` 꼴이다. 실행 규칙은 `Step.appFun`, `Step.appArg`, `Step.beta`, `Step.elimCond`, `Step.elimTrue`, `Step.elimFalse`이고, 변환 등식은 `Conv.beta`, `Conv.elimTrue`, `Conv.elimFalse`이다.

아래의 유도는 대부분 *점 생성자 표기*(dot-constructor notation) `.c a₁ … aₙ`를 쓴다. 이 표기는 기대 타입의 네임스페이스에 있는 생성자나 함수 `c`를 뜻한다. `Has` 증명이 올 자리에서 `.conv`는 `Has.conv`이고, `E`가 올 자리에서 `.lit true`는 `E.lit true`이며, `Lookup`이 올 자리에서 `.here`는 `Lookup.here`이다. 이 표기 덕에 유도가 종이 위의 규칙 이름에 가깝게 유지된다. 다만 기대 타입의 머리를 알 수 있어야 쓸 수 있고, 그렇지 않으면 전체 이름을 써야 한다.

설계 결정 두 가지는 이유를 밝혀 둘 만하다. 첫째, 제거자에는 가족을 명시해 둔다. Lean의 제거자는 이 가족을 *모티브*(motive)라 부른다. 검사기가 가지만 보고는 가족을 복원할 수 없기 때문이다. 가지 $`\mathsf{true}`와 $`\mathsf{false}`는 상수 가족 $`z.\mathsf{Bool}`에도, $`z.\,\mathsf{if}\ z\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{Bool}`에도 맞는다. 조건이 변수이면 두 가족은 서로 다른 결과 타입을 준다.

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

둘째, $`\mathsf{read}`는 가정하지 않고 정의한다. 문맥에 가정 $`f:\Pi b{:}\mathsf{Bool}.\,T(b)`가 있으면 $`f\,q:T(q)`는 Π-Elim을 한 번 쓰면 나온다.

```lean
example (hf : Has Γ f (.pi .bool (T (.var 0))))
    (hq : Has Γ q .bool) :
    Has Γ (.app f q) (T q) :=
  .app hf hq
```

일이 가정 `hf`로 옮겨 갔을 뿐이다. 이 예는 이 타입의 함수가 있다면 그 모든 함수에 대해 말하지만, 그런 함수가 존재하는지는 말해 주지 않으며, 가정한 $`f`는 실행되지도 않는다. 가지가 둘인 판독기는 두 가지를 묶는 제거자로 직접 써야 한다. $`\mathsf{read}`를 정의하면 곱의 원소를 실제로 보일 수 있고, 같은 항이 실행된다.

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

example : read true = true := rfl
example : read false true = false := rfl
example (b : Bool) : read b = readRec b := by
  cases b
  · rfl
  · rfl

end LeanSide
```

`(b : Bool) → T b`는 Lean의 의존 함수 타입이다. 결과가 `b`를 언급하지 않으면 `Bool → …`로 쓴다. Lean은 정의를 펼쳐 `T true`를 `Bool`로 계산하므로 `read true = true`가 `rfl`로 성립하고 `read false`도 적용할 수 있다. 대상 언어에서는 $`T(\mathsf{true})\equiv\mathsf{Bool}`가 우리가 직접 만드는 `Conv` 유도다.

`Bool.rec`는 Lean의 의존 제거자다. 인자로 모티브, `false`의 경우, `true`의 경우(Lean 생성자의 순서), 불 값을 받는다. 모티브는 *이름 붙인 인자*(named argument)로 넘긴다. `f (x := e)`는 `f`의 매개변수 중 이름이 `x`인 것(명시적이든 암시적이든)에 인자를 준다. 여기서는 `Bool.rec`의 암시적 모티브인데, 방금 말한 이유로 Lean이 추론하지 못한다. Lean의 코드 생성기는 재귀자를 컴파일하지 않으므로 `readRec`에는 `noncomputable`을 붙인다. 실행 코드는 만들어지지 않지만 정의는 증명 안에서 여전히 계산된다. `read`처럼 패턴 매칭으로 쓰면 같은 제거자로 만든 보조 함수로 번역되고, 컴파일러는 이를 처리할 수 있다. 마지막 예는 두 정의가 일치함을 검사한다.

# 5.6 Lean으로 쓴 판독기
%%%
tag := "ch22-s6"
number := false
%%%

정리 5.3의 Lean 증명은 종이 증명을 한 단계씩 따른다. de Bruijn 표기로 쓴 판독기는 다음과 같다.

```lean
namespace Dep

def read : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)
```

λ는 본문에서 `#0`을 바인딩하므로 조건 `.var 0`이 $`b`이다. 가족 `T (.var 0)`은 바인더 하나, 곧 가족 자신의 $`z` 아래에 있다. 그래서 거기서는 `#0`이 $`z`이고 $`b`는 `#1`일 것이다.

증명은 `have` 연쇄다. 전술 `have name : type := proof`는 `type`을 증명하고 `name`이라는 이름으로 지역 문맥에 넣는다. 이런 줄을 이어 쓰면 규칙의 전제를 하나씩 쌓을 수 있다. 마지막 `exact`가 규칙을 적용하고, 틀린 전제가 있으면 오류가 그곳을 가리킨다. `have`는 증명이 어떻게 만들어졌는지를 잊어버리므로, 나중 단계가 사용만 하고 들여다보지는 않는 유도에 알맞다.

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

`piTyped`는 (1)이다. 이름 붙인 인자 `(i := 0)`와 `(j := 0)`는 `Has.pi`의 암시적 레벨을 채우고 둘 다 `0`임을 기록한다. 그래서 결론의 `max 0 0`이 목표의 레벨 `0`이 된다. 이름 붙인 인자는 호출이 매개변수 이름에 의존한다는 위험이 있다. 이름은 타입의 일부가 아니므로, 공유 파일에서 `i`의 이름을 바꾸면 이 줄이 깨진다.

`family`는 Bool-Elim의 전제 (1)로, 머리가 $`z`인 문맥 `.bool :: .bool :: Γ`에서 성립한다. `onBranch`와 `offBranch`는 (2)이고, 그 타입은 `Has.elim`이 말하는 가족의 인스턴스다. Lean이 `.conv .lit (.symm T_true) (T_typed .lit)`를 `inst (T (.var 0)) (.lit true)` 타입으로 받아들이는 것은 `inst`가 그 식을 `T (.lit true)`로 계산하기 때문이다. 이것은 Lean이 구문 트리 위의 함수를 계산하는 것이고, 대상 언어의 변환은 가운데 인자 `.symm T_true`이다. 마지막 `exact`는 (3)에 이어 Π-Intro를 적용한다. 본문의 타입 `inst (T (.var 0)) (.var 0)`가 `.lam`이 요구하는 공역 `T (.var 0)`으로 계산된다. `readerAt`은 정리 5.3이며 `Has.app`을 한 번 쓴다. 결론 `inst (T (.var 0)) q`는 `T q`로 계산된다. 5.4절의 쓰임은 다음과 같다.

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

첫 번째 예에서 마지막 인자 `.bool`은 변환 규칙의 세 번째 전제다. 두 번째 예에서는 이름 붙인 인자 `(B := .bool)`가 화살표의 공역을 정한다. 그렇지 않으면 Lean이 `inst ?B (.lit true) = .bool`을 풀어야 하는데, 이것은 5.8절에서 다룰 종류의 등식이다. 세 번째 예는 `T_m`과 `T_true`를 이어, 호출자가 $`m`을 실행하지 않게 한다. 네 번째 예에서 모드는 문맥 $`[\mathsf{Bool}]`의 변수 $`\#0`이고 타입은 $`T(\#0)`로 남는다.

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
tag := "ch22-s7"
number := false
%%%

Π-Elim의 치환을 특이한 타입을 위한 장부 정리쯤으로 보고 싶어질 수 있다. 그러나 현실적인 실수를 보면 그렇지 않다. 화살표에서는 $`B[a/x]=B`이다. 그래서 화살표를 주로 생각하는 저자가 치환을 생략하는 두 번째 적용 규칙을 추가할 수 있다.

$$`\dfrac{\Gamma\vdash f:\Pi x{:}A.\,B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B}\;\textsf{App-Shortcut}`

화살표에서는 이 지름길이 Π-Elim과 일치한다. 그러나 의존 곱에서는 바인딩된 변수가 문맥으로 새어 나온다.

*예 5.3.* 문맥 $`c{:}\mathsf{Bool}`에서 정리 5.3 증명의 (4)는 $`\mathsf{read}:\Pi c{:}\mathsf{Bool}.\,T(c)`를 준다. 바인딩된 변수의 이름을 $`c`로 바꾼 것이다. de Bruijn 인덱스로는 이름이 아예 없고 $`\#0`만 있다. App-Shortcut으로 $`\mathsf{true}`에 적용하면 $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ \mathsf{true}:T(c)`가 나온다. 결과 타입이 문맥의 변수를 언급한다. Π-Intro를 적용하면 $`\vdash\lambda c.\,\mathsf{read}\ \mathsf{true}:\Pi c{:}\mathsf{Bool}.\,T(c)`이다. 이제 올바른 규칙으로 $`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}:T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`를 얻고, 한 번 더 적용하면 $`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}\ \mathsf{true}:\mathsf{Bool}`이다. 그런데 실행은 다른 결과를 낸다.

$$`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}\ \mathsf{true}\ \to_v\ \mathsf{read}\ \mathsf{true}\ \mathsf{true}\ \to_v\ (\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\ \to_v\ \mathsf{true}\ \mathsf{true}`

이 프로그램은 모드를 무시하고 언제나 즉시 모드로 응답한다. 그런데 지름길 때문에 타입은 $`\mathsf{false}`에 대해 질의 모드를 약속했다. 마지막 항은 값이 아니고 적용할 수 있는 규칙도 없다.

지름길은 Π-Elim을 대신하는 것이 아니라 그 곁에 추가된다. 지름길이 Π-Elim을 대체했다면 실수가 곧바로 드러났을 것이다. 빈 문맥에서 $`\mathsf{read}\ \mathsf{false}`가 존재하지 않는 변수를 언급하는 타입 $`T(\#0)`를 얻고, $`(\mathsf{read}\ \mathsf{false})\ \mathsf{true}`는 필요한 타입을 잃을 것이기 때문이다. 추가한 규칙이 위험한 것은 올바른 유도가 모두 그대로 살아남고 새 유도 중 일부만 틀리기 때문이다. Lean에서는 타입 판단을 복사해 모든 규칙을 두고 `appShortcut`만 더한다.

```lean
namespace BadApp

inductive HasBadApp : List E → E → E → Prop where
  | var : Lookup Γ i A → HasBadApp Γ (.var i) A
  | univ : HasBadApp Γ (.univ l) (.univ (l+1))
  | bool : HasBadApp Γ .bool (.univ 0)
  | lit : HasBadApp Γ (.lit b) .bool
  | pi : HasBadApp Γ A (.univ i) →
      HasBadApp (A :: Γ) B (.univ j) →
      HasBadApp Γ (.pi A B) (.univ (max i j))
  | lam : HasBadApp Γ (.pi A B) (.univ i) →
      HasBadApp (A :: Γ) b B →
      HasBadApp Γ (.lam b) (.pi A B)
  | app : HasBadApp Γ f (.pi A B) → HasBadApp Γ a A →
      HasBadApp Γ (.app f a) (inst B a)
  | appShortcut : HasBadApp Γ f (.pi A B) →
      HasBadApp Γ a A →
      HasBadApp Γ (.app f a) B
  | ite : HasBadApp Γ c .bool → HasBadApp Γ t A →
      HasBadApp Γ e A → HasBadApp Γ (.ite c t e) A
  | elim : HasBadApp (.bool :: Γ) P (.univ i) →
      HasBadApp Γ c .bool →
      HasBadApp Γ t (inst P (.lit true)) →
      HasBadApp Γ e (inst P (.lit false)) →
      HasBadApp Γ (.elim P c t e) (inst P c)
  | conv : HasBadApp Γ t A → Conv A B →
      HasBadApp Γ B (.univ i) → HasBadApp Γ t B

theorem ofHas (h : Has Γ t A) : HasBadApp Γ t A := by
  induction h with
  | var hl => exact .var hl
  | univ => exact .univ
  | bool => exact .bool
  | lit => exact .lit
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | lam _ _ ihP ihb => exact .lam ihP ihb
  | app _ _ ihf iha => exact .app ihf iha
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | elim _ _ _ _ ihP ihc iht ihe =>
    exact .elim ihP ihc iht ihe
  | conv _ hc _ iht ihB => exact .conv iht hc ihB
```

`ofHas`는 `Has`의 각 생성자를 같은 이름의 생성자로 보낸다. 그래서 `read_typed`를 비롯한 모든 올바른 유도는 잘못된 체계의 유도이기도 하다. 예 5.3의 유도와 그 실행은 다음과 같다.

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

`inner`에서 타입 `T (.var 0)`은 `read`의 공역을 그대로 가져온 것이다. 그래서 곱이 바인딩한 변수를 뜻하던 인덱스가 이제 문맥의 머리인 $`c`를 뜻한다. 그 뒤로는 모두 올바른 규칙을 쓴다. `stuck_no_step`에서 후보는 `appFun`과 `appArg`뿐인데, 둘 다 리터럴에서 출발하는 단계가 있어야 하고 그런 생성자는 없다. β에는 함수 자리에 λ 추상화가 있어야 한다.

이것은 지름길이 타입과 실행 사이의 연결을 깬다는 것을 보일 뿐, 올바른 규칙이 그 연결을 지킨다는 것을 보이지는 않는다. 후자는 언어 전체의 안전성 정리이고, 5.10절에서 이 책의 범위 밖이라고 밝힌다. 우리가 증명하는 것은 Π-Elim을 올바르게 만드는 재료다.

*보조정리 5.4 (의존 치환).* $`\Gamma\vdash a:A`이고 $`\Gamma,x{:}A\vdash t:B`이면 $`\Gamma\vdash t[a/x]:B[a/x]`이다. 특히 $`\Gamma,x{:}A\vdash B:\mathsf{U}_j`이면 $`\Gamma\vdash B[a/x]:\mathsf{U}_j`이다.

이 보조정리 덕분에 Π-Elim의 결론이 실행과 일치한다. $`\Gamma,x{:}A\vdash b:B`이고 $`a:A`이면 Π-Elim은 $`(\lambda x.\,b)\,a`에 타입 $`B[a/x]`를 주고, 보조정리는 그 β 단계의 결과 $`b[a/x]`에도 같은 타입을 준다. 둘째 문장은 가족의 인스턴스가 타입이어야 할 때마다 쓰인다. 변환 규칙의 세 번째 전제가 그 예다.

이 보조정리는 동시 치환에 관한 진술의 특수한 경우이고, 동시 치환에 관한 진술은 귀납이 통한다. 치환 $`\sigma`는 각 인덱스 $`\#i`를 식 $`\sigma(i)`로 보내고, $`t[\sigma]`는 그 작용이다. $`\Gamma`의 모든 가정 $`\#i:C`에 대해 $`\Delta\vdash\sigma(i):C[\sigma]`이면 “$`\sigma`가 $`\Gamma`를 $`\Delta`로 보낸다”고 한다. 일반적인 진술은 이렇다. $`\Gamma\vdash t:S`이고 $`\sigma`가 $`\Gamma`를 $`\Delta`로 보내면 $`\Delta\vdash t[\sigma]:S[\sigma]`이다. 보조정리 5.4는 $`\#0`을 $`a`로, $`\#(i+1)`을 $`\#i`로 보내는 치환을 쓴다. 이 치환은 $`\Gamma,x{:}A`를 $`\Gamma`로 보낸다.

*증명.* $`\Gamma\vdash t:S`의 유도에 대한 귀납으로, 모든 $`\Delta`와 $`\sigma`에 대해 보인다. 우주, $`\mathsf{Bool}`, 리터럴의 규칙에는 변수가 없다. 조건식은 귀납가정에서 곧바로 나온다.

*경우 var.* $`\sigma`가 $`\Gamma`를 $`\Delta`로 보낸다는 것이 바로 $`\Delta\vdash\sigma(i):S[\sigma]`라는 뜻이다.

*경우 Π-Form과 Π-Intro.* 두 번째 전제는 $`\Gamma,x{:}A`에서 성립하므로, 귀납가정은 들어 올린 치환 $`\sigma^{\uparrow}`로 쓴다. 이 치환은 $`\#0`을 그대로 두고 $`\#(i+1)`을 $`\sigma(i)`의 자유 인덱스를 하나씩 올린 식으로 보낸다. 따라서 $`\Gamma,x{:}A`를 $`\Delta,x{:}A[\sigma]`로 보낸다. 새 변수의 타입이 맞는 것은 이름 바꾸기와 치환이 서로 교환된다는 법칙 덕분이다. 옛 변수 $`\#(i+1)`이 더 큰 문맥에서도 자기 타입을 유지하는 것은 *약화*(weakening) 덕분이다. 약화는 가정을 하나 추가하는 이름 바꾸기 보조정리의 사례이며 같은 귀납으로 앞서 증명했다.

*경우 Π-Elim.* 귀납가정에서 $`f[\sigma]:\Pi x{:}A[\sigma].\,B[\sigma^{\uparrow}]`와 $`a[\sigma]:A[\sigma]`를 얻으므로, Π-Elim은 타입 $`B[\sigma^{\uparrow}][a[\sigma]/x]`를 준다. 목표는 $`B[a/x][\sigma]`이고, 둘은 교환 법칙 $`B[a/x][\sigma]=B[\sigma^{\uparrow}][a[\sigma]/x]`로 같다. Π-Elim의 치환이 보조정리의 치환과 만나는 곳이 여기다.

*경우 Bool-Elim.* 가족은 공역처럼 $`\sigma^{\uparrow}`로 처리하고, 가족의 세 인스턴스는 같은 교환 법칙으로 고쳐 쓴다. 리터럴은 대입해도 변하지 않는다.

*경우 Conv.* 이 규칙에는 $`A[\sigma]\equiv B[\sigma]`가 필요하다. 변환이 치환에 대해 닫혀 있다는 것은 $`A\equiv B`에 대한 귀납으로 보인다. 합동과 동치 단계, 조건식의 등식은 그대로 보존되고 β는 교환 법칙으로 보존된다.

Lean 증명은 공유 언어의 보조 파일에 있다. `Has.subst`가 일반 진술이며 `SubOK Δ σ Γ`는 “$`\sigma`가 $`\Gamma`를 $`\Delta`로 보낸다”는 뜻이다. `SubOK.lift`는 들어 올린 치환이고 `Has.rename`의 사례인 `Has.weaken`을 쓴다. 교환 법칙은 `sub_inst`이고 `Conv.sub`는 변환이 치환에 대해 닫혀 있다는 사실이다. 보조정리 5.4는 `Has.inst`이며 그 둘째 문장은 `Has.inst_type`이다.

```lean
example (ha : Has Γ a A) (h : Has (A :: Γ) t B) :
    Has Γ (inst t a) (inst B a) :=
  Has.inst ha h

example :
    Has [] (.app read (.lit false)) (T (.lit false)) :=
  Has.inst .lit (readerAt (Γ := [.bool]) (.var .here))
```

두 번째 예는 $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ c:T(c)`에 $`\mathsf{false}`를 대입한다. 같은 치환을 지름길의 판단 $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ \mathsf{true}:T(c)`에 적용하면 $`\mathsf{read}\ \mathsf{true}:T(\mathsf{false})`가 나오고, 실행은 이를 반박한다. 보조정리의 잘못이 아니다. 올바른 규칙이 결코 유도하지 않는 전제를 지름길이 유도한 것이다.

# 5.8 실용적인 보조정리와 함정
%%%
tag := "ch22-s8"
number := false
%%%

*λ의 역전은 한 걸음이 아니다.* 1부에서는 $`\lambda x.\,b:A`의 유도가 반드시 λ 규칙으로 끝났고 `cases`가 그것을 바로 찾았다. 여기서는 변환 규칙이 어떤 유도의 끝에든 올 수 있다. 예를 들어 $`\mathsf{flip}`의 타입 $`T(\mathsf{false})`는 조건식이다.

```lean
example : Has [] flipBit (T (.lit false)) :=
  .conv flipBit_typed (.symm T_false) (T_typed .lit)
```

`Has Γ (.lam b) C`를 경우로 나누면 `lam`과 `conv` 두 경우가 나온다. `conv` 경우에는 같은 항에 대한 다른 유도가 들어 있고, 그 유도도 `conv`로 끝날 수 있다. 성립하는 것은 어떤 곱이 그 타입으로 변환된다는 것이며, 귀납으로 증명한다.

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

`generalize ht : E.lam b = t at h`는 `h` 안의 `.lam b`를 새 변수 `t`로 바꾸고 `ht`를 기록한다. 유도에 대한 귀납은 항이 변수여야 하기 때문이다. 이후 항이 λ 추상화가 아닌 각 경우에는 `E.lam b = E.var i` 같은 불가능한 등식이 남고, `cases ht`가 이를 닫는다. `conv` 경우의 귀납가정은 옛 타입으로 변환되는 곱을 주고, `Conv.trans`가 그것을 늘려 준다. `at h`를 빼먹으면 목표만 일반화되어 귀납이 실패한다.

이 보조정리는 $`\Pi x{:}A'.\,B'\equiv C`를 준다. $`C=\Pi x{:}A.\,B`이면 $`A'\equiv A`와 $`B'\equiv B`를 얻고 싶은데, 이것은 변환 아래에서 Π가 단사라는 성질이며 5.10절에서 논의하고 이 책은 증명하지 않는다. 그러므로 “$`\lambda x.\,b:\Pi x{:}A.\,B`이면 $`x{:}A\vdash b:B`”를 `sorry`로 진술해 simp 집합에 넣어서는 안 된다. 증명하지 않은 재작성은 이후의 모든 `simp` 증명을 그 재작성만큼 믿을 수 없게 만든다. 참인 보조정리 `Has.lam_inv`를 `obtain`으로 직접 쓴다. 어차피 그 존재 한정과 변환은 `simp`에 쓸모가 없다.

*적용의 결과 타입은 계산된다.* `Has.app`의 결론 `inst B a`는 함수 적용이다. 그래서 아래 목표에 `apply Has.app`을 쓰면 미지의 `?B`에 대해 `inst ?B ?a = T (.lit true)`를 풀어야 한다. Lean의 단일화는 재귀 함수를 역으로 풀지 못한다.

```lean -keep +error
example :
    Has [] (.app read (.lit true)) (T (.lit true)) := by
  apply Has.app
```

`exact .app read_typed .lit`는 성공한다. 타입을 비교하기 전에 `read_typed`가 `?B`를 정하기 때문이다. 순서가 이렇게 유리하지 않으면 `change e`로 목표를 고쳐 쓸 수 있다. 이것은 두 식이 정의적으로 같을 때, 곧 Lean이 정의를 펼치고 계산하면 같아질 때 목표를 `e`로 바꾼다. `show e`도 같은 일을 하고 도달한 목표를 기록한다. 둘 다 증명하는 내용은 바꾸지 못한다.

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

# 5.9 한계와 경계 사례
%%%
tag := "ch22-s9"
number := false
%%%

정리 5.3은 이 장의 한계도 보여 준다. 응답의 타입 $`T(q)`는 모드 $`q`를 언급한다. 많은 호출의 로그처럼 응답만 받는 구성 요소는 $`q`를 잃었으므로, 저장된 모든 응답에 맞는 단일 타입 $`T(\ldots)`는 없다. 6장은 모드와 응답을 의존 쌍 $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`로 함께 보관하고 함수 $`\mathsf{consume}`으로 소비한다. 이어지는 문단들은 정의를 경계에서 시험한다.

*변수가 나타나지 않는 곱은 화살표다.* `arr A B`는 공역이 `B`를 하나 올린 식인 곱이다. 이것을 인스턴스화하면 법칙 `inst_ren_succ`로 `B`가 돌아오므로, Π-Elim은 1부의 적용 규칙으로 특수화된다.

```lean
example (hf : Has Γ f (arr A B)) (ha : Has Γ a A) :
    Has Γ (.app f a) B :=
  Has.app' hf ha (inst_ren_succ B a)
```

여기서 `rfl`로는 되지 않는다. `B`가 변수이므로 인스턴스화를 계산할 수 없고, 이 법칙은 `B`에 대한 귀납으로 증명한다.

*상수 가족에서는 두 가지의 타입이 같아야 한다.* 상수 가족 `.bool`에서는 두 가지가 모두 불 값이어야 한다. $`\mathsf{flip}`의 본문이 이런 제거다.

```lean
example (h : Has Γ c .bool) :
    Has Γ (.elim .bool c (.lit false) (.lit true)) .bool :=
  .elim .bool h .lit .lit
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

타입에서도 마찬가지다. $`T(b)`는 조건식의 두 등식 어느 쪽에도 맞지 않으므로, 변환으로는 그 타입에서 $`\mathsf{Bool}`이나 $`\mathsf{Bool}\to\mathsf{Bool}`로 가는 단계가 없다. $`\mathsf{read}\ b`를 쓰려는 프로그램은 $`b`로 다시 분기해야 한다.

*예 5.4.* 바인더 아래의 치환은 끼워 넣는 식의 자유 인덱스를 올린다. $`B=\Pi z{:}\mathsf{U}_0.\,\#1`에서 $`z` 아래의 $`\#1`은 $`B[a/x]`가 바꿀 변수다. 인자가 바깥 문맥의 자유 변수 $`\#2`이면 같은 변수가 $`z` 아래에서는 바인더 하나만큼 더 멀리 있으므로 $`B[\#2/x]=\Pi z{:}\mathsf{U}_0.\,\#3`이다.

```lean
example : inst (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := rfl

example : lift (single (.var 2)) 1 = .var 3 := rfl
```

`lift (single (.var 2))`는 `1`을 `ren Nat.succ (.var 2)`, 곧 `.var 3`으로 보낸다. 올리지 않으면 결과는 $`\Pi z{:}\mathsf{U}_0.\,\#2`가 되는데, 이 $`\#2`는 바깥 문맥에서 $`\#1`이라 부르는 변수를 가리킨다. 다른 변수가 잘못 센 인덱스에 붙잡힌 것이다. 보조정리 5.4의 바인더 경우가 쓰는 것이 바로 이 올림이다.

*뒤집힌 문맥은 적형이 아니지만 타입 판단은 알아채지 못한다.* 문맥 $`b{:}\mathsf{Bool},\ r{:}T(b)`는 가장 새로운 것이 앞에 오는 `[T (.var 0), .bool]`이고, 이를 뒤집은 `[.bool, T (.var 0)]`에서는 가장 오래된 항목 `T (.var 0)`이 빈 문맥에서 타입이어야 한다. 부정을 증명하려면 5.8절의 기법을 두 번 쓴다. `Has [] (T (.var 0)) _`의 유도가 변환으로 끝날 수 있기 때문이다.

```lean
example : WF [T (.var 0), .bool] :=
  .cons (.cons .nil .bool) (T_typed (.var .here))

theorem Has.not_var_nil (h : Has [] (.var i) A) :
    False := by
  generalize hΓ : ([] : List E) = Γ at h
  generalize ht : E.var i = t at h
  induction h with
  | var hl => cases hΓ; cases hl
  | conv _ _ _ ih _ => exact ih hΓ ht
  | _ => cases ht

theorem Has.ite_cond (h : Has Γ (.ite c t e) A) :
    Has Γ c .bool := by
  generalize hx : E.ite c t e = x at h
  induction h with
  | ite hc _ _ => cases hx; exact hc
  | conv _ _ _ ih _ => exact ih hx
  | _ => cases hx

theorem reversed_not_wf : ¬ WF [.bool, T (.var 0)] := by
  intro h
  cases h with
  | cons hOld _ =>
    cases hOld with
    | cons _ hT => exact (Has.ite_cond hT).not_var_nil

example : Has [.bool, T (.var 0)] (.var 1) (T (.var 2)) :=
  .var (.there .here)

end Dep
```

`Has.not_var_nil`에서는 문맥과 항을 모두 일반화한다. `var` 경우에는 빈 문맥이 필요하고 다른 경우에는 항이 필요하기 때문이다. `reversed_not_wf`에서는 `cases`를 두 번 써서 가장 오래된 항목에 이른다. 그 전제 `hT`는 `T (.var 0)`이 빈 문맥에서 타입이라고 주장한다. 마지막 예는 경고다. `Has`는 문맥을 검사하지 않으므로 뒤집힌 문맥에서도 `#1`은 여전히 타입 `T (.var 2)`를 받는데, 이 타입은 문맥에 없는 위치를 가리킨다. 이 유도는 유효하지만 의미가 없다. 그래서 정리는 모든 문맥에 대해 진술하고 적형 문맥에서만 해석한다.

# 5.10 이 장 너머
%%%
tag := "ch22-s10"
number := false
%%%

5.7절에서는 지름길 때문에 타입이 붙은 프로그램이 막힐 수 있음을 보였다. 올바른 규칙으로 타입이 붙은 닫힌 프로그램은 결코 막히지 않는다는 것이 의존 언어 전체의 안전성 정리다. 보존 절반은 3장을 따르고 β 경우에 보조정리 5.4를 쓰겠지만, 한 단계가 비어 있다. $`\lambda x.\,b:\Pi x{:}A.\,B`의 유도는 변환으로 끝날 수 있고, `Has.lam_inv`가 돌려주는 것은 $`x{:}A'\vdash b:B'`와 $`\Pi x{:}A'.\,B'\equiv\Pi x{:}A.\,B`뿐이다. $`a:A`를 $`b`에 대입해 $`B[a/x]`에 도달하려면 $`A\equiv A'`와 $`B'\equiv B`, 곧 변환 아래에서 Π가 단사라는 성질이 필요하다. 이것은 합류성(Church–Rosser 성질)에서 나온다. 변환 가능한 식은 계산하면 공통 식에 이르고, 곱은 곱으로만 계산된다. 합류성에서 $`\mathsf{Bool}\to\mathsf{Bool}\not\equiv\mathsf{Bool}`도 나오며, 5.9절은 이를 비형식적으로 썼다. β, 조건식, 의존 제거자에 대해서는 보통 병렬 환원으로 증명한다. 증명이 길어 이 책의 범위를 넘는다.

3장의 안전성 정리는 1부의 단순한 조각에서만 성립한다. 4장의 매장(embedding)은 1부의 유도를 이 언어로 옮길 뿐, 이 언어만 타입을 붙일 수 있는 $`\mathsf{read}` 같은 프로그램에 그 정리를 옮겨 주지는 않는다. 그런 프로그램에 대해서는 5.6절의 실행과 5.7절의 반례를 제시하는 데 그친다.

곱은 타입에 대한 양화도 한다. 다형 항등 함수의 타입 $`\Pi X{:}\mathsf{U}_0.\,X\to X`는 정의역도 그 우주의 원소이므로 $`\mathsf{U}_1`에 속한다. 반면 System F의 $`\forall X.\,X\to X`는 비술어적(impredicative)이어서, 양화하는 타입들과 같은 종류의 타입이다. 비교는 Pierce의 _Types and Programming Languages_ 23장과 Aspinall·Hofmann의 “Dependent Types”(_Advanced Topics in Types and Programming Languages_)를 보라.

# 5.11 이 장에서 새로 나온 Lean 구성 요소
%%%
tag := "ch22-s11"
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
  * `.c a₁ … aₙ`
  * 점 생성자 표기. 기대 타입의 네임스페이스에 있는 생성자나 함수 `c`를 뜻한다.
  * 5.5
*
  * `change e`, `show e`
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
