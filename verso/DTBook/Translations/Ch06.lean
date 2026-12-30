-- English SHA-256: 186894ad11ad0591fd290363777363416990debcf7146bb5758b73c39472f32f
-- Terminology SHA-256: 99c1c21e15ebea6ec0e3e0be64d4e8e7afdf67edbb7ef489c132664b32a6cee4
import VersoManual
import DTBook.Disclosure
import DTBook.Translations.Ch05
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch06
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "의존 쌍" =>
%%%
tag := "ch06"
file := "chapter-06"
number := false
%%%

:::chapterGuide
*이 장에서.* 의존 쌍과 그 사영을 정의하고, 패킷 소비자의 타입 유도를 구하며, Lean 내장 Sigma 타입과 비교한다.

*선수 지식.* 5장(의존 곱, 타입 안의 치환, 신호 판독기).

*이어지는 내용.* 7장에서는 동일성 타입과 등식 증거를 따라가는 수송을 더한다.
:::

*Lean 4* · [DTBook.Lang.Dep](lean/Dep.html) (`Packet`과 쌍 규칙) · [DTBook.Demo.Ch06](lean/Ch06.html) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [의존 쌍](glossary/index.html#term-dependent-pair)
  * $`\Sigma x{:}A.\,B`
  * 둘째 성분의 타입 $`B[a/x]`가 첫째 성분 $`a : A`에 따라 정해지는 쌍 타입
  * [§6.2](chapter-06/index.html#ch06-v2-s2)
*
  * [사영](glossary/index.html#term-projection)
  * `fst p`, `snd p`
  * 의존 쌍에서 저장된 태그와 태그에 의존하는 탑재 값을 꺼내는 연산
  * [§6.1](chapter-06/index.html#ch06-v2-s1)
*
  * [모티브](glossary/index.html#term-motive)
  * $`z.(T(z)\to\mathsf{Bool})`
  * 사영된 태그 `fst p`에 따라 소비자 가지 처리기의 타입을 색인하는 반환 타입 가족
  * [§6.1](chapter-06/index.html#ch06-v2-s1)
*
  * [변환](glossary/index.html#term-conversion)
  * `Conv.fstPair`
  * 타입 내부에서 `T(fst ⟨a, v⟩)`를 `T(a)`로 단순화하는 사영 계산 등식
  * [§6.3](chapter-06/index.html#ch06-v2-s3)
:::

저장된 응답을 꺼냈을 때 타입은 어디서 얻을까? 패킷이 원래 모드와 응답을 함께 담으므로 첫째 사영을 보면 둘째 사영을 어떻게 읽을지 알 수 있다. 두 사영을 이용해 불 값을 내는 소비자의 타입을 유도한다.

# 6.1 모드를 잃은 응답
%%%
tag := "ch06-v2-s1"
number := false
%%%

$`\mathsf{read}`의 호출자는 모드를 알기 때문에 응답을 쓸 수 있다. 이번에는 어떤 장치가 모드와 그 모드로 준 응답의 쌍, 곧 패킷을 저장하고, 다른 구성 요소가 나중에 그 패킷을 받아 불 값 하나를 만든다고 하자. 소비하는 쪽은 저장된 모드에 따라 갈라져야 한다. $`\mathsf{true}`이면 응답이 곧 불 값이고, $`\mathsf{false}`이면 응답이 함수이므로 신호 $`\mathsf{true}`를 넣는다. 곱 $`\mathsf{Bool}\times(\mathsf{Bool}\to\mathsf{Bool})`로는 이런 쌍의 타입을 쓸 수 없다. 모드가 $`\mathsf{true}`인 패킷의 응답은 함수가 아니라 불 값이기 때문이다. 둘째 성분의 타입이 첫째 성분에 따라 달라진다.

$`\langle a,v\rangle`은 $`a`와 $`v`의 쌍이다. 쌍에서 성분을 꺼내는 연산을 *사영*이라 하며, $`\mathsf{fst}\ p`와 $`\mathsf{snd}\ p`는 $`p`의 첫째 성분과 둘째 성분이다. 소비 함수는 다음과 같다.

$$`\mathsf{consume}=\lambda p.\,(\mathsf{case}\ \mathsf{fst}\ p\ \mathsf{return}\ z.(T(z)\to\mathsf{Bool})\ \mathsf{of}\ \mathsf{true}\Rightarrow\lambda x.\,x\mid\mathsf{false}\Rightarrow\lambda g.\,g\ \mathsf{true})\ (\mathsf{snd}\ p)`

이 case 식을 $`\mathsf{sel}`이라 하자. 이 식은 저장된 모드 $`\mathsf{fst}\ p`로 그 모드의 응답을 받는 함수를 고르고, $`\mathsf{consume}`는 그 함수를 $`\mathsf{snd}\ p`에 적용한다. 이 항에 타입이 있다는 것은 6.4절의 정리 6.3이다. 먼저 실행해 본다.

*예 6.1.* 실행은 값 호출이므로 $`\mathsf{consume}`의 인자를 먼저 계산하고, 쌍에서는 왼쪽 성분을 오른쪽보다 먼저 계산한다. 패킷 $`\langle\mathsf{true},\mathsf{read}\ \mathsf{true}\rangle`에서는 왼쪽 성분이 이미 값이고, 오른쪽 성분은 예 5.1처럼 실행된다.

$$`\begin{aligned}\mathsf{consume}\ \langle\mathsf{true},\mathsf{read}\ \mathsf{true}\rangle&\to_v^{2}\mathsf{consume}\ \langle\mathsf{true},\mathsf{true}\rangle\\&\to_v\mathsf{sel}[\langle\mathsf{true},\mathsf{true}\rangle/p]\ (\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle)\\&\to_v^{2}(\lambda x.\,x)\ (\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle)\\&\to_v(\lambda x.\,x)\ \mathsf{true}\\&\to_v\mathsf{true}\end{aligned}`

처음 두 걸음은 쌍 안에서 응답을 계산하고, β 걸음은 $`p` 자리에 패킷을 넣는다. 이어서 첫째 사영이 $`\mathsf{true}`로 계산되고, case가 첫째 가지를 고르고, 둘째 사영이 $`\mathsf{true}`로 계산되며, 마지막 β 걸음이 그 값을 돌려준다.

*예 6.2.* 패킷 $`\langle\mathsf{false},\mathsf{read}\ \mathsf{false}\rangle`에 저장된 응답은 함수 $`\mathsf{flip}`이고, 소비 함수는 여기에 신호 $`\mathsf{true}`를 넣는다. 응답을 계산하는 두 걸음과 $`\mathsf{consume}`의 β 걸음 뒤에 사영과 case가 둘째 가지를 고르고, 둘째 사영이 $`\mathsf{flip}`를 돌려준다. 마지막 세 걸음은 선택된 함수의 β 걸음과 2장의 호출이다.

$$`(\lambda g.\,g\ \mathsf{true})\ \mathsf{flip}\ \to_v\ \mathsf{flip}\ \mathsf{true}\ \to_v\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{false}`

그래서 $`\mathsf{consume}`를 $`\langle\mathsf{false},\mathsf{read}\ \mathsf{false}\rangle`에 적용한 호출은 $`\mathsf{flip}\ \mathsf{true}`에 이르고, 이는 $`\mathsf{false}`이다. 두 예에서 저장된 모드가 저장된 응답의 정체를 소비하는 쪽에 알려 주었다.

# 6.2 형성과 도입
%%%
tag := "ch06-v2-s2"
number := false
%%%

*의존 쌍*은 $`\langle a,v\rangle` 꼴의 원소로, 타입 $`\Sigma x{:}A.\,B`에 속한다. 첫째 성분 $`a`는 $`A`의 원소이고 둘째 성분 $`v`는 $`B[a/x]`의 원소이다. 이 타입은 “첫째 성분이 둘째 성분의 타입을 정하는 쌍”으로 읽는다. 변수 $`x`는 $`B`에서 묶여 첫째 성분의 이름이 되며, $`\Pi x{:}A.\,B`에서와 같다. $`\Pi x{:}A.\,B`의 함수는 모든 $`a`에 응답을 돌려주지만, $`\Sigma x{:}A.\,B`의 쌍은 $`a` 하나에 대한 응답을 그 $`a`와 함께 담는다. $`x`가 $`B`에 나타나지 않으면 두 성분을 잇는 것이 없으므로 이 타입은 $`A`와 $`B`의 보통 곱이다(6.8절).

*정의 6.1 (의존 쌍).* $`\Sigma x{:}A.\,B`에서 변수 $`x`는 $`B`에서 묶인다. 쌍 $`\langle a,v\rangle`은 아무것도 묶지 않고 주석도 달지 않는다. 타입 규칙은 형성과 도입이다.

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash B:\mathsf{U}_j}{\Gamma\vdash\Sigma x{:}A.\,B:\mathsf{U}_{\max(i,j)}}\;\Sigma\textsf{-Form}\qquad\dfrac{\Gamma\vdash\Sigma x{:}A.\,B:\mathsf{U}_i\qquad\Gamma\vdash a:A\qquad\Gamma\vdash v:B[a/x]}{\Gamma\vdash\langle a,v\rangle:\Sigma x{:}A.\,B}\;\Sigma\textsf{-Intro}`

Σ-Form은 Π와 마찬가지로 두 전제의 우주 레벨 가운데 높은 쪽을 택한다. 둘째 전제는 확장된 문맥에서의 판단이고, 그 덕분에 $`B`가 $`x`를 언급할 수 있다. 패킷에서는 두 레벨이 모두 $`0`이므로 $`\mathsf{Packet}:\mathsf{U}_0`이다.

Σ-Intro는 이렇게 읽는다. (1) $`\Sigma x{:}A.\,B`가 타입이고, (2) $`a`가 $`A`의 원소이고, (3) $`v`가 가족 $`B`가 $`a`에 주는 타입의 원소이면, $`\langle a,v\rangle`는 $`\Sigma x{:}A.\,B`의 원소이다. 둘째 성분의 타입은 Π-Elim의 결과 타입처럼 첫째 성분을 치환해서 계산한다. 쌍에는 주석이 없으므로 쌍만 봐서는 어느 가족으로 만든 것인지 알 수 없다. 쌍 $`\langle\mathsf{true},\mathsf{true}\rangle`은 $`\Sigma b{:}\mathsf{Bool}.\,T(b)`의 원소이다. $`\mathsf{true}:T(\mathsf{true})`이기 때문이다. 동시에 $`\Sigma b{:}\mathsf{Bool}.\,\mathsf{Bool}`의 원소이기도 하다. 두 타입 중 어느 쪽을 뜻하는지는 첫째 전제가 정한다.

변환은 Σ 타입과 쌍 안에서도 합동이다(4장). $`A\equiv A'`이고 $`B\equiv B'`이면 $`\Sigma x{:}A.\,B\equiv\Sigma x{:}A'.\,B'`이며, $`a\equiv a'`이고 $`v\equiv v'`이면 $`\langle a,v\rangle\equiv\langle a',v'\rangle`이다. 그러나 둘째 성분의 타입이 $`B[a/x]`와 변환 가능하기만 한 경우에는 이 합동이 필요하지 않다. $`v:C`이고 $`C\equiv B[a/x]`이고 $`B[a/x]:\mathsf{U}_j`이면 변환 규칙이 $`v:B[a/x]`을 주고, 그러면 셋째 전제가 성립한다.

# 6.3 사영과 계산
%%%
tag := "ch06-v2-s3"
number := false
%%%

*정의 6.2 (사영).* 두 *사영*은 쌍을 분해한다. 타입 규칙은 다음과 같다.

$$`\dfrac{\Gamma\vdash p:\Sigma x{:}A.\,B}{\Gamma\vdash\mathsf{fst}\ p:A}\;\Sigma\textsf{-Fst}\qquad\dfrac{\Gamma\vdash p:\Sigma x{:}A.\,B}{\Gamma\vdash\mathsf{snd}\ p:B[\mathsf{fst}\ p/x]}\;\Sigma\textsf{-Snd}`

변환은 계산식 $`\mathsf{fst}\ \langle a,b\rangle\equiv a`와 $`\mathsf{snd}\ \langle a,b\rangle\equiv b`를 포함하고 $`\mathsf{fst}`와 $`\mathsf{snd}` 안에서도 합동이다. 실행은 값 호출이며 왼쪽을 오른쪽보다 먼저 한다.

$$`\dfrac{a\to_v a'}{\langle a,b\rangle\to_v\langle a',b\rangle}\;\textsf{Pair-L}\qquad\dfrac{v\ \text{value}\qquad b\to_v b'}{\langle v,b\rangle\to_v\langle v,b'\rangle}\;\textsf{Pair-R}`

$$`\dfrac{p\to_v p'}{\mathsf{fst}\ p\to_v\mathsf{fst}\ p'}\;\textsf{Fst-Arg}\qquad\dfrac{u\ \text{value}\qquad w\ \text{value}}{\mathsf{fst}\ \langle u,w\rangle\to_v u}\;\textsf{Fst-Pair}\qquad\dfrac{p\to_v p'}{\mathsf{snd}\ p\to_v\mathsf{snd}\ p'}\;\textsf{Snd-Arg}\qquad\dfrac{u\ \text{value}\qquad w\ \text{value}}{\mathsf{snd}\ \langle u,w\rangle\to_v w}\;\textsf{Snd-Pair}`

값 두 개의 쌍은 그 자체로 값이다. $`\Sigma x{:}A.\,B` 같은 타입도 5장에서처럼 값이다.

Σ-Snd는 풀어 읽어야 한다. $`p`가 $`\Sigma x{:}A.\,B`의 원소이면 $`\mathsf{snd}\ p`는 $`B`의 원소인데, 이때 $`x` 자리에 $`\mathsf{fst}\ p`가 들어간다. 같은 패킷의 첫째 성분을 타입 가족에 넣으면 그 패킷의 둘째 성분의 타입을 얻는다. Π-Elim에서는 호출자가 인자를 주지만 여기서는 아무도 주지 않는다. 둘째 성분이 맞는다고 보장되는 첫째 성분은 바로 옆에 저장된 것뿐이고, 규칙은 그 성분을 식 $`\mathsf{fst}\ p`로 가리킨다. 이 식은 계산하지 않는다. $`p`가 변수이면, 이를테면 $`\mathsf{consume}`의 본체에서는, 계산할 것이 없으므로 $`B[\mathsf{fst}\ p/x]`는 $`p`를 언급하는 열린 타입으로 남는다. 규칙이 $`B[b/x]`이라고 말하면, 곧 다른 $`b`를 쓰면 무엇이 깨지는지는 6.4절에서 본다.

쌍의 사영은 계산되고, 그 타입도 계산된다. $`\langle a,v\rangle`를 $`v:B[a/x]`로 유도했다면 Σ-Snd는 $`\mathsf{snd}\ \langle a,v\rangle`에 타입 $`B[\mathsf{fst}\ \langle a,v\rangle/x]`을 준다. 가족을 $`\lambda x.\,B`로 쓰면 이 타입은 먼저 $`(\lambda x.\,B)\ (\mathsf{fst}\ \langle a,v\rangle)`와 변환된다. 이어서 $`\mathsf{fst}\ \langle a,v\rangle\equiv a`와 적용의 합동에 따라 $`(\lambda x.\,B)\ a`과 변환되고, β에 따라 $`B[a/x]`과 변환된다. 이것이 성분이 처음 받은 타입이다. 변환 규칙은 도착 타입 $`B[a/x]`도 타입이어야 한다고 요구하며, $`x{:}A\vdash B:\mathsf{U}_j`이면 보조정리 5.4가 이를 준다. 쌍의 사영을 언급하는 타입을 간단히 하려고 이 식들을 이 방향으로 쓴다.

*예 6.3.* 패킷 $`\langle\mathsf{false},\mathsf{flip}\rangle`을 보자. Σ-Snd는 $`\mathsf{snd}\ \langle\mathsf{false},\mathsf{flip}\rangle`에 타입 $`T(\mathsf{fst}\ \langle\mathsf{false},\mathsf{flip}\rangle)`를 준다. 조건식의 합동과 $`\mathsf{fst}`의 계산식에서 $`T(\mathsf{fst}\ \langle\mathsf{false},\mathsf{flip}\rangle)\equiv T(\mathsf{false})`가 나오고, 정리 4.3에서 $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`가 나오며, 이 타입은 $`\mathsf{U}_0`에 속한다. 그래서 식 $`\mathsf{fst}\ \langle\mathsf{false},\mathsf{flip}\rangle`이 리터럴이 아닌데도 이 패킷의 둘째 성분에 신호 $`\mathsf{true}`를 적용할 수 있다. 변환은 타입 안에서만 쓰였고, 실행은 쓰지 않았다.

*단계별 추적: de Bruijn 구문에서의 사영 치환.* 자기 참조 사영 타입 부여가 기계적으로 어떻게 작동하는지 보려고 두 상황에서 `inst (T (.var 0)) (.fst p)`를 추적해 보자. `Packet = .sigma .bool (T (.var 0))` 안에서 가족 `B = T (.var 0)`은 `.ite (.var 0) .bool (arr .bool .bool)`이고, 그 안의 `#0`은 쌍에 묶인 태그 변수를 가리킨다. 첫째, 변수 `p`가 `.var 0`인 열린 문맥 `Packet :: Γ`에서 `Has.snd`는 `inst (T (.var 0)) (.fst (.var 0))`를 계산한다. 동시 치환이 조건 자리의 `#0`을 `.fst (.var 0)`로 바꾸고 닫힌 두 가지 `.bool`과 `arr .bool .bool`은 그대로 두어 열린 구문 트리 `T (.fst (.var 0))`를 돌려준다. 둘째, 예 6.3의 구체적인 쌍 `p = .pair (.lit false) flipBit`에서도 `Has.snd`는 규칙 적용 시점에 사영을 미리 줄이지 *않고* 축약 전 치환 결과인 `T (.fst (.pair (.lit false) flipBit))`를 그대로 돌려주며, 뒤이어 두 번의 명시적 변환 단계(`Conv.ite .fstPair .refl .refl`과 `T_false`)가 그 타입을 `arr .bool .bool`로 단순화한다.

:::annotatedFormula
의존 쌍 도입과 둘째 사영 규칙의 구조 해부

$$`\dfrac{\Gamma \vdash \Sigma x{:}A.\,B : \mathsf{U}_i \quad \overbrace{\Gamma \vdash a : A}^{\text{1. stored tag}} \quad \overbrace{\Gamma \vdash v : B[a/x]}^{\text{2. tag-specialized payload}}}{\Gamma \vdash \langle a, v \rangle : \Sigma x{:}A.\,B}\;\Sigma\textsf{-Intro} \qquad \dfrac{\Gamma \vdash p : \Sigma x{:}A.\,B}{\Gamma \vdash \mathsf{snd}\ p : \underbrace{B[\mathsf{fst}\ p/x]}_{\text{3. self-referential projection}}}\;\Sigma\textsf{-Snd}`

* *1 & 2. 묶인 도입:* 태그 $`a : A`와 `inst B a`($`B[a/x]`)로 검사한 탑재 값 $`v`를 한 쌍으로 묶어 탑재 값의 타입을 저장된 태그에 고정한다.
* *3. 자기 참조 둘째 사영:* `Has.snd`는 `snd p`에 임의의 $`b : A`가 아니라 *바로 그* 쌍의 첫째 사영을 가리키는 `inst B (.fst p)`($`B[\mathsf{fst}\ p/x]`)를 부여한다.
:::

*표 6.1 (비의존 곱 vs 대상 언어 의존 쌍 vs Lean 구조체).*

:::table +header
*
  * 비교 항목
  * 비의존 곱
  * 대상 언어 `Σ` (6장)
  * Lean의 `Sigma` / `structure`
*
  * 타입 문법
  * $`A \times B` (`B`에서 `x` 미사용)
  * $`\Sigma x{:}A.\,B` (`E.sigma A B`)
  * `(x : A) × B x` / `structure`
*
  * 둘째 사영의 타입
  * 고정된 타입 $`B`
  * $`B[\mathsf{fst}\ p/x]` (`inst B (.fst p)`)
  * `B p.1`
*
  * 기본 제거 수단
  * 사영 `fst`, `snd`
  * 사영 `E.fst`, `E.snd`
  * 패턴 매칭 또는 `.1`, `.2`
*
  * 전사 쌍(`η`) 규칙
  * 가정하지 않음
  * 없음(`p ≢ ⟨fst p, snd p⟩`)
  * 정의적으로 성립(`rfl`이 `p = ⟨p.1, p.2⟩` 증명)
:::

# 6.4 손 유도: 패킷 소비
%%%
tag := "ch06-v2-s4"
number := false
%%%

*예 6.4.* 1장의 입력선 $`m`은 $`\mathsf{true}`로 계산된다. $`\vdash\langle m,\mathsf{read}\ m\rangle:\mathsf{Packet}`를 유도한다. Σ-Intro의 첫째 전제 $`\vdash\mathsf{Packet}:\mathsf{U}_0`는 Σ-Form에서 $`\mathsf{Bool}:\mathsf{U}_0`와 $`b{:}\mathsf{Bool}\vdash T(b):\mathsf{U}_0`(정리 4.3)로 나온다. 둘째 전제는 $`\vdash m:\mathsf{Bool}`이다. 셋째 전제는 가족 $`T(b)`이 $`m`에 주는 타입, 곧 $`T(b)[m/b]=T(m)`의 원소를 요구한다. 정리 5.3이 바로 이것을 준다. $`\vdash\mathsf{read}\ m:T(m)`이다.

$$`\dfrac{\vdash\mathsf{Packet}:\mathsf{U}_0\qquad\vdash m:\mathsf{Bool}\qquad\vdash\mathsf{read}\ m:T(m)}{\vdash\langle m,\mathsf{read}\ m\rangle:\mathsf{Packet}}\;\Sigma\textsf{-Intro}`

변환은 필요하지 않았다. 응답은 그것을 만든 호출에서 타입을 받았고, Σ-Intro가 응답과 모드를 묶는 자리다. 이 응답의 타입은 $`\mathsf{Bool}`과 변환 가능하다. $`T(m)\equiv T(\mathsf{true})\equiv\mathsf{Bool}`이기 때문이다. 하지만 패킷 안에서는 타입 $`T(m)`를 유지하고, 이 타입이 응답이 어느 모드에 속하는지 알려 준다.

Σ-Snd는 왜 저장된 성분을 고집하는가? 그러지 않는 규칙이 말하기 더 쉽고, 비의존 곱을 떠올린 저자라면 이런 규칙을 보탤 수 있다.

$$`\dfrac{\Gamma\vdash p:\Sigma x{:}A.\,B\qquad\Gamma\vdash b:A}{\Gamma\vdash\mathsf{snd}\ p:B[b/x]}\;\textsf{Snd-Any}`

비의존 곱에서는 $`B[b/x]=B`이므로 두 규칙의 결론이 같고, 올바른 체계의 유도는 모두 그대로 유도다. 의존 가족에서는 새 규칙이 응답의 모드를 마음대로 고르게 한다. $`\langle\mathsf{true},\mathsf{true}\rangle`을 보자. $`\mathsf{true}:T(\mathsf{true})\equiv\mathsf{Bool}`이므로 Σ-Intro에 따라 패킷이다. Snd-Any에 $`b=\mathsf{false}`을 쓰면 $`\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle`의 타입이 $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`가 되므로 응답에 신호 $`\mathsf{true}`를 적용할 수 있고, 호출의 타입은 $`\mathsf{Bool}`이다. 그러나 실행은 다르게 말한다.

$$`(\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle)\ \mathsf{true}\ \to_v\ \mathsf{true}\ \mathsf{true}`

항 $`\mathsf{true}\ \mathsf{true}`는 값이 아니고 적용할 규칙도 없다. 3장과 5.7절의 막힌 항이다. 패킷은 응답이 불 값이라고 말하는데, 잘못된 규칙이 호출자가 그 응답을 함수로 읽게 했다.

5.7절에서처럼 잘못된 규칙은 올바른 규칙 옆에 덧붙여, 올바른 유도가 모두 살아남게 한다. 동반 파일 `DTBook/Demo/Ch06.lean`은 `Has`에 규칙 하나를 더한 사본 `HasBadSnd`을 정의하고, `ofHas`은 `Has`의 각 유도를 그 사본으로 보낸다. 6.5절에서 이 사본으로 막힌 호출을 유도한다. 이것이 보이는 것은 잘못된 규칙이 타입과 실행의 연결을 깬다는 점이지, 올바른 규칙이 그 연결을 지킨다는 점이 아니다. 후자는 5.10절의 안전성 정리가 다룰 일이다.

*정리 6.3 (소비 함수의 타입).* 모든 문맥 $`\Gamma`에서 $`\Gamma\vdash\mathsf{consume}:\mathsf{Packet}\to\mathsf{Bool}`이다.

*증명 전략.* 첫째 사영 `fst p : Bool`을 제거한 결과가 둘째 사영의 타입 `snd p : T(fst p)`와 정의역이 구문적으로 정확히 일치하는 처리기 $`T(\mathsf{fst}\ p) \to \mathsf{Bool}`가 되도록 제거자 모티브를 $`F(z) = T(z) \to \mathsf{Bool}`로 잡는다.

*증명.* $`F`는 가족 $`T(z)\to\mathsf{Bool}`이라고 하자. 그러면 $`\mathsf{consume}=\lambda p.\,(\mathsf{case}\ \mathsf{fst}\ p\ \mathsf{return}\ z.F\ \mathsf{of}\ \mathsf{true}\Rightarrow\lambda x.\,x\mid\mathsf{false}\Rightarrow\lambda g.\,g\ \mathsf{true})\ (\mathsf{snd}\ p)`이다.

(1) 타입. $`\Gamma\vdash\mathsf{Packet}:\mathsf{U}_0`는 예 6.4처럼 Σ-Form에서 나오고 $`\mathsf{Bool}:\mathsf{U}_0`이므로 Π-Form이 $`\Gamma\vdash\mathsf{Packet}\to\mathsf{Bool}:\mathsf{U}_0`를 준다. $`\Gamma,p{:}\mathsf{Packet}`에서 가족은 모든 $`z`에서 타입이다. $`\Gamma,p{:}\mathsf{Packet},z{:}\mathsf{Bool}`에서 정리 4.3의 유도가 $`T(z):\mathsf{U}_0`를 주고, Π-Form이 $`F:\mathsf{U}_0`를 준다. 이 유도는 문맥에 대한 가정이 필요 없다. Var로 조건 $`z`가 불 타입임을 얻고, 두 가지 $`\mathsf{Bool}`와 $`\mathsf{Bool}\to\mathsf{Bool}`는 Bool-Form과 Π-Form으로 $`\mathsf{U}_0`에 속한다.

(2) 가지. 문맥은 $`\Gamma,p{:}\mathsf{Packet}`이다. $`\mathsf{true}` 가지는 $`F[\mathsf{true}/z]=T(\mathsf{true})\to\mathsf{Bool}`를 기대 타입으로 검사한다. $`x{:}T(\mathsf{true})`로 확장한 문맥에서 변수의 타입은 $`T(\mathsf{true})`이고, 정리 4.3에 따라 이것은 $`\mathsf{Bool}`로 변환된다. 도착 타입 $`\mathsf{Bool}:\mathsf{U}_0`가 타입이므로 변환 규칙이 $`x:\mathsf{Bool}`를 주고, 첫째 전제 $`T(\mathsf{true})\to\mathsf{Bool}:\mathsf{U}_0`가 Π-Form으로 성립하므로 Π-Intro가 $`\lambda x.\,x:T(\mathsf{true})\to\mathsf{Bool}`를 준다. $`\mathsf{false}` 가지는 $`T(\mathsf{false})\to\mathsf{Bool}`을 기대 타입으로 검사한다. $`g{:}T(\mathsf{false})`로 확장한 문맥에서 변환 $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`이 $`g:\mathsf{Bool}\to\mathsf{Bool}`를 주고, $`\mathsf{true}:\mathsf{Bool}`에 대한 Π-Elim이 $`g\ \mathsf{true}:\mathsf{Bool}`를 주며, Π-Intro가 가지를 닫는다. 이때 첫째 전제는 $`T(\mathsf{false})\to\mathsf{Bool}:\mathsf{U}_0`이고 변환의 도착 타입은 $`\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0`이다. 두 변환은 조건식의 서로 다른 계산 규칙을 쓴다.

(3) 함수. 변수 규칙이 $`p:\mathsf{Packet}`를 주므로 Σ-Fst에서 $`\mathsf{fst}\ p:\mathsf{Bool}`이고, 위의 가족과 가지로 Bool-Elim을 쓰면 case의 타입이 $`F[\mathsf{fst}\ p/z]=T(\mathsf{fst}\ p)\to\mathsf{Bool}`가 된다.

(4) 인자. Σ-Snd가 $`\mathsf{snd}\ p:T(b)[\mathsf{fst}\ p/b]=T(\mathsf{fst}\ p)`를 준다.

(5) 본체. (3)의 함수의 정의역과 (4)의 인자의 타입은 같은 식 $`T(\mathsf{fst}\ p)`이므로 Π-Elim이 본체에 타입 $`\mathsf{Bool}`을 주고, (1)과 함께 Π-Intro가 $`\Gamma\vdash\mathsf{consume}:\mathsf{Packet}\to\mathsf{Bool}`를 준다.

$$`\dfrac{\Gamma,p{:}\mathsf{Packet}\vdash\mathsf{case}\ \mathsf{fst}\ p\ \cdots:T(\mathsf{fst}\ p)\to\mathsf{Bool}\qquad\Gamma,p{:}\mathsf{Packet}\vdash\mathsf{snd}\ p:T(\mathsf{fst}\ p)}{\Gamma,p{:}\mathsf{Packet}\vdash(\mathsf{case}\ \mathsf{fst}\ p\ \cdots)\ (\mathsf{snd}\ p):\mathsf{Bool}}\;\Pi\textsf{-Elim}`

이 스케치는 한 가지 사실에 기댄다. 같은 식 $`\mathsf{fst}\ p`가 $`T`의 인자로서, (3)의 함수의 정의역과 (4)의 인자의 타입 두 곳에 나타나고, 이것이 Π-Elim을 적용할 수 있게 한다. Snd-Any는 이 조건을 바꾸지 않는다. 그 규칙의 해악은 다른 항에 있다. 위의 막힌 호출처럼 별개의 적용에 타입을 주는 것이다. $`\square`

이 정리는 정리 5.3과 마찬가지로 모든 문맥에서 진술했고, 같은 주의가 붙는다. 판단은 $`\Gamma`가 적형인지 검사하지 않는다. 예 6.4와 합치면 $`\vdash\mathsf{consume}\ \langle m,\mathsf{read}\ m\rangle:\mathsf{Bool}`을 얻는다. $`\mathsf{Packet}\to\mathsf{Bool}`에 대한 Π-Elim을 쓰며, 이 화살표의 공역은 자기 변수를 언급하지 않는다.

:::figureDiagram "ch06-sigma-packet"
`Packet = Σ(b : Bool), T(b)`에서 `consume`는 모티브 `z. T(z) → Bool`로 `fst p`를 분기해 선택된 처리기의 정의역 `T(fst p)`가 `snd p : T(fst p)`와 곧바로 맞물리게 한다.
:::

*흔한 함정: 함수 모티브 없이 첫째 사영으로 바로 분기하면 실패하는 이유.* 단순 타입 언어에 익숙한 학습자는 패킷 소비 함수를 $`\lambda p.\,\mathsf{if}\ (\mathsf{fst}\ p)\ \mathsf{then}\ (\mathsf{snd}\ p)\ \mathsf{else}\ (\mathsf{snd}\ p)\ \mathsf{true}`처럼 곧바로 적거나, 상수 반환 모티브 $`z.\mathsf{Bool}`을 가진 의존 제거자로 적으려 하기 쉽다.

$$`\lambda p.\,\mathsf{case}\ (\mathsf{fst}\ p)\ \mathsf{return}\ z.\mathsf{Bool}\ \mathsf{of}\ \mathsf{true}\Rightarrow \mathsf{snd}\ p \mid \mathsf{false}\Rightarrow (\mathsf{snd}\ p)\ \mathsf{true}`

두 식 모두 같은 구조적 이유로 문맥 $`\Gamma, p{:}\mathsf{Packet}`에서 타입 검사에 실패한다. `Bool-Elim`에서 반환 모티브 $`z.P`를 $`\mathsf{true}`와 $`\mathsf{false}`에 특수화하는 일은 *오직 $`P` 내부의* $`z` 자리에만 리터럴을 대입할 뿐, 바깥 문맥이나 각 가지 식 내부에 나타나는 $`\mathsf{fst}\ p`까지 다시 써 주지 않기 때문이다! 두 가지 안에서 $`p`는 여전히 타입이 $`\mathsf{Packet}`인 열린 변수로 남으므로, `Σ-Snd`는 여전히 $`\mathsf{snd}\ p`에 줄어들지 않은 열린 타입 $`T(\mathsf{fst}\ p)`를 부여한다. 따라서 $`\mathsf{true}` 가지에서는 $`\mathsf{fst}\ p`가 중립 식이라 $`\mathsf{snd}\ p : T(\mathsf{fst}\ p)`를 기대 타입 $`P[\mathsf{true}/z] = \mathsf{Bool}`로 변환할 수 없고, $`\mathsf{false}` 가지에서는 $`T(\mathsf{fst}\ p)`가 $`\mathsf{Bool}\to\mathsf{Bool}`로 변환되지 않아 $`(\mathsf{snd}\ p)\ \mathsf{true}`에 `Π-Elim`조차 적용할 수 없다. 정리 6.3은 *호송 패턴(convoy pattern)* 으로 이 교착을 푼다. 모티브를 함수 가족 $`F(z) = T(z)\to\mathsf{Bool}`로 끌어올려 각 가지가 타입이 실제로 *계산되는* 새 탑재 매개변수($`x : T(\mathsf{true})` 또는 $`g : T(\mathsf{false})`)를 먼저 추상화하게 만든 다음, 제거자 바깥에서 결과 처리기 타입 $`F[\mathsf{fst}\ p/z] = T(\mathsf{fst}\ p)\to\mathsf{Bool}`을 $`\mathsf{snd}\ p : T(\mathsf{fst}\ p)`에 적용하는 것이다.

# 6.5 Lean 부호화와 Lean의 Σ
%%%
tag := "ch06-v2-s5"
number := false
%%%

6.2절과 6.3절의 규칙은 공유 모듈의 `Has`, `Conv`, `Step`, `Value`의 생성자이다. 5.5절처럼 타입 규칙마다 생성자 자체가 증명인 `example`로 보이고, 계산 규칙 몇 개도 마찬가지이다.

```lean
namespace Dep

example (hA : Has Γ A (.univ i))
    (hB : Has (A :: Γ) B (.univ j)) :
    Has Γ (.sigma A B) (.univ (max i j)) :=
  Has.sigma hA hB

example (hS : Has Γ (.sigma A B) (.univ i))
    (ha : Has Γ a A) (hb : Has Γ b (inst B a)) :
    Has Γ (.pair a b) (.sigma A B) :=
  Has.pair hS ha hb

example (hp : Has Γ p (.sigma A B)) : Has Γ (.fst p) A :=
  Has.fst hp

example (hp : Has Γ p (.sigma A B)) :
    Has Γ (.snd p) (inst B (.fst p)) :=
  Has.snd hp

example : Conv (.fst (.pair a b)) a := .fstPair

example : Conv (.snd (.pair a b)) b := .sndPair

example (ha : Value a) (hb : Value b) :
    Step (.fst (.pair a b)) a :=
  .fstPair ha hb
```

`Has.pi`에서처럼 `.sigma A B`의 가족은 문맥 `A :: Γ`에서 타입을 검사한다. `Has.pair`에서 둘째 성분의 타입 `inst B a`는 Π-Elim의 치환으로 계산하고, 첫째 전제는 Σ 타입 전체의 형성이다. `Has.snd`의 결론 `inst B (.fst p)`는 가족을 식 `.fst p`에서 구체화한 것이며, 이 식은 계산하지 않는다. `Conv.fstPair`와 `Step.fstPair`는 서로 다른 타입의 서로 다른 생성자이며, 점 표기가 어느 쪽을 뜻하는지는 기대 타입이 정한다.

de Bruijn 표기의 소비 함수는 4장의 공유 `T`와 화살표 `arr`을 쓴다. 제거자 밑의 가족은 $`z`를 `#0`으로 묶으므로 $`T(z)\to\mathsf{Bool}`는 `arr (T (.var 0)) .bool`이고, 본체에서 `#0`은 패킷 $`p`이다.

```lean
def consume : E :=
  .lam (.app
    (.elim (arr (T (.var 0)) .bool) (.fst (.var 0))
      (.lam (.var 0)) (.lam (.app (.var 0) (.lit true))))
    (.snd (.var 0)))
```

`inst`의 직접 계산과 `decide`를 통해 호송 모티브가 `Has.snd`와 구문적으로 정확히 맞물리는 반면 줄어들지 않은 사영 타입은 `.bool`과 다름을 Lean에서 바로 확인할 수 있다.

```lean -keep
example : inst (T (.var 0)) (.fst (.var 0)) =
    T (.fst (.var 0)) := rfl

example : inst (arr (T (.var 0)) .bool) (.fst (.var 0)) =
    arr (T (.fst (.var 0))) .bool := rfl

example : T (.fst (.var 0)) ≠ .bool := by decide
```

정리 6.3의 증명은 종이 증명의 다섯 부분을 `have` 사슬로 옮긴 것이다. `arrTyped`와 `family`가 (1)이고, `onTrue`와 `onFalse`가 (2)이며, `fn`이 (3), `arg`가 (4)이다. 마지막 `exact`가 (5)이다.

```lean
theorem consume_typed :
    Has Γ consume (arr Packet .bool) := by
  have arrTyped : Has Γ (arr Packet .bool) (.univ 0) :=
    Has.pi (i := 0) (j := 0) Packet_typed .bool
  have family : Has (.bool :: Packet :: Γ)
      (arr (T (.var 0)) .bool) (.univ 0) :=
    Has.pi (i := 0) (j := 0) (T_typed (.var .here)) .bool
  have onTrue : Has (Packet :: Γ) (.lam (.var 0))
      (inst (arr (T (.var 0)) .bool) (.lit true)) := by
    have hP : Has (Packet :: Γ) (arr (T (.lit true)) .bool)
        (.univ 0) :=
      Has.pi (i := 0) (j := 0) (T_typed .lit) .bool
    exact .lam hP (.conv (.var .here) T_true .bool)
  have onFalse : Has (Packet :: Γ)
      (.lam (.app (.var 0) (.lit true)))
      (inst (arr (T (.var 0)) .bool) (.lit false)) := by
    have hP : Has (Packet :: Γ) (arr (T (.lit false)) .bool)
        (.univ 0) :=
      Has.pi (i := 0) (j := 0) (T_typed .lit) .bool
    exact .lam hP (.app (B := .bool)
      (.conv (.var .here) T_false arr_bool_typed) .lit)
  have fn : Has (Packet :: Γ)
      (.elim (arr (T (.var 0)) .bool) (.fst (.var 0))
        (.lam (.var 0)) (.lam (.app (.var 0) (.lit true))))
      (arr (T (.fst (.var 0))) .bool) :=
    .elim family (.fst (.var .here)) onTrue onFalse
  have arg : Has (Packet :: Γ) (.snd (.var 0))
      (T (.fst (.var 0))) :=
    .snd (B := T (.var 0)) (.var .here)
  exact .lam arrTyped (.app fn arg)
```

`onTrue`에서 Lean은 변수의 타입 `ren Nat.succ (T (.lit true))`을 계산으로 `T (.lit true)`로 받아들이고, 객체언어의 변환은 `T_true`이다. `arg`에서 이름 붙인 인자 `(B := T (.var 0))`가 가족을 고정한다. Lean이 `B`를 `inst B (.fst p) = T (.fst p)`에서 복원하지 못하기 때문이다(5.8절). `fn`의 정의역과 `arg`의 타입은 같은 트리 `T (.fst (.var 0))`이고, 이것이 종이 증명의 요점이다. `fn`의 전체 타입은 그 정의역에서 `.bool`로 가는 화살표이다. 예 6.4의 패킷과 그 패킷에 대한 소비 함수 호출은 5장의 `read`와 `readerAt`를 쓰므로 이 블록은 `-keep`로 표시하며, 5장을 담지 않는 독립 시트 파일에서는 빠진다.

```lean -keep
theorem packet_m_typed :
    Has [] (.pair m (.app read m)) Packet := by
  have hm : Has [] (.app read m) (inst (T (.var 0)) m) :=
    readerAt m_typed
  exact .pair Packet_typed m_typed hm

example :
    Has [] (.app consume (.pair m (.app read m))) .bool :=
  .app (B := .bool) consume_typed packet_m_typed
```

Lean은 `readerAt m_typed`를 `inst (T (.var 0)) m`에서 받아들이는데, `inst`가 그 식을 `T m`으로 계산하기 때문이다. 예 6.3의 보정에는 5장의 것이 필요하지 않다. 그 변환 인자는 조건식의 합동에 `Conv.fstPair`를 쓴 것과 `T_false`를 `.trans`로 이은 사슬이다.

```lean
example : Has [] (.snd (.pair (.lit false) flipBit))
    (arr .bool .bool) :=
  .conv (.snd (A := .bool) (B := T (.var 0))
    (.pair Packet_typed .lit
      (.conv flipBit_typed (.symm T_false) (T_typed .lit))))
    (.trans (.ite .fstPair .refl .refl) T_false)
    arr_bool_typed
```

예 6.1의 실행은 5.6절처럼 걸음의 열이다(연습 6.1은 응답이 이미 계산된 패킷을 다룬다). `.pairR`이 판독기 호출을 쌍 안으로 들어 올리고, `.lit`는 왼쪽 성분이 값임을 증명한다.

```lean -keep
theorem consume_true :
    Steps (.app consume
      (.pair (.lit true) (.app read (.lit true))))
      (.lit true) :=
  .head (.appArg .lam (.pairR .lit (.beta .lit)))
   (.head (.appArg .lam (.pairR .lit .elimTrue))
    (.head (.beta (.pair .lit .lit))
     (.head (.appFun (.elimCond (.fstPair .lit .lit)))
      (.head (.appFun .elimTrue)
       (.head (.appArg .lam (.sndPair .lit .lit))
        (.head (.beta .lit) .refl))))))
```

`.beta (.pair .lit .lit)`에서 인자는 `Value.pair`로 패킷이 값임을 증명한다. 6.4절의 실패는 동반 파일을 쓴다. 쌍 $`\langle\mathsf{true},\mathsf{true}\rangle`은 패킷이고, 잘못된 규칙 `sndAny`는 그 둘째 사영에 타입 $`T(\mathsf{false})`를 준다.

```lean
def pairTT : E := .pair (.lit true) (.lit true)

theorem pairTT_typed : Has Γ pairTT Packet :=
  .pair Packet_typed .lit
    (.conv .lit (.symm T_true) (T_typed .lit))

namespace BadSnd

def stuckSnd : E := .app (.snd pairTT) (.lit true)

theorem snd_bad :
    HasBadSnd Γ (.snd pairTT) (T (.lit false)) :=
  .sndAny (ofHas pairTT_typed) .lit

theorem stuckSnd_typed : HasBadSnd [] stuckSnd .bool := by
  have h : HasBadSnd [] (.snd pairTT) (arr .bool .bool) :=
    .conv snd_bad T_false (ofHas arr_bool_typed)
  exact .app (B := .bool) h .lit

theorem stuckSnd_runs :
    Steps stuckSnd (.app (.lit true) (.lit true)) :=
  .head (.appFun (.sndPair .lit .lit)) .refl

end BadSnd

end Dep
```

인자 `.lit`는 `sndAny`에 주는 항 $`\mathsf{false}:\mathsf{Bool}`, 곧 우리가 고른 첫째 성분이다. 마지막 항은 5.7절의 막힌 항이며, `BadApp.stuck_not_value`와 `BadApp.stuck_no_step`이 이것이 값이 아니고 걸음도 없음을 보인다. 이 유도는 `HasBadSnd`에 있고 `Has`에는 없다.

:::disclosure
Lean 4 형식화 · `Dep.BadSnd.ofHas`

동반 모듈 `DTBook.Demo.Ch06`가 비건전한 `sndAny` 사영 규칙을 더한 `HasBadSnd`를 형식화하고 `ofHas`로 모든 적법한 `Has` 유도를 매장해 반례를 분리한다. [전체 증명 보기](lean/Ch06.html#ofHas).
:::

Lean도 의존 타입 언어이고 이 구성이 있다. 아래 블록은 `Dep` 밖에 있고, Lean의 `Bool`, 5.5절의 `T`와 `read`, Lean의 `Sigma`를 쓴다. 타입 `(b : Bool) × T b`는 `Sigma (fun b => T b)`의 줄임이며, 의존 함수 타입 `(b : Bool) → T b` 곁에 놓이는 의존 쌍 타입이다. 첫째 필드와, 타입이 첫째 필드를 언급하는 둘째 필드로 이루어진 구조체다. 쌍은 익명 생성자 `⟨a, v⟩`로 쓰고, 필드는 `.1`과 `.2`이다(필드 이름은 `fst`와 `snd`이다). 둘째 타입이 `b`를 언급하지 않으면 보통의 곱 `Bool × Nat`(`Prod`)도 필드는 같은 둘이다.

```lean -keep
namespace LeanSide

def consume : ((b : Bool) × T b) → Bool
  | ⟨true, x⟩ => x
  | ⟨false, g⟩ => g true

example : consume ⟨true, read true⟩ = true := rfl

example : consume ⟨false, read false⟩ = false := rfl

example (p : (b : Bool) × T b) : T p.1 := p.2

end LeanSide
```

함수는 쌍에 패턴 매칭을 하고, 같은 패턴에서 저장된 모드로도 갈라지므로 가지에서 `x : T true`와 `g : T false`를 볼 수 있다. Lean은 5.5절처럼 `T true`를 `Bool`로, `T false`를 `Bool → Bool`로 풀어 계산하므로 `x`는 불 값으로 돌려줄 수 있고 `g`는 적용할 수 있다. 객체언어에는 패턴 매칭이 없다. 객체언어의 `consume`는 사영을 쓰고, `fst p`에 대한 case가 함수를 고른다. 마지막 예가 Σ-Snd이다. `p.2`의 타입은 `T p.1`이다.

Lean은 `Sigma` 자체를 `structure`로 선언한다. 구조체는 생성자가 하나이고 필드에 이름이 붙은 귀납 타입이다. 패킷을 직접 만든 구조체로 쓰면 필드에 뜻이 있는 이름이 붙는다.

```lean -keep
namespace LeanSide

structure Reply where
  mode : Bool
  answer : T mode

example (r : Reply) : T r.mode := r.answer

example (r : Reply) : r = ⟨r.mode, r.answer⟩ := rfl

end LeanSide
```

둘째 필드의 타입은 Σ에서처럼 첫째 필드를 이름 `mode`로 언급한다. 구조체에는 *η 규칙*이 있다. 값은 자기 필드들에 생성자를 적용한 것과 정의상 같다. 그래서 마지막 예는 `rfl`이고, `Sigma`에도 `p = ⟨p.1, p.2⟩`로 같은 일이 성립한다. 객체언어의 쌍은 그렇지 않다는 것을 6.6절에서 본다.

둘째 성분이 증명이면 부분타입(Subtype)이 된다. 타입 `{x : A // P x}`는 값 `val : A`와 증명 `property : P val`을 필드로 하는 구조체이다. 둘째 성분은 명제여서 프로그램이 그것으로 계산할 수 없고, Lean은 같은 명제의 두 증명을 같다고 본다(증명 무관성, 4.8절).

```lean
example : { b : Bool // b = true } := ⟨true, rfl⟩

example (x : { b : Bool // b = true }) : x.1 = true := x.2
```

첫째 예는 값 `true`과 `true = true`의 증명으로 원소를 만들고, 둘째 예는 증명을 꺼낸다.

# 6.6 실행 순서와 함정
%%%
tag := "ch06-v2-s6"
number := false
%%%

6.3절의 실행 규칙은 순서를 정한다. 쌍은 왼쪽 성분을 먼저, 그다음 오른쪽 성분을 계산하고, 사영이나 소비 함수는 쌍 인자를 계산한 뒤에 쓴다. $`\langle m,\mathsf{read}\ m\rangle`에서는 왼쪽 성분이 Pair-L로 $`\langle\mathsf{true},\mathsf{read}\ m\rangle`로 한 걸음 가고, 오른쪽 성분이 그다음에 Pair-R, App-Arg, β, Case-True로 세 걸음을 간다.

$$`\langle m,\mathsf{read}\ m\rangle\ \to_v\ \langle\mathsf{true},\mathsf{read}\ m\rangle\ \to_v\ \langle\mathsf{true},\mathsf{read}\ \mathsf{true}\rangle\ \to_v\ \langle\mathsf{true},\mathsf{case}\ \mathsf{true}\ \cdots\rangle\ \to_v\ \langle\mathsf{true},\mathsf{true}\rangle`

첫 걸음은 첫째 성분을 바꾸고, 그와 함께 둘째 성분에 요구되는 타입도 바뀐다. 원래 $`T(m)`이던 것이 이제 $`T(\mathsf{true})`이다. 둘째 성분 $`\mathsf{read}\ m`의 타입은 $`T(m)`이고, $`\langle\mathsf{true},\mathsf{read}\ m\rangle`에 대한 Σ-Intro는 $`T(b)[\mathsf{true}/b]=T(\mathsf{true})`를 요구한다. 변환 규칙이 $`T(m)\equiv T(\mathsf{true})`(4장)로 둘을 잇는다. Σ에 대한 보존 정리의 Pair-L 경우가 바로 이 변환을 필요로 하고, 소비 함수의 다른 걸음은 각자 쓰는 규칙의 전제를 따로 확인해야 한다. 아래는 중간 패킷을 변환 `T_m`로 Lean에서 검사한다.

```lean -keep
namespace Dep

theorem pair_step_typed :
    Has [] (.pair (.lit true) (.app read m)) Packet := by
  have h : Has [] (.app read m) (T m) := readerAt m_typed
  have hT : Has [] (T (.lit true)) (.univ 0) := T_typed .lit
  exact .pair Packet_typed .lit (.conv h T_m hT)

end Dep
```

$`\langle m,\mathsf{read}\ m\rangle`에 대한 소비 함수는 아홉 걸음으로 실행된다. 쌍에서 네 걸음, 소비 함수에서 다섯 걸음이다. 두 성분이 모두 $`m`을 언급하므로 이것은 두 번 계산된다(연습 6.1은 응답이 이미 리터럴인 변형을 실행한다).

*함정: Lean의 η는 이 책의 η가 아니다.* 6.5절에서 보았듯 Lean에서는 $`p=\langle p.1,p.2\rangle`이 `rfl`로 증명되고, 이는 모든 $`p`에, 변수에도 성립한다. 이 책의 변환에는 $`p` 자체를 다시 조립한 쌍 $`\langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle`로 바꾸는 규칙이 없다. 쌍의 계산식 $`\mathsf{fst}\ \langle a,b\rangle\equiv a`와 $`\mathsf{snd}\ \langle a,b\rangle\equiv b`는 항이 쌍일 때만 적용된다. 다시 조립한 쌍의 사영은 각각 변환된다. $`\mathsf{fst}\ \langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle\equiv\mathsf{fst}\ p`이므로 조건식의 합동으로 $`T(\mathsf{fst}\ p)\equiv T(\mathsf{fst}\ \langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle)`이다. 없는 것은 $`p` 자체에 대한 규칙이므로, 임의의 타입에서 $`p`를 다시 조립한 쌍으로 바꿀 수는 없다. 7장의 동일성 타입은 등식 $`p=\langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle`를 진술할 수 있지만, 여기서는 $`\mathsf{refl}\ p`이 그것을 증명하지 못한다. $`p`를 다시 조립한 쌍에 잇는 변환 사슬이 없다는 것은 모든 유도에 대한 진술이어서, 이 책이 증명하지 않는 변환의 성질(합류성 같은)이 필요하다. Lean으로 확인하는 것은 두 긍정적 사실과 두 구문 트리가 다르다는 것이다.

```lean
namespace Dep

example :
    Conv (T (.fst (.var 0)))
      (T (.fst (.pair (.fst (.var 0)) (.snd (.var 0))))) :=
  .ite (.symm .fstPair) .refl .refl

example :
    E.var 0 ≠ E.pair (.fst (.var 0)) (.snd (.var 0)) := by
  decide

end Dep
```

# 6.7 응용: 길이를 담은 목록
%%%
tag := "ch06-v2-s7"
number := false
%%%

두 값을 갖는 모드는 가장 작은 경우이고, 태그는 수일 수도 있다. Lean에서 `Vector α n`은 원소가 정확히 `n`개인 열의 타입이므로 길이가 타입 속의 값이다. Hitchhiker's Guide §5.10에서 `Vec α n`이 항에 의존하는 타입의 표준 예로 나오는 것과 같다. 벡터 리터럴은 `#v[a, b]`로 쓴다. 길이 3인 벡터와 길이 4인 벡터는 타입이 달라서, 원소의 타입이 하나로 고정된 리스트에는 둘을 함께 담을 수 없다. 길이와 그 길이의 벡터를 쌍으로 묶으면 둘이 한 타입이 된다.

```lean
namespace LeanPairs

def row3 : Vector Nat 3 := #v[11, 23, 47]

def row4 : Vector Nat 4 := row3.push 59

def rows : List ((n : Nat) × Vector Nat n) :=
  [⟨3, row3⟩, ⟨4, row4⟩]

example :
    (⟨2, #v[5, 8]⟩ : (n : Nat) × Vector Nat n).2.toList =
      [5, 8] := rfl
```

`(n : Nat) × Vector Nat n`의 원소의 첫째 성분이 태그이며, $`\mathsf{Packet}`의 두 불 값 대신 모든 자연수를 값으로 삼는다. 이 태그의 소비 함수는 `consume`이 불 값으로 갈랐듯 수로 가르는 함수다.

```lean
def lastOf : ((n : Nat) × Vector Nat n) → Option Nat
  | ⟨0, _⟩ => none
  | ⟨n + 1, v⟩ => some (v.get ⟨n, Nat.lt_succ_self n⟩)

example : lastOf ⟨3, row3⟩ = some 47 := rfl

example : lastOf ⟨4, row4⟩ = some 59 := rfl

example : lastOf ⟨0, #v[]⟩ = none := rfl
```

둘째 가지에서는 패턴이 길이를 `n + 1`로 정하므로 타입이 `Fin (n + 1)`인 위치 `⟨n, _⟩`이 마지막 위치이고, `Nat.lt_succ_self n : n < n + 1`이 그 위치의 둘째 성분이다. `Fin n`도 이런 쌍이다. 수 `val`와 증명 `isLt`을 필드로 하고, 그 증명은 수가 `n`보다 작다는 것이다. 6.5절의 부분타입과 필드가 같은 둘이다. 과제 6.7이 이것으로 검사된 조회를 만든다.

```lean
example (i : Fin 3) : i.val < 3 := i.isLt

example (i : Fin 3) : i = ⟨i.val, i.isLt⟩ := rfl

end LeanPairs
```

`Fin 3`의 원소는 셋이므로 `Fin n`은 인덱스를 타입 속 길이로 묶는다. 의존 쌍은 모드가 둘이든 길이가 얼마든 같은 구성이다. 달라지는 것은 소비 함수에 필요한 경우의 수다. 6.3절의 소비 함수는 두 태그에 가지가 하나씩이고, `lastOf`는 무한한 태그를 `0`과 `n + 1` 두 경우로 다룬다.

대상 언어의 길이 색인 타입은 [10.4절](chapter-10/index.html#ch10-v2-s4)에서 다룬다.

# 6.8 경계 사례와 한계
%%%
tag := "ch06-v2-s8"
number := false
%%%

첫째 한계는 7장의 동기이다. 소비 함수는 어느 모드의 패킷에서도 동작하지만, 이름이 달라도 같은 모드인 두 모드 사이에서는 응답을 옮길 수 없다. 같다고 알려진 불 변수 $`b`와 $`c`가 있다고 하자. 응답 $`r:T(b)`는 타입이 $`T(c)`가 아니다. 조건식의 계산식은 어느 쪽도 변수에는 적용되지 않으므로, 규칙만으로는 $`T(b)`와 $`T(c)` 사이의 변환이 나오지 않는다(변환이 아예 없다는 것은 모든 유도에 대한 진술이어서 증명하지 않는다). 그래서 Σ-Intro는 $`r`를 $`\langle c,r\rangle:\mathsf{Packet}`의 응답으로 받아들일 수 없고, $`\langle b,r\rangle`는 문제없다. $`r`를 $`b`와 $`c`가 같다는 사실에 따라 옮기려면 증거와 그 증거를 쓰는 함수가 필요하고, 7장이 이를 만든다.

다음 경우들은 정의를 가장자리에서 시험한다.

*첫째 성분이 열린 변수인 쌍.* 문맥 $`c{:}\mathsf{Bool}`에서 쌍 $`\langle c,\mathsf{read}\ c\rangle`은 패킷이다. $`\mathsf{read}\ c:T(c)=T(b)[c/b]`이므로 Σ-Intro가 적용된다. 정리 6.3에서 $`\mathsf{consume}\ \langle c,\mathsf{read}\ c\rangle:\mathsf{Bool}`이다. 하지만 이 호출은 실행되지 않는다. App-Arg는 패킷이 한 걸음 가야 적용되는데 그런 걸음이 없다. Pair-L은 $`c`의 걸음을 요구하는데 이 변수에는 걸음이 없고, Pair-R은 $`c`가 값이어야 하는데 변수는 값이 아니다. 그래서 β가 시작하지 않고, 본체의 사영과 case까지 가지 못한다(변수에 대한 case에도 규칙이 없다, 5.9절). 열린 항의 타입이 있다고 해서 실행이 보장되지는 않는다.

*비의존 Σ는 곱이다.* $`x`가 $`B`에 나타나지 않으면 가족은 5장의 화살표처럼 공역의 인덱스를 하나 올린 것이고, Σ-Snd가 특수화된다. 올린 가족을 $`\mathsf{fst}\ p`에서 구체화하면 $`B`이 되어(법칙 `inst_ren_succ`, 5.9절) $`\mathsf{snd}\ p`의 타입은 $`B`이다. 쌍 $`\langle\mathsf{true},\mathsf{flip}\rangle`은 $`\Sigma x{:}\mathsf{Bool}.\,(\mathsf{Bool}\to\mathsf{Bool})`의 원소, 곧 보통의 곱이다.

*쌍 $`\langle\mathsf{true},\mathsf{flip}\rangle`은 패킷으로 도입되지 않는다.* $`\Sigma b{:}\mathsf{Bool}.\,T(b)`에서 Σ-Intro는 $`\mathsf{flip}:T(\mathsf{true})`를 요구한다. $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`이고 $`T(\mathsf{true})\equiv\mathsf{Bool}`임은 알지만, 직접 유도하려면 $`\mathsf{Bool}\to\mathsf{Bool}\equiv\mathsf{Bool}`가 필요하고 이를 주는 계산 규칙은 없다. 유도가 아예 없다는 것은 부정 진술이다. 유도가 변환으로 끝날 수 있으므로 쌍과 추상화에 대한 역전이 필요하고, 변환에서 $`\mathsf{Bool}\to\mathsf{Bool}`와 $`\mathsf{Bool}`를 분리하는 것도 필요하다. 둘 다 이 장의 범위 밖이다. 확인할 수 있는 것은 유도되는 두 쌍이다. 하나는 화살표와의 곱에, 다른 하나는 $`\mathsf{Packet}`에 들어가며 모드는 $`\mathsf{false}`이다.

```lean
namespace Dep

example : Has [] (.pair (.lit true) flipBit)
    (.sigma .bool (arr .bool .bool)) :=
  .pair (Has.sigma (i := 0) (j := 0) .bool arr_bool_typed)
    .lit flipBit_typed

example : Has [] (.pair (.lit false) flipBit) Packet :=
  .pair Packet_typed .lit
    (.conv flipBit_typed (.symm T_false) (T_typed .lit))

end Dep
```

이 장 밖의 문제가 몇 가지 있다. 이 장은 Σ의 제거를 사영으로 잡으므로 $`\mathsf{snd}\ p`의 타입이 $`p` 전체를 언급한다. Mimram의 §8.3.4는 쌍을 패턴 매칭으로 제거한다. 모티브가 쌍에 의존할 수 있는 구성 $`\mathsf{unpair}`를 쓰고, 유일성 규칙으로 η 규칙을 더한다. 사영은 그 제거자로 정의할 수 있지만, 제거자를 사영으로 정의하려면 η 규칙이 필요하다. 이 책은 어느 쪽도 전개하지 않는다. 더 큰 체계에서의 의존 합은 Aspinall과 Hofmann의 §2.5 “Dependent Sum Types”(61쪽)가 다룬다. 이 절은 _Advanced Topics in Types and Programming Languages_(MIT Press, 2005)의 “Dependent Types” 장에 있다. 올바른 규칙이 실행과 타입을 함께 지킨다는 것도 증명하지 않는다. 그것은 5.10절이 열어 둔 안전성 정리이고, Pair-L이 거기에 더하는 것이 6.6절의 변환 $`T(m)\equiv T(\mathsf{true})`이다.

::::proofExercise
*칠판 연습 6.1 (`Pair-L` 걸음에 걸친 타입 보존).* `Σ-Intro`로 $`\vdash \langle a, v \rangle : \Sigma x{:}A.\,B`가 도입되었고 첫째 성분이 $`a \to_v a'`로 한 걸음 나아간다고 하자. 모든 실행 걸음이 변환을 함의하고($`a \equiv a'`) 가족 인스턴스화가 변환을 보존한다고($`B[a/x] \equiv B[a'/x]`) 가정할 때 $`\vdash \langle a', v \rangle : \Sigma x{:}A.\,B`를 다시 유도하는 방법을 보여라.

:::disclosure
증명 개요

1. `Σ-Intro`를 역전하면 $`\vdash \Sigma x{:}A.\,B : \mathsf{U}_i`($`x{:}A \vdash B : \mathsf{U}_j` 포함), $`\vdash a : A`, 그리고 $`\vdash v : B[a/x]`를 얻는다.
2. 첫째 성분에 대한 보존이 $`\vdash a' : A`를 주고, 의존 치환(보조정리 5.4, `Has.inst_type`)이 우주 검증 전제 $`\vdash B[a'/x] : \mathsf{U}_j`를 준다.
3. $`a \to_v a'`에서 $`a \equiv a'`이 나오므로 가족 합동으로 $`B[a/x] \equiv B[a'/x]`가 성립한다. `Has.conv`로 $`v : B[a/x]`를 $`v : B[a'/x]`로 옮기면 `Σ-Intro`로 $`\vdash \langle a', v \rangle : \Sigma x{:}A.\,B`를 다시 조립할 수 있다.
:::
::::

# 6.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch06-v2-s9"
number := false
%%%

뒤의 장들은 이 구성 요소를 따로 설명하지 않고 쓴다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `(b : Bool) × T b`
  * Lean의 의존 쌍 타입으로 `Sigma (fun b => T b)`의 줄임이다. 곱 `Bool × Nat`은 의존이 없는 경우다.
  * 6.5
*
  * `⟨a, v⟩`
  * 익명 생성자. `a`와 가족이 `a`에서 주는 타입의 성분으로 쌍을 만든다.
  * 6.5
*
  * `p.1`, `p.2`
  * 쌍의 두 필드. `p.2 : T p.1`이다.
  * 6.5
*
  * `structure S where …`
  * 생성자가 하나이고 필드에 이름이 붙은 귀납 타입. 뒤 필드의 타입이 앞 필드를 언급할 수 있고 η가 성립한다.
  * 6.5
*
  * `{ x : A // P x }`
  * 부분타입. `A`의 값과 그 값이 `P`를 만족한다는 증명.
  * 6.5
*
  * `Vector α n`, `Fin n`
  * 길이가 정확히 `n`인 열과, `n`보다 작은 수와 그 증명.
  * 6.7
:::

이 장의 연습 시트, 과제 시트와 그 해답은 별도의 Lean 파일이며, 장 아래의 패널에서 볼 수 있다.

규칙은 Samuel Mimram의 _Program = Proof_를 따른다. [§8.3.4 “Dependent sums”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=395)(395–396쪽)는 쌍을 패턴 매칭 구성으로 제거하고, 이 장의 사영은 [§6.5.8 “Σ-types”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=312)(312쪽)의 Agda 정의를 따른다. 거기서 둘째 사영의 타입은 $`B\ (\mathsf{proj}_1\ s)`이다.
