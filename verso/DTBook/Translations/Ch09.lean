-- English SHA-256: 8bae8b3f1a87e2868ae597a251d6660416f01894310c1326ace2d3423b4e0c4e
-- Terminology SHA-256: 5064b00dce2dae035dff0ba27d1b8d664aa290f1b111a62180820fe9d161b893
import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch09
import DTBook.Translations.Ch08
import DTBook.Translations.Ch06
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "검사기의 건전성" =>
%%%
tag := "ch09"
file := "chapter-09"
number := false
%%%

:::chapterGuide
*이 장에서.* 합성이나 검사가 성공할 때마다 적형 문맥과 타입 유도가 존재함을 증명하고, 판독기의 유도를 되찾으며, 완전성을 살핀다.

*선수 지식.* 8장(양방향 검사기, 비교 증거, 연료 예산).

*이어지는 내용.* 4부에서는 언어와 검사기에 자연수와 귀납을 더하고([10장](chapter-10/index.html)), 합류성과 종단간 실행 안전성을 증명한다([11장](chapter-11/index.html)).
:::

*Lean 4* · [DTBook.Demo.Ch09](lean/Ch09.html) (`core_sound`, `infer_sound`, `check_sound`) · [DTBook.Demo.Ch08](lean/Ch08.html) · [전체 Lean 소스](lean/index.html)

:::keyTerms
*
  * 용어
  * 기호
  * 핵심 의미
  * 첫 등장
*
  * [건전성](glossary/index.html#term-soundness)
  * `infer_sound`, `check_sound`
  * 검사기의 모든 `.ok` 응답에서 적법한 선언적 `Has` 유도를 복원할 수 있다는 보장
  * [§9.1](chapter-09/index.html#ch09-v2-s1)
*
  * [완전성 (타입 추론)](glossary/index.html#term-completeness-type-inference)
  * $`\Gamma \vdash t : A \implies \text{ok}`
  * 유도 가능한 모든 항을 검사기가 받아들이는지 묻는 역방향 성질(맨 람다에서 반증됨)
  * [§9.1](chapter-09/index.html#ch09-v2-s1)
*
  * [변환 증거](glossary/index.html#term-conversion-certificate)
  * `Certificate A B`
  * `Has.conv`를 조립할 때 `whnf`나 `compare`에서 꺼내 쓰는 가운데 `Conv` 전제
  * [§9.1](chapter-09/index.html#ch09-v2-s1)
*
  * [적형 문맥](glossary/index.html#term-well-formed-context)
  * `WF Γ`
  * 핵심 검사를 실행하기 앞서 `context n Γ = .ok ()`로부터 확립하는 문맥 적형성
  * [§9.2](chapter-09/index.html#ch09-v2-s2)
:::

검사의 성공은 어떤 근거를 남길까? 주석을 붙인 판독기를 검사해 성공하면 타입 유도를 다시 만드는 데 필요한 정보가 남는다. 실행을 따라가며 건전성을 증명하고, 거절 응답만으로는 유도의 존재를 가릴 수 없는 이유를 살핀다.

[10장](chapter-10/index.html)에서는 확장한 검사기로 응답열과 귀납 증명을 검사한다.

# 9.1 건전성이 보장하는 것
%%%
tag := "ch09-v2-s1"
number := false
%%%

정리 9.1과 9.2는 합성과 검사가 성공했을 때 그 유도를 복원한다.

건전성은 ‘검사기가 예라고 하면 타입 유도가 있다’로 읽는다. 그 역인 *완전성*은 ‘보고서가 있으면 검사기가 예라고 한다’로 읽는다. 둘은 함수와 관계 사이를 서로 반대 방향으로 잇는다. 건전성은 함수 `Dep.Check.infer`의 답에서 출발해 관계 `Has`의 유도를 만든다. 완전성은 거꾸로 유도에서 출발해 답을 예측해야 한다. 이 책은 건전성을 증명한다. 9.7절에서는 거부를 해석하고, 9.8절에서는 주석 없는 입력에 대한 완전성의 반례를 제시한다.

약속된 유도의 타입은 검사기가 돌려준 바로 그 타입이거나 호출한 쪽이 적은 바로 그 기대 타입이다. 그것과 변환 관계에 있는 다른 타입이 아니다. 유도는 호출한 쪽이 준 문맥에서 성립하고, 정리는 그 문맥이 적형이라는 것도 함께 보증한다.

작은 예로 생각을 잡아 보자. $`T(b)`는 4장의 조건식 타입으로, $`b`가 참이면 $`\mathsf{Bool}`, 아니면 $`\mathsf{Bool}\to\mathsf{Bool}`이다. 식을 분류한다는 것은 그 식에 우주 $`\mathsf{U}_i`를 합성한다는 뜻이다(8.2절). 빈 문맥에서 $`\mathsf{true}`가 $`T(\mathsf{true})`에 맞는지 검사기에 묻는다. 검사기는 먼저 합성의 If로 기대 타입을 분류한다. 조건을 $`\mathsf{Bool}`로 검사하고, 첫째 가지에서 $`\mathsf{U}_0`를 합성하며, 둘째 가지도 $`\mathsf{U}_0`에 속하는지 확인한다. 다음으로 리터럴은 Lit로 $`\mathsf{Bool}`을 합성한다. 마지막으로 비교가 변환의 If-True로 $`T(\mathsf{true})`를 $`\mathsf{Bool}`로 줄이고, 두 트리가 같음을 확인한 뒤 $`\mathsf{Bool}\equiv T(\mathsf{true})`의 증거를 돌려준다. 이 세 결과가 바로 Conv의 세 전제다.

$$`\dfrac{\vdash\mathsf{true}:\mathsf{Bool}\qquad\mathsf{Bool}\equiv T(\mathsf{true})\qquad\vdash T(\mathsf{true}):\mathsf{U}_0}{\vdash\mathsf{true}:T(\mathsf{true})}\ \textsf{Conv}`

전제마다 실행의 한 걸음에서 나왔다. 이 장 전체가 이 읽기를 일반화한다. 검사기가 확인한 전제는 모두 선언적 규칙의 전제가 되고, 어느 규칙인지는 실행의 모양이 정한다.

# 9.2 건전성 진술
%%%
tag := "ch09-v2-s2"
number := false
%%%

8장의 공개 함수는 먼저 `context`로 문맥을 가장 오래된 가정부터 검증하고, 그다음에 핵심 함수 `inferCore`, `checkCore`, `classify`를 실행한다. 그래서 `infer`가 성공하면 문맥에 대해서도 알 수 있는 것이 있다. 두 정리는 문맥의 적형성을 전제가 아니라 결론에 둔다.

*정리 9.1 (합성의 건전성).* 모든 예산 $`n`, 문맥 $`\Gamma`, 항 $`t`, 식 $`A`에 대해 `infer n Γ t = ok A`이면 $`\vdash\Gamma`이고 $`\Gamma\vdash t:A`이다.

*정리 9.2 (검사의 건전성).* 모든 예산 $`n`, 문맥 $`\Gamma`, 식 $`t`와 $`A`에 대해 `check n Γ t A = ok ()`이면 $`\vdash\Gamma`이고, 어떤 층 $`i`에 대해 $`\Gamma\vdash A:\mathsf{U}_i`이며, $`\Gamma\vdash t:A`이다.

두 정리는 모든 예산에서 성립한다. 성공한 실행은 한도 안에서 일을 다 마쳤으므로, 증명은 한도가 얼마였는지 알 필요가 없다. 전제는 성공만 말하고, 정리는 `mismatch`와 `exhausted`에 대해 아무 말도 하지 않는다. 정리 9.2에는 기대 타입이 타입이라는 결론이 하나 더 있다. 검사에서 $`A`는 입력이고, 검사기는 이 입력을 믿지 않는다. 8장의 검사는 언제나 기대 타입의 분류로 시작하며, 이 분류가 덧붙은 결론의 출처다.

Lean에서 두 정리는 동반 파일 `DTBook/Demo/Ch09.lean`의 `Dep.Check.infer_sound`와 `Dep.Check.check_sound`이다.

```lean
namespace Dep.Check

example {n : Nat} {Γ : List E} {t A : E}
    (h : infer n Γ t = .ok A) : WF Γ ∧ Has Γ t A :=
  infer_sound h

example {n : Nat} {Γ : List E} {t A : E}
    (h : check n Γ t A = .ok ()) :
    WF Γ ∧ (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A :=
  check_sound h

end Dep.Check
```

:::disclosure
Lean 4 형식화 · `Dep.Check.core_sound`

동반 모듈 `DTBook.Demo.Ch09`가 상호 건전성 정리 `core_sound`를 증명하고 거기서 `infer_sound`와 `check_sound`를 끌어낸다. [전체 증명 보기](lean/Ch09.html#core_sound).
:::

:::annotatedFormula
공개 합성 및 검사 건전성 정리의 구조 해부

$$`\underbrace{\mathtt{infer}\ n\ \Gamma\ t = \mathtt{ok}\ A}_{\text{1. fueled synthesis run}} \;\Longrightarrow\; \vdash \Gamma \;\land\; \Gamma \vdash t : A, \qquad \underbrace{\mathtt{check}\ n\ \Gamma\ t\ A = \mathtt{ok}\ ()}_{\text{2. fueled checking run}} \;\Longrightarrow\; \vdash \Gamma \;\land\; \underbrace{(\exists i,\ \Gamma \vdash A : \mathsf{U}_i)}_{\text{3. target universe proof}} \;\land\; \Gamma \vdash t : A`

* *1. 연료 독립적 합성 보장:* 어떤 양수 예산 $`n`으로든 `infer`가 끝나기만 하면, 반환된 *정확히 그* 트리 $`A`에서 `WF Γ`와 `Has Γ t A`를 복원한다.
* *2 & 3. 신뢰하지 않는 목표 분류:* `checkCore`가 입력 $`A`를 맨 먼저 분류하므로, `check_sound`는 `Has Γ A (.univ i)`까지 추가로 산출해 복원되는 모든 `Has.conv` 단계의 셋째 전제를 채운다.
:::

:::figureDiagram "ch09-soundness-bridge"
알고리즘적 `infer`/`check` 실행(`Result E` / `Result Unit`)과 `Conv` 증거에서 선언적 `WF Γ` 및 `Has Γ t A` 유도로 돌아가는 건전성 다리.
:::

기대 타입을 왜 분류해야 할까? 항의 타입을 합성해 기대 타입과 비교하기만 하는 검사기도 그럴듯해 보인다. 보조정리 8.4에 따르면 그 검사기가 ‘예’라고 할 때도 변환이 따라온다. 다음 함수는 그 방향 전환만 떼어 낸 것으로, 8장의 실제 합성과 비교로 만들고 분류를 뺐다. 완전한 검사기는 아니다. 문맥을 검증하지 않고, λ 추상·쌍·반사성·조건식을 위한 전용 검사 경우도 없다.

```lean
namespace Dep.Check

def checkSkippingTarget (fuel : Nat) (Γ : List E)
    (t A : E) : Result Unit := do
  let B ← inferCore fuel Γ t
  let _ ← compare fuel B A
  pure ()

example : checkSkippingTarget 8 [] (.lit true)
    (.ite (.lit true) .bool (.lit true)) = .ok () := rfl

example : check 8 [] (.lit true)
    (.ite (.lit true) .bool (.lit true)) = .mismatch := rfl

end Dep.Check
```

기대 타입은 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`이다. 리터럴은 $`\mathsf{Bool}`을 합성하고, 비교는 변환의 If-True로 조건식을 $`\mathsf{Bool}`로 줄인다. 그래서 지름길 검사기는 ‘예’라고 답한다. 실제 검사기는 먼저 기대 타입을 분류한다. 조건식을 합성하면 첫째 가지에서 $`\mathsf{U}_0`를 얻고, 둘째 가지인 리터럴 $`\mathsf{true}`를 $`\mathsf{U}_0`에서 검사한다. 이 검사는 $`\mathsf{Bool}`과 $`\mathsf{U}_0`를 비교한다. 두 트리는 서로 다르고 어느 쪽도 걸음이 없으므로 답은 `mismatch`다.

지름길 검사기의 ‘예’ 뒤에 유도가 있을까? $`\vdash\mathsf{true}:\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`의 유도가 있다고 가정하자. 결론에서 리터럴에 타입을 주는 규칙은 Lit와 Conv뿐이므로 유도는 둘 중 하나로 끝난다. Lit가 주는 $`\mathsf{Bool}`은 다른 트리이므로 유도는 Conv로 끝나고, 그 셋째 전제가 조건식을 분류한다. 조건식의 한 가지는 리터럴 $`\mathsf{true}`이므로, 이 분류에는 $`\mathsf{true}`와 $`\mathsf{Bool}`의 공통 타입이 필요하다. 그러면 $`\mathsf{Bool}`과 $`\mathsf{U}_0`가 변환 관계에 있어야 한다. 동반 파일은 유도에 대한 귀납으로 이 함의를 증명한다.

```lean
namespace Dep.Check

example (h : Has [] (.lit true)
    (.ite (.lit true) .bool (.lit true))) :
    Conv .bool (.univ 0) :=
  unclassified_target_conv h

end Dep.Check
```

[11장](chapter-11/index.html#ch11-v2-s5)에서 $`\mathsf{Bool}`과 $`\mathsf{U}_0`를 분리한다. 두 식은 서로 다른 정규형이라 공통의 식으로 줄어들 수 없다. 이 분리에 의해 지름길의 성공에 대응하는 유도는 없고, 정리 9.2 꼴의 건전성 정리는 지름길 검사기에서 성립하지 않는다. Conv를 적용할 때마다 원래 타입에서의 유도, 두 타입 사이의 변환, 목표 타입이 우주에 속한다는 근거가 필요하다. 검사할 최외곽 타입을 한 번 분류해도 유도 안쪽에서 변환이 목표로 삼는 타입들의 분류는 따로 정당화해야 한다. 건전성 증명은 Conv를 적용할 때마다 그 근거를 제시해야 한다. 이 구현은 실행 중에 그 근거를 얻는다. `checkCore`는 먼저 대조할 타입을 분류한다. 9.3절에서 보듯 다른 설계라면 메타정리로 그 증거를 얻을 수도 있다.

# 9.3 적용 경우 조립
%%%
tag := "ch09-v2-s3"
number := false
%%%

두 정리의 증명은 핵심 함수를 경우별로 따라간다. 적용 경우에 모든 재료가 들어 있으므로 이것부터 조립한다. 8.2절의 검사기 규칙에는 전제가 넷 있고, 공역에 인자를 대입한 결과를 돌려준다.

$$`\dfrac{\Gamma\vdash f\Rightarrow F\quad F\Downarrow_h\Pi x{:}A.\,B\quad\Gamma\vdash(\Pi x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma\vdash a\Leftarrow A}{\Gamma\vdash f\,a\Rightarrow B[a/x]}\ \textsf{Π-Elim}`

이 실행이 성공해 $`B[a/x]`를 돌려주었다고 하자. 네 전제는 모두 더 작은 예산으로 실행했으므로, 증명은 네 전제에 대한 건전성을 가정해도 된다. $`f`의 합성은 유도 $`\Gamma\vdash f:F`를 준다. 머리 축약은 타입 전제가 아니지만, 성공하면 $`F\equiv\Pi x{:}A.\,B`의 증거를 함께 준다(정의 8.2). 드러난 곱을 분류하면 $`\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i`를, 인자를 검사하면 $`\Gamma\vdash a:A`를 얻는다. 선언적 규칙 두 개가 이 네 사실을 결론으로 조립한다.

$$`\dfrac{\dfrac{\Gamma\vdash f:F\qquad F\equiv\Pi x{:}A.\,B\qquad\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i}{\Gamma\vdash f:\Pi x{:}A.\,B}\ \textsf{Conv}\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B[a/x]}\ \Pi\textsf{-Elim}`

Π-Elim은 곱 타입의 함수를 요구하지만, 합성된 $`F`가 곱이라는 보장은 없다. 판독기 호출에서는 조건식 $`T(\mathsf{false})`이다. Conv가 $`f`를 $`F`에서 드러난 곱으로 옮기는데, Conv에는 전제가 셋 있다. 가운데 전제는 머리 축약의 증거가 채운다. 셋째 전제는 *도착* 곱 자체의 형성을 요구한다. 드러난 머리가 입력 타입과 똑같이 적혀 있을 때도 8장이 그것을 분류하는 이유가 이것이다.

이 분류 없이도 될까? $`\Gamma\vdash F:\mathsf{U}_k`를 안다고 해도 $`\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_k`로 넘어가려면 계산이 타입을 보존해야 한다. 의존 언어에서 이것은 5.10절이 책의 범위 밖에 둔 보존 정리의 일부다. 명시적 분류는 빠진 정리를 검사기가 실행마다 하는 검사로 대신한다.

귀납이 성립하는 것은 예산 덕분이다. 예산이 $`n+1`일 때 `inferCore`는 모든 전제를 예산 $`n`으로 실행하므로, $`n`에서 세 핵심 함수의 건전성이 타입 전제를 모두 덮는다. 머리 축약은 증거가 답에 들어 있으므로 가정이 필요 없다.

결론은 $`\Gamma\vdash f\,a:B[a/x]`이다. 그렇다면 $`B[a/x]` 자체는 타입일까? 정리 9.1은 그렇다고 주장하지 않지만, 실행 안에 증거가 있다. $`\Pi x{:}A.\,B`를 분류할 때 검사기는 곱의 우주를 합성했고, 곱의 합성은 Π-Form 경우다. 그 경우는 더 작은 예산으로 $`A`를 $`\Gamma`에서, $`B`를 $`\Gamma,x{:}A`에서 분류했다. 그러니 실행 안에 공역의 분류가 들어 있고, 그 작은 예산에서의 건전성이 $`\Gamma,x{:}A\vdash B:\mathsf{U}_j`를 준다. 인자 검사에서 얻은 $`\Gamma\vdash a:A`와 함께 보조정리 5.4의 뒷부분을 쓰면 $`\Gamma\vdash B[a/x]:\mathsf{U}_j`이다. 동반 파일의 `Dep.Check.infer_typed`는 합성이 성공할 때마다 이것을 말한다. 적형 문맥에서 합성이 돌려준 타입은 타입이다. 둘째 사영과 수송도 같은 추론을 쓴다. 적형 문맥이 필요한 곳은 변수 경우뿐이다. 문맥이 적형이어야 그 항목들이 타입이라는 보장이 있기 때문이다.

8.2절의 판독기 호출에 적용해 보자. $`F_r=\Pi b{:}\mathsf{Bool}.\,T(b)`라 쓴다. 안쪽 적용에서는 $`F_r`의 머리 축약이 Refl로 바로 멈춘다. 검사기는 $`F_r`를 층 $`0`에서 분류하고, $`\mathsf{false}`를 $`\mathsf{Bool}`에서 검사해 $`T(\mathsf{false})`를 얻는다. 바깥 적용에서는 머리 축약이 변환의 If-False 한 걸음으로 $`\mathsf{Bool}\to\mathsf{Bool}`에 이른다. 검사기는 이 화살표를 층 $`0`에서 분류하고 $`\mathsf{true}`를 $`\mathsf{Bool}`에서 검사한다. 바깥 적용을 조립하면 다음과 같다.

$$`\dfrac{\dfrac{\vdash(\mathsf{read}:F_r)\ \mathsf{false}:T(\mathsf{false})\qquad T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}\qquad\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0}{\vdash(\mathsf{read}:F_r)\ \mathsf{false}:\mathsf{Bool}\to\mathsf{Bool}}\ \textsf{Conv}\qquad\vdash\mathsf{true}:\mathsf{Bool}}{\vdash(\mathsf{read}:F_r)\ \mathsf{false}\ \mathsf{true}:\mathsf{Bool}}\ \Pi\textsf{-Elim}`

상수 공역 $`\mathsf{Bool}`에 인자를 대입해도 $`\mathsf{Bool}` 그대로다. 이것은 5.4절이 주석 없는 호출에 대해 설명한 유도다. 다른 점은 안쪽 적용 위에 주석 규칙 Ann이 있고, 정리 4.3의 변환 $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`이 Conv의 가운데 전제로 들어간다는 것뿐이다.

과제 8.4에서는 검사기의 진입점에 전송 구문을 추가한다. 기존 항은 `infer`에 넘기고, 전송에서 주석 붙은 판독기로 만든 쌍은 `Packet`에서 바로 `check`한다. 명세 등식으로 모든 문맥과 예산에서 반환할 답을 정한다. 확장된 검사기의 성공에서 유도를 얻으려면 쌍의 검사에 건전성 정리를 적용해야 한다. 9.7절에서 쓰는 함수 방식은 전송을 주석 붙은 λ를 모드에 적용하는 식으로 적는다. 기존 합성 규칙은 곱을 드러내고 분류한 뒤 그 정의역에서 인자를 검사한다. 건전성 증명은 그 결과들을 모아 적용 유도를 만든다. 어느 쪽에서든 유도를 얻으려면 해당 실행이 성공해야 한다.

# 9.4 나머지 경우
%%%
tag := "ch09-v2-s4"
number := false
%%%

핵심 보조정리는 예산 $`n`에 대해 세 가지를 한꺼번에 말한다. `inferCore n Γ t = ok A`이면 $`\Gamma\vdash t:A`이다. `checkCore n Γ t A = ok ()`이면 어떤 $`i`에 대해 $`\Gamma\vdash A:\mathsf{U}_i`이고 $`\Gamma\vdash t:A`이다. `classify n Γ A = ok i`이면 $`\Gamma\vdash A:\mathsf{U}_i`이다. 셋 다 $`\Gamma`의 적형성을 말하지 않는다. Var는 문맥에서 해당 항목을 조회하지만, `Has`의 어느 규칙도 문맥 전체가 적형이기를 요구하지 않는다(4장). 증명은 $`n`에 대한 귀납이다. 예산이 0이면 세 함수 모두 `exhausted`를 돌려주므로 증명할 것이 없다. 예산이 $`n+1`이면 예산 $`n`에서 세 진술이 성립한다고 가정하고 각 함수의 경우를 차례로 살핀다.

*증명 전략.* 세 함수(`inferCore`, `checkCore`, `classify`)를 하나로 묶은 3중 연언 불변식 `CoreSound n`을 써서 연료 예산 `n : Nat`에 대해 귀납한다. 각 연언 *내부*에서 `Γ`, `t`, `A`를 보편 양화해 두므로 바인더 아래 확장된 문맥(`A :: Γ`)과 예산 `n`에서의 방향 전환 재귀 호출이 귀납가정에 곧바로 들어맞는다.

_Var 경우._ 조회는 저장된 항목을 돌려주되, 지나가는 바인더마다 인덱스를 한 번씩 올린다. 항목 자신의 바인더도 포함한다. 조회가 성공하면 리스트에 대한 귀납으로 `Lookup` 유도를 얻고, Var가 결론을 낸다. _Univ, Bool-Form, Lit 경우_는 같은 이름의 규칙이 주는 타입을 돌려준다.

_Π-Form, Σ-Form, Id-Form 경우._ Id-Form에서는 공통 타입을 분류하고 두 끝점을 그 타입에서 검사하는데, 이것이 규칙의 전제다. 나머지 둘에서는 $`A`를 $`\Gamma`에서, $`B`를 $`\Gamma,x{:}A`에서 분류했다. 귀납가정이 둘을 각각 $`\mathsf{U}_i`와 $`\mathsf{U}_j`로의 유도로 바꾸고, 형성 규칙이 $`\mathsf{U}_{\max(i,j)}`에서 결론을 낸다. 실행이 돌려준 타입이 바로 그것이다.

_Ann 경우._ 실행은 $`t`를 적힌 타입 $`A`에서 검사하고 $`A`를 돌려주었다. 검사는 언제나 목표를 분류하므로, 검사에 대한 가정이 Ann의 두 전제 $`\Gamma\vdash A:\mathsf{U}_i`와 $`\Gamma\vdash t:A`를 한꺼번에 준다.

_If 경우(합성)._ 실행은 조건을 $`\mathsf{Bool}`에서 검사하고, 첫째 가지에서 $`A`를 합성하고, 둘째 가지를 $`A`에서 검사했다. If 규칙이 받는 것이 정확히 이 세 유도다.

_Bool-Elim 경우._ 실행은 조건 $`q`를 $`\mathsf{Bool}`에서 검사하고, 가족 $`P`를 $`\Gamma,z{:}\mathsf{Bool}`에서 분류하고, 두 가지를 $`P[\mathsf{true}/z]`와 $`P[\mathsf{false}/z]`에서 검사했다. 정의 5.2의 Bool-Elim이 요구하는 네 전제가 이것이다. 실행이 돌려준 $`P[q/z]`는 규칙의 결론이다. 검사기도 증명도 조건을 계산하지 않는다.

_Σ-Fst, Σ-Snd 경우._ 적용 경우를 Σ 타입으로 되풀이한다. $`p`의 합성이 $`\Gamma\vdash p:S`를 주고, 머리 축약이 $`S\equiv\Sigma x{:}A.\,B`를 보증하며, 드러난 Σ 타입의 분류가 Conv의 셋째 전제를 채운다. 그러면 Σ-Fst가 $`\mathsf{fst}\ p:A`를, Σ-Snd가 $`\mathsf{snd}\ p:B[\mathsf{fst}\ p/x]`를 결론으로 낸다. 뒤의 것은 실행이 같은 사영으로 만든 타입이다.

_Transport 경우._ 증거 $`h`의 합성이 $`\Gamma\vdash h:I`를 준다. 머리 축약이 $`I\equiv\mathrm{Id}_A(a,b)`를 보증하고, 드러난 동일성 타입의 분류가 Conv를 완성하므로 $`\Gamma\vdash h:\mathrm{Id}_A(a,b)`이다. 실행은 방금 읽어 낸 공통 타입으로 가족 $`P`를 $`\Gamma,x{:}A`에서 분류하고, $`r`을 $`P[a/x]`에서 검사했다. 정의 7.2의 Transport는 이 세 유도를 받아 $`P[b/x]`를 결론으로 내고, 실행도 이 타입을 돌려주었다.

λ 추상, 쌍, 반사성 증명은 합성에서 `mismatch`를 받으므로 그쪽에서는 논증할 것이 없다. 검사는 언제나 목표의 분류로 시작한다. 귀납가정이 이 분류를 $`\Gamma\vdash A:\mathsf{U}_k`로 바꾸고, 이 유도는 검사 진술의 둘째 결론이 되는 동시에 $`A`로 돌아가는 모든 Conv의 셋째 전제가 된다.

_Π-Intro 경우._ 실행은 $`A\Downarrow_h\Pi x{:}D.\,C`로 곱을 드러내 분류하고, 몸을 $`\Gamma,x{:}D`에서 $`C`로 검사했다. Π-Intro가 $`\Gamma\vdash\lambda x.\,b:\Pi x{:}D.\,C`를 준다. 증거를 Sym으로 뒤집어 $`\Pi x{:}D.\,C\equiv A`를 얻고, $`A`의 분류와 함께 Conv를 쓴다. 이 경우는 두 분류를 모두 쓴다. 곱의 분류는 Π-Intro에, $`A`의 분류는 Conv에 쓰인다.

_Σ-Intro 경우._ 실행은 $`\Sigma x{:}D.\,C`를 드러내 분류하고, $`a`를 $`D`에서, $`b`를 $`C[a/x]`에서 검사했다. Σ-Intro가 $`\langle a,b\rangle:\Sigma x{:}D.\,C`를 결론으로 내고, 뒤집은 증거와 Conv로 $`A`에 돌아간다.

_Id-Refl 경우._ 실행은 $`\mathrm{Id}_T(l,r)`를 드러내 분류하고, $`a`를 $`T`에서 검사한 뒤 $`a`를 $`l`, $`r`와 각각 비교했다. Id-Refl이 $`\mathsf{refl}\ a:\mathrm{Id}_T(a,a)`를 준다. 보조정리 8.4가 $`a\equiv l`과 $`a\equiv r`를 주고, 동일성 타입의 합동이 공통 타입의 Refl과 함께 이를 $`\mathrm{Id}_T(a,a)\equiv\mathrm{Id}_T(l,r)`로 바꾼다. 첫 Conv는 $`\mathrm{Id}_T(l,r)`의 분류를 쓰고, 둘째 Conv는 $`A`로 돌아간다. 두 끝점이 한 출처에서 나와야 한다는 Id-Refl의 요구를 검사기의 두 비교가 채운다.

_If 경우(검사)._ If 규칙을 $`A`에서 바로 쓴다.

_Conv 경우._ 그 밖의 항은 모두 방향 전환에 이른다. 실행은 $`B`를 합성했고, 비교가 보조정리 8.4로 $`B\equiv A`를 보증했다. Conv는 합성된 유도, 그 증거, $`A`의 분류를 받는다. 9.1절의 경우이고, 9.2절의 지름길 검사기가 셋째 전제 없이 남겨 둔 경우다.

_분류._ 실행은 $`A`에 대해 어떤 $`U`를 합성했고, 머리 축약이 $`U\equiv\mathsf{U}_i`를 보증했다. Univ가 주는 $`\Gamma\vdash\mathsf{U}_i:\mathsf{U}_{i+1}`과 Conv로 $`\Gamma\vdash A:\mathsf{U}_i`를 얻는다.

문맥 보조정리는 예산에 대한 더 짧은 귀납이다. `context n Γ = ok ()`이면 $`\vdash\Gamma`이다. 빈 문맥은 WF-Empty다. $`\Gamma,x{:}A`에서는 실행이 더 작은 예산으로 $`\Gamma`를 검증하고 $`A`를 $`\Gamma`에서 분류했으므로, 귀납가정과 핵심 보조정리, WF-Ext가 결론을 낸다. 정리 9.1과 9.2는 문맥 보조정리를 핵심 보조정리의 첫째, 둘째 진술과 각각 묶는다.

# 9.5 Lean: 함수를 따라가는 증명
%%%
tag := "ch09-v2-s5"
number := false
%%%

Lean 증명은 9.4절의 경우와 같은 순서로 정의를 따라간다. 첫 도구는 성공한 `do` 블록을 분해한다. 블록 `let x ← r; rest`는 `r >>= fun x => rest`를 뜻하므로, 블록 전체가 성공했다면 `r`이 성공하고 나머지도 성공한 것이다. 동반 파일은 이것을 `simp`용 보조정리로 둔다.

```lean
namespace Dep.Check

example {α β : Type} {r : Result α} {f : α → Result β}
    {b : β} :
    r.bind f = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  unfold Result.bind
  split
  · simp
  · simp
  · simp

end Dep.Check
```

`unfold Result.bind` 뒤에는 목표의 왼쪽이 `match r with …`가 된다. 전술 `split`은 목표에서 첫 `match`나 `if`를 찾아 가지마다 목표를 하나씩 만든다. 각 목표에서 `match`는 그 가지로 바뀌고, 맞춘 식이 어느 패턴인지 기록하는 가정이 생긴다. `r`처럼 맞춘 식이 변수이면 Lean은 가정을 만드는 대신 그 변수를 패턴으로 바꾼다. 여기서 세 목표는 `ok a`, `mismatch`, `exhausted`이고, `simp`가 각각을 닫는다. 변형 `split at h`는 가정 `h` 안의 `match`에 같은 일을 한다. 와일드카드 가지에는 앞의 패턴들이 맞지 않았다는 가정도 붙는다. 위험은 `split`이 이름을 주지 않는다는 데 있다. 새로 생긴 변수에는 3장의 `rename_i`나 뒤따르는 `obtain`으로 이름을 붙여야 한다.

동반 파일의 보조정리 `bind_eq_ok`는 `do`가 만드는 형태인 `>>=`에 대해 같은 사실을 말한다. 이 보조정리와 함께 쓰면 `simp only [inferCore, bind_eq_ok] at h`는 `inferCore`의 등식 하나를 펼치고, 성공한 실행을 전제마다 하나씩인 존재 명제의 사슬로 바꾼다. 둘째로 간단한 사실은 생성자에 관한 것이다. `h : Result.ok a = Result.ok b`이면 `injection h with h'`가 `h' : a = b`를 준다. 같은 생성자를 적용한 두 값은 인자가 같을 때만 같기 때문이다. `.mismatch = .ok b`처럼 서로 다른 생성자에 쓰면 `injection`이 목표를 닫는다. Lean은 생성자를 비교하기 전에 양쪽을 계산하므로, 한쪽이 생성자로 계산되는 함수 호출이어도 `injection`을 쓸 수 있다.

```lean
namespace Dep.Check

example {n l : Nat} {Γ : List E} {A : E}
    (h : inferCore (n+1) Γ (.univ l) = .ok A) :
    Has Γ (.univ l) A := by
  injection h with h
  subst h
  exact .univ

end Dep.Check
```

호출 `inferCore (n+1) Γ (.univ l)`은 `.ok (.univ (l+1))`로 계산되므로 `injection`이 `.univ (l+1) = A`를 준다. 이어서 전술 `subst`가 `A`를 바꾼다(7장). λ 추상의 합성처럼 호출이 `mismatch`로 계산되면 `cases h`가 목표를 닫는다. 서로 다른 생성자를 잇는 `Eq`의 생성자는 없기 때문이다.

핵심 보조정리는 예산 하나에 대한 진술 하나다. 그래야 예산에 대한 귀납의 가정에 세 함수가 모두 들어간다.

```lean
namespace Dep.Check

example (n : Nat) : CoreSound n =
    ((∀ {Γ t A}, inferCore n Γ t = .ok A → Has Γ t A) ∧
     (∀ {Γ t A}, checkCore n Γ t A = .ok () →
        (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A) ∧
     (∀ {Γ A i}, classify n Γ A = .ok i →
        Has Γ A (.univ i))) :=
  rfl

end Dep.Check
```

예산이 0인 경우는 논증할 것이 없다. 각 함수가 곧바로 `exhausted`를 돌려주고, 이것은 `ok`와 같을 수 없다. 전술 `intros`는 목표에 드러난 바인더를 접근할 수 없는 이름으로 한꺼번에 도입한다. 정의를 펼쳐 가정을 더 찾지는 않는다. 이어서 `rename_i h`가 마지막 가정인 실패한 등식에 이름을 붙인다.

```lean
namespace Dep.Check

example : CoreSound 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h

end Dep.Check
```

정리 `core_sound`는 `induction n with`로 `CoreSound n`을 증명한다. 이것은 함수 정의를 따라가는 귀납이다. 세 함수는 서로를 부를 때마다 예산을 하나씩 줄이므로, 귀납가정이 각 재귀 호출에 필요한 바로 그것이 된다. 진술은 연언마다 그 안에서 $`\Gamma`, $`t`, $`A`를 한정하므로 귀납가정을 λ 몸이나 가족의 확장된 문맥에도 쓸 수 있다. 다음 수 경우는 함수마다 하나씩 세 목표로 나뉜다. 합성 목표에서는 `cases t with`가 생성자마다 목표를 만들고, 각 목표는 `inferCore`의 가지 하나를 따라간다. 적용 경우는 9.3절의 논증을 Lean으로 옮긴 것이다.

```lean
namespace Dep.Check

example {n : Nat} {Γ : List E} {f a A : E}
    (ihInfer : ∀ {Γ t A}, inferCore n Γ t = .ok A →
      Has Γ t A)
    (ihCheck : ∀ {Γ t A}, checkCore n Γ t A = .ok () →
      (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A)
    (ihClassify : ∀ {Γ A i}, classify n Γ A = .ok i →
      Has Γ A (.univ i))
    (h : inferCore (n+1) Γ (.app f a) = .ok A) :
    Has Γ (.app f a) A := by
  simp only [inferCore, bind_eq_ok] at h
  obtain ⟨F, hf, ⟨head, hF⟩, -, h⟩ := h
  simp only at h
  split at h
  · rename_i D C
    simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨i, hhead, ⟨⟩, ha, rfl⟩ := h
    have hf' : Has Γ f (.pi D C) :=
      .conv (ihInfer hf) hF (ihClassify hhead)
    exact .app hf' (ihCheck ha).2
  · cases h

end Dep.Check
```

첫 `simp only` 뒤의 `h`는 `f`의 합성이 어떤 `F`를 돌려주었고, 머리 축약이 식 `head`와 증거 `hF : Conv F head`를 돌려주었으며, 블록의 나머지가 성공했다고 말한다. 패턴 `-`는 증명에 더는 필요 없는 머리 축약의 등식을 버리고, 둘째 `simp only`는 쌍의 사영을 `head`로 줄인다. 이제 `split at h`가 검사기의 `match head with`를 나눈다. 첫 목표에서 `head`는 곱이고, `rename_i`가 그 두 부분에 `D`와 `C`라는 이름을 붙인다. 둘째 목표에서 검사기는 `mismatch`라고 답했고, 이것은 `ok A`와 같을 수 없다. 첫 목표에서 패턴 `⟨⟩`는 인자 검사의 `()`에 맞고, `rfl`은 `A` 자리에 `inst C a`를 넣는다. 마지막 두 줄이 9.3절의 유도 트리다.

문맥 보조정리는 예산에 대한 귀납의 다른 형태를 보여 준다. 재귀 호출이 문맥의 꼬리를 검증하므로, 귀납가정 안에서 문맥이 달라질 수 있어야 한다.

```lean
namespace Dep.Check

example {n : Nat} {Γ : List E}
    (h : context n Γ = .ok ()) : WF Γ := by
  induction n generalizing Γ with
  | zero => cases h
  | succ n ih =>
    cases Γ with
    | nil => exact .nil
    | cons A Γ =>
      simp only [context, bind_eq_ok] at h
      obtain ⟨⟨⟩, hΓ, i, hA, -⟩ := h
      exact .cons (ih hΓ) ((core_sound n).2.2 hA)

end Dep.Check
```

`generalizing Γ`가 없으면 가정 `ih`는 원래의 `Γ`에 대해서만 말하고, 꼬리에 대한 호출 `ih hΓ`는 타입 검사를 통과하지 못한다. 1장의 규칙이 여기에도 적용된다. 재귀 호출이 바꾸는 것은 모두 일반화한다.

*흔한 함정: 구문에 대한 구조적 귀납법이나 고정된 문맥이 `core_sound`에서 막히는 이유.* 단순 타입 검사기의 건전성을 증명하는 학습자는 대개 `induction t`부터 시도한다. 단순 타입 알고리즘의 모든 재귀 호출은 `t`의 직접 부분항만 살피기 때문이다. 그러나 `Dep.Check`에서는 `induction t`가 `Π-Elim`과 `Σ-Intro` 양쪽에서 곧바로 벽에 부딪힌다! `inferCore (n+1) Γ (.app f a)`에서는 `f`에 대해 `F`를 합성한 뒤 `whnf n F`가 `.pi D C`를 계산하고 `inferCore`가 `classify n Γ (.pi D C)`를 호출한다. `whnf`가 `F` 안에서 임의의 β 수축, 조건식, 사영을 수행하므로 결과 식 `.pi D C`는 `f`, `a`, `.app f a`의 부분항이 *아니며*, 오히려 `.app f a` 자체보다 더 많은 생성자를 포함할 수도 있다. 마찬가지로 `Σ-Intro`는 `t`나 입력 타입의 부분항이 아닌 `inst C a`에 대해 `checkCore`를 호출한다. 연료 예산 `n : Nat`에 대해 귀납하면 식의 크기와 무관하게 `classify n Γ (.pi D C)`와 `checkCore n Γ b (inst C a)`가 모두 앞수 예산 `n`에서 실행되므로 모든 경우가 한꺼번에 풀린다. 두 번째 함정은 불변식 바깥에 `Γ`를 고정하는 실수(`generalizing Γ` 없이 `∀ n, CoreSoundAt Γ n`으로 진술)다. `Π-Form`, `Π-Intro`, `Bool-Elim`, `Transport`가 확장된 문맥 `D :: Γ`에서 재귀할 때마다 문맥이 고정된 귀납가정은 `Γ`에만 적용되어 `D :: Γ` 호출을 처리하지 못한다. `CoreSound n`의 각 연언 *안쪽에서* `∀ {Γ t A}`로 양화해 두면 예산 `n`의 귀납가정이 모든 확장 문맥에 동시에 적용된다.

검사기가 바뀌어도 이 증명들을 짧고 튼튼하게 유지하는 습관이 몇 가지 있다. 등식은 `simp only [inferCore, bind_eq_ok] at h`로 하나씩 펼친다. 그냥 `simp [inferCore] at h`라고 쓰면 예산이 숫자인 호출까지 계속 펼칠 수 있다. 전제는 `do` 블록의 순서대로 `obtain`으로 분해한다. 그러면 전제의 순서가 바뀌었을 때 바뀐 경우만 깨진다. `cases t with`에는 생성자마다 이름 붙인 경우를 하나씩 적는다. 그러면 새 생성자가 생겼을 때 빠진 경우로 보고된다. 맞춘 식에 손으로 `cases`를 쓰기보다 `split at h`를 쓴다. `split`은 현재 정의가 쓰는 패턴을 그대로 따르기 때문이다. 마지막으로 `#print axioms`는 선언이 기대는 공리를, 쓰인 보조정리를 모두 거슬러 올라가 나열한다.

```lean
#print axioms Dep.Check.infer_sound
#print axioms Dep.Check.check_sound
```

두 답 모두 `[propext, Quot.sound]`이다. 다시 쓰기 전술이 쓰는 표준 공리다. 두 정리 모두 `Classical.choice`에도, 끝나지 않은 `sorry` 뒤에 있는 공리 `sorryAx`에도 기대지 않는다. 이 명령은 정교화가 답하지 않는 질문에 답한다. 정교화되는 증명도 `sorry`로 남겨 둔 보조정리를 쓸 수 있기 때문이다.

# 9.6 판독기 검사의 증거 되찾기
%%%
tag := "ch09-v2-s6"
number := false
%%%

8장은 판독기를 $`F_r=\Pi b{:}\mathsf{Bool}.\,T(b)`에서 성공적으로 검사하며 끝났다. 그 실행을 안쪽 답부터 바깥으로 거꾸로 읽으면, 9.4절의 증명이 걸음마다 유도를 하나씩 쌓는다.

먼저 $`F_r`의 분류를 보자. 곱을 합성하면서 검사기는 $`\mathsf{Bool}`을 층 $`0`에서 분류하고, $`T(b)`를 문맥 $`b{:}\mathsf{Bool}`에서 분류했다. 이때 조건식의 If 경우는 $`b`를 $`\mathsf{Bool}`에서 검사하고 두 가지가 모두 $`\mathsf{U}_0`에 있음을 확인했다. 핵심 보조정리는 이것을 Π-Form으로 바꾼다. 정리 4.3의 유도 대신 검사기가 만든 $`T(b):\mathsf{U}_0`의 유도가 들어가고, 끝에 Refl에 의한 Conv가 붙는다. 다음은 λ 경우다. $`F_r`의 머리 축약은 바로 멈추고, 검사기는 곱을 한 번 더 분류한다. 그리고 문맥에 $`b{:}\mathsf{Bool}`을 추가한 뒤 몸이 $`T(b)`에 맞는지 확인한다. 몸은 case 식인데, case 식에는 따로 검사 규칙이 없으므로 방향 전환을 거쳤다. 그 합성은 Bool-Elim 경우다. 검사기는 조건 $`b`를 Var와 같은 트리의 비교로 $`\mathsf{Bool}`에서 검사하고, 가족 $`T(z)`를 $`z`를 더한 문맥에서 분류한다. 참 가지는 9.1절의 작은 예처럼 $`T(\mathsf{true})`에서 검사한다. 거짓 가지 $`\mathsf{flip}`은 λ다. $`T(\mathsf{false})`의 머리 축약이 If-False로 $`\mathsf{Bool}\to\mathsf{Bool}`을 드러내므로, 9.4절의 λ 경우가 $`\mathsf{flip}`의 몸인 보통 조건식을 $`\mathsf{Bool}`에서 검사한다. 결과 타입은 $`T(z)[b/z]=T(b)`이고, 기대 타입 $`T(b)`와의 비교는 같은 트리에서 성공한다.

결과는 5.6절의 `read_typed`와 같은 판단을, 같은 자리에 같은 규칙을 써서 증명한다. Bool-Elim 위의 Π-Intro, $`\mathsf{U}_0`에 있는 가족, 가지마다 하나씩인 Conv가 그렇다. 덧붙은 걸음은 세 종류다. 방향 전환을 거친 검사 판단은 증거가 Refl일 수도 있는 Conv로 끝난다. λ는 드러난 곱에서 기대 타입으로 돌아가는 Conv로 끝나는데, 여기서는 판독기에 Refl을, $`\mathsf{flip}`에 뒤집은 If-False 걸음을 쓴다. 분류는 합성된 우주에서 보고된 우주로 가는 Conv로 끝난다. 어느 것도 결론을 바꾸지 않으며, 손으로 쓰는 사람이라면 빼 버릴 걸음들이다.

*단계별 추적: 질의 가지에서 증거를 뒤집는 `Has.conv` 샌드위치.* `checkCore`가 $`\Gamma_b = (b{:}\mathsf{Bool})`에서 주석 없는 질의 응답 $`\mathsf{flip}=\lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`을 $`T(\mathsf{false})`에 맞춰 검사할 때 `core_sound`가 조립하는 선언적 유도 트리를 정확히 따라가 보자. 첫째, `checkCore`는 신뢰하지 않는 입력 목표 $`T(\mathsf{false})`를 먼저 분류해 $`\Gamma_b \vdash T(\mathsf{false}) : \mathsf{U}_0`을 얻는다. 둘째, `whnf`가 $`T(\mathsf{false}) \Downarrow_h (\mathsf{Bool}\to\mathsf{Bool})`로 줄이며 *순방향* 증거 $`c : T(\mathsf{false}) \equiv (\mathsf{Bool}\to\mathsf{Bool})`(`Conv.iteFalse`)을 돌려준다. 셋째, `checkCore`는 드러난 화살표를 $`\Gamma_b \vdash (\mathsf{Bool}\to\mathsf{Bool}) : \mathsf{U}_0`으로 분류하고 $`\Gamma_b, x{:}\mathsf{Bool}`에서 조건식 본체를 검사하므로 `Π-Intro`가 $`\Gamma_b \vdash \mathsf{flip} : \mathsf{Bool}\to\mathsf{Bool}`을 만든다. 마지막으로 줄어든 화살표가 아니라 호출자가 적은 원래 목표 $`T(\mathsf{false})`에서 $`\mathsf{flip}`을 돌려주기 위해, `core_sound`는 `Conv.symm`으로 $`c`를 뒤집고 맨 처음 수행한 목표 분류를 `Conv`의 셋째 전제에 꽂아 넣는다.

$$`\dfrac{\dfrac{\Gamma_b\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0 \quad \Gamma_b,x{:}\mathsf{Bool}\vdash\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}:\mathsf{Bool}}{\Gamma_b\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}}\ \Pi\textsf{-Intro} \qquad (\mathsf{Bool}\to\mathsf{Bool})\equiv T(\mathsf{false}) \qquad \Gamma_b\vdash T(\mathsf{false}):\mathsf{U}_0}{\Gamma_b\vdash\mathsf{flip}:T(\mathsf{false})}\ \textsf{Conv}`

두 우주 분류가 왜 모두 쓰였는지 주목하자. `Π-Intro`는 *줄어든* 화살표 $`\mathsf{Bool}\to\mathsf{Bool}`의 형성을 요구한 반면, 바깥 `Conv`는 `whnf` 증거를 뒤집은 뒤 도착점이 된 *축약 전* 목표 $`T(\mathsf{false})`의 형성을 요구했다.

*따름정리 9.3 (검사기에서 얻는 판독기의 유도).* $`\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)`이고 $`\vdash(\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b))\ \mathsf{false}\ \mathsf{true}:\mathsf{Bool}`이다. 둘 다 검사기의 성공한 실행에서 나온다. 앞의 것은 판독기에 대한 `check`에서 정리 9.2로, 뒤의 것은 주석을 단 호출에 대한 `infer`에서 정리 9.1로 얻는다.

Lean에서 두 실행은 Lean이 계산으로 판정하는 등식이고, 건전성이 이 등식을 유도로 바꾼다. 이 블록은 5장의 `read`에 기댄다.

```lean -keep
namespace Dep.Check

theorem read_checked :
    Has [] read (.pi .bool (T (.var 0))) ∧
    Has [] (.app (.app (.ann read (.pi .bool (T (.var 0))))
      (.lit false)) (.lit true)) .bool := by
  have reader : check 32 [] read
      (.pi .bool (T (.var 0))) = .ok () := rfl
  have call : infer 32 []
      (.app (.app (.ann read (.pi .bool (T (.var 0))))
        (.lit false)) (.lit true)) = .ok .bool := by decide
  exact ⟨(check_sound reader).2.2, (infer_sound call).2⟩

end Dep.Check
```

5.6절에서는 규칙, 가족, 변환을 모두 우리가 골랐다. 여기서는 식 두 개와 예산 하나를 적었을 뿐이고, Lean이 검사기를 실행했으며, 건전성 정리가 유도를 만들었다. 첫째 연언에 Π-Elim을 쓰면 모든 닫힌 불 값 $`q`에 대해 정리 5.3을 얻는다. 통하는 가장 작은 예산은 첫째 실행이 $`10`, 둘째 실행이 $`13`이다.

6장과 7장의 열린 예에서도 같은 방법으로 유도를 되찾는다. 검사기는 정리 6.3의 소비자를 $`\mathsf{Packet}\to\mathsf{Bool}`에서 받아들이고, 정리 7.3의 옮긴 응답을 문맥 $`b,c{:}\mathsf{Bool},\ h{:}\mathrm{Id}_{\mathsf{Bool}}(b,c),\ r{:}T(b)`에서 $`\mathsf{Packet}`으로 받아들인다. Lean 리스트에서는 이 문맥을 새 가정부터 적는다.

```lean -keep
namespace Dep.Check

example : Has [] consume (arr Packet .bool) := by
  have run : check 32 [] consume (arr Packet .bool) =
      .ok () := rfl
  exact (check_sound run).2.2

example :
    let Γ : List E := [T (.var 2),
      .id .bool (.var 1) (.var 0), .bool, .bool]
    WF Γ ∧ Has Γ (moveReply (.var 2) (.var 1) (.var 0))
      Packet := by
  intro Γ
  have run : check 32 Γ
      (moveReply (.var 2) (.var 1) (.var 0)) Packet =
      .ok () := rfl
  exact ⟨(check_sound run).1, (check_sound run).2.2⟩

end Dep.Check
```

둘째 예는 문맥의 적형성도 되찾는다. 가장 오래된 가정 $`b`와 $`c`는 불 값이고, 검사기는 증거 타입 $`\mathrm{Id}_{\mathsf{Bool}}(b,c)`를 둘의 문맥에서 분류하고, $`T(b)`를 $`h`까지 들어간 문맥에서 분류한다. 7장은 이 문맥이 말이 된다고 가정했지만, 여기서는 `context`를 한 번 실행해 그것을 확인한다.

*검사기는 어떤 입력을 받아들이는가?* 언제나 `mismatch`를 돌려주는 검사기는 성공 응답이 하나도 없으므로 정리 9.1과 9.2의 함의를 자명하게 만족한다. 아래 등식들은 이 책의 검사기가 실제로 성공을 돌려주는 입력을 보여 준다. 판독기를 시그니처에서 검사하고, 소비자를 구체적인 패킷에 적용하고, 수송한 응답을 도착 모드의 패킷에 담는다. 함수 자리에 있는 소비자의 타입을 합성하려면 타입 주석이 필요하다. 수송의 반사성 증거에도 동일성 타입을 합성할 수 있도록 주석을 단다.

```lean -keep
namespace Dep.Check

theorem checker_accepts_part2_examples :
    check 32 [] read readerSignature = .ok () ∧
    infer 32 [] (.app (.ann consume (arr Packet .bool))
      (.pair (.lit false) flipBit)) = .ok .bool ∧
    check 32 [] (moveReply (.lit true)
      (.ann (.refl (.lit true))
        (.id .bool (.lit true) (.lit true)))
      (.lit true)) Packet = .ok () :=
  ⟨rfl, rfl, rfl⟩

end Dep.Check
```

# 9.7 거절 응답으로 알 수 있는 것
%%%
tag := "ch09-v2-s7"
number := false
%%%

건전성은 한 방향이다. ‘예’를 유도로 바꾸지만 `mismatch`나 `exhausted`에 대해서는 아무 말도 하지 않는다. 거부는 한 실행의 한 검사가 실패했거나 실행이 끝나지 않았다는 보고다. 다음 네 거부로 그 보고가 무엇을 말하는지 살펴보자.

```lean -keep
namespace Dep.Check

example : infer 32 [] read = .mismatch := rfl

example : check 9 [] read (.pi .bool (T (.var 0))) =
    .exhausted := rfl

example : infer 32 []
    (.app (.ann (.lam (.pair (.var 0) (.app read (.var 0))))
      (.pi .bool Packet)) flipBit) = .mismatch := rfl

example : check 32 [] (.univ 0) (.univ 0) = .mismatch := rfl

end Dep.Check
```

첫째 거부는 유도할 수 있는 판단에 관한 것이다. 맨 판독기의 합성은 λ에서 실패한다. λ에는 합성 규칙이 없기 때문이다. 그런데도 따름정리 9.3은 $`\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)`를 준다. 이 `mismatch`는 판독기에 타입이 없다는 말이 아니라, 합성이 잘못된 질문이었다는 말이다. 둘째 거부는 따름정리 9.3과 같은 검사를 예산 $`9`로, 곧 통하는 가장 작은 예산보다 하나 적게 실행한 것이다. `exhausted`는 실행에 걸음이 더 필요했다는 것만 말하며, 정리 9.2는 이에 대해 아무것도 주장하지 않는다.

셋째 거부에서는 9.3절에서 설명한 함수 방식의 전송을 쓴다. 프로그램 $`\mathsf{send}=\lambda b.\,\langle b,\mathsf{read}\ b\rangle`에 $`\Pi b{:}\mathsf{Bool}.\,\mathsf{Packet}`을 주석으로 달고 $`\mathsf{flip}`에 적용한 것이다. 검사기는 주석의 곱을 드러내고 인자를 정의역 $`\mathsf{Bool}`에서 검사한다. 인자는 λ이고, λ를 검사하려면 기대 타입의 머리에 곱이 있어야 한다. 그러나 $`\mathsf{Bool}`은 걸음도 없고 곱도 아니다. 실패한 검사가 이것이다. 이에 대응하는 선언적 주장은 $`\mathsf{send}\ \mathsf{flip}`에 아무 타입도 없다는 것이다. 이 검사는 그 주장을 증명하지 않는다. 적용에 타입을 주는 유도가 있다고 가정하자. 주석 규칙을 거꾸로 읽고, 변환 관계인 두 곱은 정의역도 변환 관계라는 곱의 단사성을 쓰면, $`\mathsf{flip}`에 $`\mathsf{Bool}`과 변환 관계인 타입이 있어야 한다. λ의 유도는 Π-Intro 뒤에 변환이 이어지는 꼴로 끝나므로, 그 타입은 어떤 곱과 변환 관계에 있게 된다. 이때 $`\mathsf{Bool}`을 배제하려면 단사성 자체와 마찬가지로 합류성이 다시 필요하다. 이 거부가 왜 바람직한지는 실행이 보여 준다. 주석이 지워지고, 바깥 β 걸음이 $`\langle\mathsf{flip},\mathsf{read}\ \mathsf{flip}\rangle`을 만들고, Pair-R 아래에서 $`\mathsf{read}`의 β 걸음이 $`\mathsf{flip}`에 대한 case 식을 만든다. 그 뒤 Case-Cond는 λ에서 걸음을 내지 못한다. 쌍은 값이 되기 전에 막힌다. 연습 시트에서 마지막 두 상태를 Lean으로 확인한다.

넷째 거부는 $`\mathsf{U}_0:\mathsf{U}_0`이다. 검사는 Univ로 $`\mathsf{U}_1`을 합성해 $`\mathsf{U}_0`와 비교한다. 두 트리 모두 걸음이 없고 층이 다르다. $`\vdash\mathsf{U}_0:\mathsf{U}_0`의 유도가 없다는 선언적 주장은 이보다 강하다. 유도가 있다면 Univ 뒤에 변환이 이어지는 꼴로 끝날 것이고, 그러면 $`\mathsf{U}_1`과 $`\mathsf{U}_0`가 변환 관계에 있게 된다. 과제 시트는 여기까지를 Lean으로 증명한다. 서로 다른 우주는 변환 관계에 있지 않다는 마지막 걸음은 이번에도 모든 변환 사슬에 대한 진술이다. 이 주장은 중요하다. Löh, McBride, Swierstra는 $`*`의 종류가 $`*`인 자기들의 체계에서는 Girard의 역설로 어떤 타입에도 원소를 만들 수 있어 체계가 건전하지 않으며, 표준적인 해결책은 우주의 위계라고 지적한다([§5, p. 1029](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=29)). 4장은 그 위계를 Univ에 넣었다. [11.5절](chapter-11/index.html#ch11-v2-s5)의 생성자 분리와 우주 층 단사성으로 마지막 논증을 마친다.

이 경우들은 세 질문을 구별한다. 검사기가 항을 받아들였는가? 이것은 계산이며 `rfl`로 판정한다. 유도가 있는가? ‘예’라는 답은 정리 9.1과 9.2로 이 질문을 해결하지만, 첫째 예가 보여 주듯 ‘아니오’는 그렇지 못하다. 유도가 없는가? 이 질문에는 모든 유도에 대한 논증이 필요하고, 이 언어에서는 그 논증이 변환 전체를 거친다. 8.6절은 `exhausted`를 `mismatch`로 읽지 말라고 경고했다. 건전성은 여기에 두 답 모두 유도가 없다는 증명이 아니라는 경고를 더한다.

이 절의 호출을 불 타입과 가장 낮은 우주를 비교한 결과와 대조하자. `compare`는 순회를 끝내고 서로 다른 트리를 얻어 `mismatch`를 돌려준다. [11장](chapter-11/index.html#ch11-v2-s9)은 이 응답으로 비교가 끝나면 변환 불가능함을 증명한다. 한편 주석 없는 판독기를 `infer`에 주면 타입 비교 없이 λ에서 `mismatch`가 나온다. 소진된 실행은 주어진 한도에 이른 것이다.

*표 9.1 (검사기의 세 응답 해석하기).*

:::table +header
*
  * 절차 및 응답
  * 작동상 의미
  * 증명된 선언적 보장
  * 미결로 남는 사항
*
  * `infer n Γ t = .ok A`
  * 예산 $`n` 안에 문맥 검증과 합성이 완료됨
  * `WF Γ ∧ Has Γ t A` (정리 9.1)
  * 실행 시 항 $`t`의 종료 여부
*
  * `check n Γ t A = .ok ()`
  * 문맥 검증, 목표 분류, 검사가 모두 완료됨
  * `WF Γ ∧ (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A` (정리 9.2)
  * 실행 시 항 $`t`의 종료 여부
*
  * `compare n A B = .mismatch`
  * 양쪽 깊은 축약이 완료되어 서로 다른 정규형 트리에 도달함
  * `¬ Conv A B` (정리 11.6, 합류성 경유)
  * — (확정적 변환 불가능성)
*
  * `infer` / `check` `= .mismatch`
  * 머리 검사, 비교, 또는 합성 규칙 부재로 실패함
  * 정리 9.1–9.2만으로는 보장 없음
  * `(λx. x) true`처럼 유도 가능한 주석 없는 항도 `.mismatch` 발생
*
  * 임의 호출 `= .exhausted`
  * 완료 전에 연료 예산 $`n`이 소진됨
  * 보장 없음
  * $`n`을 늘리면 `.ok`, `.mismatch`, `.exhausted` 모두 가능
:::

*이 책의 보증 지도.* 단순 언어의 실행 규칙에서 의존 언어의 타입 규칙과 검사기까지 어떤 성질을 증명했는지 정리한다. 각 행의 링크에서 근거를 확인할 수 있다.

:::table +header
*
  * 확인한 성질
  * 확인할 곳
*
  * 단순 언어에서 타입이 있는 닫힌 항은 값이거나 한 걸음 움직인다. 한 걸음 움직여도 같은 문맥에서 타입이 유지된다. 타입이 있는 닫힌 항에서 유한 번 실행으로 도달한 항도 값이거나 한 걸음 더 움직인다.
  * [진행(3.2)](chapter-03/index.html#ch03-v2-s4), [보존(3.3)](chapter-03/index.html#ch03-v2-s5), [타입 안전성(3.4)](chapter-03/index.html#ch03-v2-s7).
*
  * 단순 언어에서 타입이 있는 닫힌 항은 유한 번 실행으로 값에 도달할 수 있다(약정규화).
  * [따름정리 3.10](chapter-03/index.html#ch03-v2-s8).
*
  * 의존 언어에서 가정을 하나 늘리면 인덱스를 올린 항의 타입 판단이 유지된다. 타입이 맞는 치환을 항과 타입 양쪽에 적용해도 타입 판단이 유지된다.
  * [5.7절](chapter-05/index.html#ch05-v2-s7)의 `Has.weaken`, `Has.subst`와 한 변수 치환 보조정리 5.4.
*
  * 비교가 성공하면 변환의 증거가 있다. 합성이 성공하면 문맥이 적합하고 반환된 타입에서 유도가 있다. 검사에 성공하면 문맥과 유도에 더해 주어진 목표 타입이 우주에 속한다는 근거가 있다.
  * [비교(정의 8.3)](chapter-08/index.html#ch08-v2-s5)와 [정리 9.1과 9.2](chapter-09/index.html#ch09-v2-s2).
*
  * 판독기, 패킷 소비, 수송에 관한 구체적인 닫힌 입력에서 검사기가 성공한다.
  * [9.6절](chapter-09/index.html#ch09-v2-s6)의 `checker_accepts_part2_examples`.
*
  * 의존 언어에서 병렬 환원 경로는 합류한다. 닫힌 적형 항의 실행은 안전하며, 닫힌 항의 합성이나 검사에 성공하면 이 안전성을 얻는다.
  * [합류성](chapter-11/index.html#ch11-v2-s5)과 [검사 성공 뒤의 안전성](chapter-11/index.html#ch11-v2-s8).
*
  * 비교가 불일치를 돌려주면 변환 불가능하다. 주석 없는 적용 $`(\lambda x.\,x)\ \mathsf{true}`의 타입은 $`\mathsf{Bool}`이지만, 한도가 맨 람다까지 닿으면 합성과 검사가 모두 이 항을 거절한다. 따라서 주석 없는 입력에 대한 완전성은 거짓이다. 적절한 주석과 충분한 연료 아래에서의 완전성, 의존 언어의 정규화, 변환의 결정 가능성, 일관성은 이 책에서 증명하지 않는다.
  * [비교와 한계](chapter-11/index.html#ch11-v2-s9).
:::

# 9.8 범위 밖: 완전성
%%%
tag := "ch09-v2-s8"
number := false
%%%

완전성 정리라면 방향이 반대다. 유도할 수 있는 판단은 모두 검사기가 받아들인다는 것이다. 이렇게 진술하면 우리 검사기에서는 거짓이고, 그 이유는 변환과 상관이 없다. 항 $`(\lambda x.\,x)\ \mathsf{true}`는 Π-Intro와 Π-Elim으로 유도하면 타입이 $`\mathsf{Bool}`이지만, 맨 판독기에서처럼 합성은 λ에서 실패한다. 함수 자리는 여전히 합성되어야 하므로, 함수까지 닿을 만큼 예산이 있으면 $`\mathsf{Bool}`에 대한 검사도 실패한다. 주석을 보태고 연료를 충분히 주는 별도의 완전성 명제도 생각할 수 있다. 이 책은 우리 검사기에 대해 그런 명제를 증명하지 않는다. Dunfield와 Krishnaswami는 올바른 진술을 *주석 가능성(annotatability)*이라 부른다. 유도할 수 있는 판단은 항에 주석을 더 단 어떤 형태에서 성립한다는 것이다([§3.2, p. 5](https://arxiv.org/pdf/1908.05839v2#page=5)). 그들은 자기들의 방법으로 만든 체계에 대해 이것을 선언적 유도에 대한 귀납으로 증명한다([§4.5.3, p. 12](https://arxiv.org/pdf/1908.05839v2#page=12)).

의존 타입과 변환을 쓰는 체계에서 $`\Gamma\vdash f:F`이고 $`F\equiv\Pi x{:}A.\,B`라고 하자. 머리 축약은 한도 안에 곱을 드러내야 한다. [11장](chapter-11/index.html#ch11-v2-s5)은 합류성과 분리 $`\mathsf{Bool}\not\equiv\mathsf{U}_0`, $`\mathsf{U}_1\not\equiv\mathsf{U}_0`를 증명한다. 그래도 적형 식의 정규화와 주석 있는 입력의 완전성 논증은 남는다. 원시 구문의 자기 적용 $`(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)`는 자기 자신으로 줄어든다.

변환이 없는 단순 타입 계산에서 매개변수 타입을 적은 추상을 생각해 보자. 추상의 타입을 추론할 때는 그 주석으로 문맥을 늘리고 몸체의 타입을 추론한 뒤 화살표 타입을 만든다. 적용에서는 함수의 화살표 타입을 추론한 뒤 그 정의역과 인자에서 추론한 타입의 구조가 같은지 비교한다. 타입 유도에 대한 귀납으로 완전성을 증명할 때 이것이 추상과 적용의 경우다. 귀납가정으로 바로 아래 항들의 타입을 얻기 때문이다. 이렇게 주석을 단 계산에서는 완전성에 손이 닿는다. 이 책의 검사기가 주석 없는 λ에서 추론할 때는 읽어 올 매개변수 타입이 없고, 타입을 비교하다 계산이 필요해 걸음 예산을 다 쓸 수도 있다.

마지막 논증은 검사의 성공을 닫힌 프로그램의 안전성과 연결한다. [11장의 맺음말](chapter-11/index.html#ch11-v2-s9)에서 이어서 읽을 수 있다.

::::proofExercise
*칠판 연습 9.1 (`checkSkippingTarget`이 정리 9.2를 깨뜨리는 이유).* `Dep.Has`에서 $`\vdash \mathsf{true} : \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`를 유도할 수 있다면 `Conv .bool (.univ 0)`가 성립함을 `Has` 유도에 대한 귀납(`unclassified_target_conv`)으로 증명하라. 11장의 머리 생성자 분리가 어떻게 이를 `checkSkippingTarget`의 비건전성으로 연결하는지 설명하라.

:::disclosure
증명 개요

1. `Has [] (.lit true) C`와 `Conv C (.ite (.lit true) .bool (.lit true))`로 일반화하거나 `.lit true`에 타입을 줄 수 있는 마지막 규칙을 살피면 `Has.lit`와 `Has.conv`뿐이다.
2. `Has.lit`는 목표 타입 `.bool`을 주는데 이는 `.ite (.lit true) .bool (.lit true)`와 구문적으로 같지 않으므로, 모든 유도는 셋째 전제에서 `.ite (.lit true) .bool (.lit true) : .univ i`를 분류하는 `Has.conv`로 끝나야 한다.
3. 뒤따르는 `Has.conv` 단계들을 감안해 `Has.ite`를 역전하면 두 가지 `.bool`과 `.lit true`가 `.univ i`와 변환 가능한 공통 타입을 가져야 한다. `.bool`의 타입은 `.univ (j + 1)`과 변환 가능하고 `.lit true`의 타입은 `.bool`과 변환 가능하므로 추이성이 `Conv .bool (.univ 0)`를 강제하며, 따름정리 11.2가 이를 반박한다. 따라서 `checkSkippingTarget 8 [] (.lit true) (.ite (.lit true) .bool (.lit true)) = .ok ()`에는 선언적 `Has` 유도가 *전혀 존재하지 않는다*.
:::
::::

# 9.9 이 장에서 새로 소개한 Lean 구성 요소
%%%
tag := "ch09-v2-s9"
number := false
%%%

다음 구성 요소는 함수의 답을 분해하고, 증명이 무엇에 기대는지 확인한다.

:::table +header
*
  * 구성 요소
  * 하는 일
  * 절
*
  * `split`, `split at h`
  * 목표나 `h` 안의 첫 `match`나 `if`에서 가지마다 목표를 하나씩 만들고, 어느 패턴이 맞는지 기록한다.
  * 9.5
*
  * `injection h with h'`
  * 한 생성자를 두 번 적용한 값 사이의 등식에서 인자들의 등식을 얻는다. 생성자가 다르면 목표를 닫는다.
  * 9.5
*
  * `induction n generalizing x with`
  * `n`에 대한 재귀로 정의한 함수를 따라가는 귀납이다. 재귀 호출이 바꾸는 변수는 모두 가정 안에서 달라질 수 있어야 한다.
  * 9.5
*
  * `intros`
  * 목표에 드러난 바인더를 접근할 수 없는 이름으로 한꺼번에 도입한다. 정의는 펼치지 않는다.
  * 9.5
*
  * `#print axioms`
  * 선언이 기대는 공리를 나열한다. 끝나지 않은 증명에서 온 `sorryAx`도 포함한다.
  * 9.5
:::

이 장의 연습 시트, 과제 시트, 해답은 서로 다른 Lean 파일이다. 장 아래 패널에서 받을 수 있다.

이 방법에는 _The Hitchhiker's Guide to Logical Verification_이라는 선례가 있다. 그 책은 §10.3(144쪽)에서 Hoare 논리가 큰걸음 의미론에 대해 건전하다는 말의 뜻을 설명한다. 유도할 수 있는 삼중쌍은 모든 실행이 만족한다는 것이다. §11.7(158쪽)에서는 표시 의미론을 큰걸음 의미론과 대조해 검증한다. 언어를 새로 기술했다면 먼저 있던 기술과 일치한다는 것을 증명한 뒤에 믿는다. 8장이 따른 검사기의 저자 Löh, McBride, Swierstra는 자기 구현을 “설명의 수단”으로 내놓고, 구현이 올바르다는 증명은 다른 연구에 맡긴다([§6, p. 1030](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=30)). 이 장이 우리 검사기에 대해 그 증명을 한다.
