-- English SHA-256: 84f898960759bc82a13bbf2cef6f4ac489126c823942bfeb739ae633774d18a1
-- Terminology SHA-256: 3392c6de6b506cad75ddef1021c45abc17c9d6e881ea403702e73e346e8b9fb9
import DTBook.Disclosure
import DTBook.Translations.Ch08
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "문맥과 타입 유도" =>
%%%
tag := "ch09"
file := "chapter-09"
%%%

8장은 작은 함수형 언어의 항을 정했다. 변수는 de Bruijn 인덱스이고, 불 리터럴, 조건식, 주석 있는 람다 추상, 적용이 있다. 이 문법은 생성자로 만든 모든 트리를 받아들이며, 그중에는 프로그램으로서 말이 안 되는 트리도 있다. 항 $`\mathsf{true}\ \mathsf{false}`는 불 값을 함수처럼 적용한다. 항 $`\mathsf{if}\ (\lambda{:}\mathsf{bool}.\,\#0)\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`는 함수를 조건으로 쓴다. 항 $`\#0`만 단독으로 있으면 아무것도 묶지 않은 변수를 가리킨다.

이런 항을 실행하면, 답이 나오지 않았는데도 적용할 규칙이 없는 지점에 이른다. 우리는 이런 항을 실행 전에 정적 검사로 걸러 내고 싶다. 그 검사가 *타입 판단* $`\Gamma\vdash t:A`이며, "문맥 $`\Gamma`에서 항 $`t`의 타입은 $`A`이다"라고 읽는다. 문맥은 자유 변수의 타입을 기록한다. 변수가 인덱스이므로 문맥은 목록이고, $`i`번 항목이 $`\#i`의 타입이다.

타입 판단은 7장의 한 걸음 축약처럼 추론 규칙으로 정의하고, 타입 유도는 규칙 적용의 트리다. 추론의 두 방향이 중요하다. 유도를 쌓으면 항에 타입이 있음을 보일 수 있다. 유도를 역전하면, 즉 마지막 규칙의 전제를 읽어 내면 타입이 있는 항의 부분에 대한 정보를 되찾을 수 있다.

이 장을 마치면 불 값이 있는 단순 타입 람다 계산의 문맥과 타입 규칙을 Lean으로 정의하고, 빈 문맥에서 항등 함수의 타입 $`\mathsf{bool}\to\mathsf{bool}`을 유도하며, 열린 항 $`\#0`이 빈 문맥에서 타입을 갖지 않음을 증명하고, 적용에 대한 역전 보조정리를 증명하게 된다. $`t_1\,t_2`의 유도에서 타입 $`A`와 함께 $`t_1:A\to B`와 $`t_2:A`의 유도를 얻는다는 보조정리다.

# 문맥과 타입 규칙
%%%
tag := "ch09-s1"
%%%

*정의 9.1 (문맥).* *타입 문맥* $`\Gamma`는 타입의 유한 목록이다. $`0`번 위치, 즉 목록의 머리에 있는 항목이 가장 최근에 묶인 변수의 타입이다. $`A`를 맨 앞에 추가한 문맥을 $`A::\Gamma`로 쓰고, $`\Gamma`의 $`i`번 항목이 있으며 그것이 $`A`일 때 $`\Gamma(i)=A`로 쓴다. 빈 문맥은 $`[]`로 쓴다.

문맥 맨 앞에 항목을 추가하는 것은 8장에서 바인더 아래로 들어가는 것에 대응한다. 람다 추상 하나 더 아래에서 인덱스 $`0`은 새 매개변수를, 인덱스 $`i+1`은 바깥에서 인덱스 $`i`가 가리키던 것을 가리킨다. Lean에서 문맥은 `List Ty`이고, `Γ[i]?`가 조회이며 `some A`나 `none`을 돌려준다.

*정의 9.2 (타입 판단).* 판단 $`\Gamma\vdash t:A`는 다음 규칙에 대해 닫힌 가장 작은 관계다.

$$`\frac{\Gamma(i)=A}{\Gamma\vdash\#i:A}\ \textsf{T-Var}\qquad\frac{}{\Gamma\vdash b:\mathsf{bool}}\ \textsf{T-Lit}`

$$`\frac{\Gamma\vdash t_1:\mathsf{bool}\quad\Gamma\vdash t_2:A\quad\Gamma\vdash t_3:A}{\Gamma\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:A}\ \textsf{T-If}`

$$`\frac{A::\Gamma\vdash t:B}{\Gamma\vdash\lambda{:}A.\,t:A\to B}\ \textsf{T-Abs}\qquad\frac{\Gamma\vdash t_1:A\to B\quad\Gamma\vdash t_2:A}{\Gamma\vdash t_1\,t_2:B}\ \textsf{T-App}`

규칙 T-Var에는 전제 판단 대신 측면 조건이 있다. 조회가 타입 $`A`로 성공해야 한다. T-Lit은 두 리터럴 $`b\in\{\mathsf{true},\mathsf{false}\}` 모두에 적용된다. T-If는 조건이 불 타입이고 두 가지가 같은 타입 $`A`를 갖기를 요구하며, 실제로 어느 가지가 선택될지는 상관하지 않는다. 전제의 문맥이 결론의 문맥과 다른 규칙은 T-Abs뿐이다. 본체는 주석 $`A`로 확장한 문맥에서 검사한다. T-App에서 인자의 타입 $`A`는 두 전제에 모두 나오지만 결론에는 나오지 않는다.

Lean에서 이 판단은 규칙마다 생성자 하나를 둔 귀납족 `HasType : Ctx → Tm → Ty → Prop`이다. 규칙 T-Lit은 두 리터럴을 모두 다루는 생성자 `lit`이다.

```lean
namespace STLC

abbrev Ctx := List Ty

inductive HasType : Ctx → Tm → Ty → Prop where
  | var : Γ[i]? = some A → HasType Γ (.var i) A
  | lit : HasType Γ (.lit b) .bool
  | ite : HasType Γ c .bool → HasType Γ t A →
      HasType Γ e A → HasType Γ (.ite c t e) A
  | lam : HasType (A :: Γ) b B →
      HasType Γ (.lam A b) (.arr A B)
  | app : HasType Γ f (.arr A B) → HasType Γ a A →
      HasType Γ (.app f a) B
```

판단 $`\Gamma\vdash t:A` 전체는 대상 언어의 타입 체계에 속한다. Lean 명제 `HasType Γ t A`가 그 판단을 진술하고, 그 명제의 증명이 유도다.

# 유도
%%%
tag := "ch09-s2"
%%%

*예 9.1 (항등 함수).* 빈 문맥에서 항등 함수 $`\lambda{:}\mathsf{bool}.\,\#0`의 타입은 $`\mathsf{bool}\to\mathsf{bool}`이다. 유도를 뿌리부터 읽어 보자. 항이 람다 추상이므로 마지막 규칙은 T-Abs이고, 그 전제는 문맥 $`[\mathsf{bool}]`에서 본체 $`\#0`을 검사한다. $`[\mathsf{bool}]`에서 인덱스 $`0`을 조회하면 $`\mathsf{bool}`이므로 T-Var가 적용된다.

$$`\frac{\dfrac{[\mathsf{bool}](0)=\mathsf{bool}}{[\mathsf{bool}]\vdash\#0:\mathsf{bool}}\ \textsf{T-Var}}{[]\vdash\lambda{:}\mathsf{bool}.\,\#0:\mathsf{bool}\to\mathsf{bool}}\ \textsf{T-Abs}`

*예 9.2 (적용).* 항 $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}`는 빈 문맥에서 타입 $`\mathsf{bool}`을 갖는다. 마지막 규칙은 $`A=\mathsf{bool}`, $`B=\mathsf{bool}`인 T-App이다. 첫 전제는 예 9.1의 유도이고, 둘째 전제는 $`\mathsf{true}`에 대한 T-Lit이다. 전제의 순서가 중요하다. 첫째는 함수에 대한 것이고 둘째는 인자에 대한 것이다.

*보조정리 9.1 (열린 변수).* 모든 타입 $`A`에 대해 $`[]\vdash\#0:A`의 유도는 없다.

*증명.* 유도가 있다고 하고 마지막 규칙을 역전하자. 항이 변수이므로 규칙은 T-Var이고, 그 측면 조건은 빈 문맥의 $`0`번 항목이 $`A`라는 것이다. 빈 문맥에는 항목이 없으므로 조회 결과가 없고 측면 조건은 성립하지 않는다. $`\square`

변수 $`\#0`도 비어 있지 않은 문맥에서는 타입을 가진다. 예 9.1의 전제처럼 $`[\mathsf{bool}]`에서는 타입이 $`\mathsf{bool}`이다. 항에 타입이 있는지는 문맥에 달려 있다. 항이 빈 문맥에서 타입을 가지려면 *닫힌* 항, 즉 모든 변수가 묶인 항이어야 한다.

# 역전
%%%
tag := "ch09-s3"
%%%

보조정리 9.1의 증명은 항의 모양이 모든 유도의 마지막 규칙을 결정한다는 사실을 이용했다. 항의 생성자는 각각 정확히 한 규칙의 결론에 나온다. 변수는 T-Var로만, 람다 추상은 T-Abs로만, 적용은 T-App으로만 타입을 얻는다. 따라서 각 규칙을 거꾸로 읽으면 *역전* 보조정리가 하나씩 생긴다. 그 가운데 적용에 대한 것이 가장 쓸모 있는데, T-App의 전제가 결론에 없는 타입을 언급하기 때문이다.

*보조정리 9.2 (적용의 역전).* $`\Gamma\vdash t_1\,t_2:B`이면 $`\Gamma\vdash t_1:A\to B`이고 $`\Gamma\vdash t_2:A`인 타입 $`A`가 있다.

*증명.* 주어진 유도를 역전한다. 항이 적용이므로 마지막 규칙은 T-App이다. 그 규칙은 어떤 타입 $`A`로 적용되었고, 두 전제가 바로 필요한 유도다. $`\square`

결론은 존재 진술이다. 타입 $`A`는 판단에 나타난 $`\Gamma`, $`t_1\,t_2`, $`B`로 정해지지 않는다. 그것은 유도에서 꺼낸 증인, 곧 함수 타입의 정의역이다. 11장은 보조정리 9.2와 다른 규칙에 대한 비슷한 사실을 이용해 축약 한 걸음이 타입을 보존함을 보이고, 10장은 유도를 다른 문맥으로 옮기는 데 규칙 자체를 쓴다.

# 연습문제
%%%
tag := "ch09-s4"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 증명으로 바꾸고 선언 머리는 그대로 둔다.

*9.1.* 예 9.1의 유도를 Lean 증명 항으로 쓰라.

```lean -keep
theorem boolId :
    HasType [] (.lam .bool (.var 0)) (.arr .bool .bool) := by
  sorry
```

*9.2.* 보조정리 9.1을 증명하라. 가능한 유일한 마지막 규칙의 조회 등식을 검사하자.

```lean -keep
theorem emptyVar {A} : ¬ HasType [] (.var 0) A := by
  sorry
```

*9.3.* 보조정리 9.2를 증명하라. 적용의 타입이 $`B`라는 증거에서 숨겨진 인자 타입과 두 전제를 꺼내자.

```lean -keep
theorem app_inv (h : HasType Γ (.app f a) B) :
    ∃ A, HasType Γ f (.arr A B) ∧ HasType Γ a A := by
  sorry
```

:::disclosure
힌트

존재 진술에는 타입을 넣는다. 논리곱에는 함수의 유도와 인자의 유도를 차례로 넣는다.
:::

*9.4.* 예 9.2에서 $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}`의 타입을 유도할 때 T-App의 두 전제는 무엇인가? Lean으로 유도를 제시하라.

```lean -keep
theorem applyBoolId :
    HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool := by
  sorry
```

*9.5.* 연습문제 9.4의 유도에 보조정리 9.2를 적용하자. 어떤 타입 $`A`를 되찾는가?

# 해답과 더 읽을거리
%%%
tag := "ch09-s5"
number := false
%%%

*9.1.* 유도는 T-Var 위에 T-Abs를 쌓은 것이다. T-Var의 조회 등식은 계산으로 성립한다.

```lean
theorem boolId :
    HasType [] (.lam .bool (.var 0)) (.arr .bool .bool) :=
  .lam (.var rfl)
```

*9.2.* `cases h` 뒤에는 생성자 `var`만 남고, 그 전제는 조회 `[][0]? = some A`이다. 조회는 `none`으로 계산되므로 등식에 `cases`를 쓰면 목표가 닫힌다.

```lean
theorem emptyVar {A} : ¬ HasType [] (.var 0) A := by
  intro h
  cases h with
  | var look => cases look
```

*9.3.* 역전하면 `app`만 남는다. 그 전제가 두 유도이고 인자 타입이 증인이다.

```lean
theorem app_inv (h : HasType Γ (.app f a) B) :
    ∃ A, HasType Γ f (.arr A B) ∧ HasType Γ a A := by
  cases h with
  | app hf ha => exact ⟨_, hf, ha⟩
```

*9.4.* 첫 전제는 빈 문맥에서 항등 함수의 화살표 타입 유도 `boolId`이다. 둘째 전제는 리터럴 $`\mathsf{true}`의 타입 $`\mathsf{bool}`을 주는 `HasType.lit`이다. 두 전제의 순서를 바꾸면 함수의 유도가 와야 할 자리에 리터럴의 유도가 오고, Lean은 그 항을 거부한다.

```lean
theorem applyBoolId :
    HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool :=
  .app boolId .lit
```

이름을 붙인 생성자로 같은 유도를 쓸 수도 있다.

```lean
example :
    HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool := by
  exact HasType.app boolId HasType.lit
```

*9.5.* 증인은 $`\mathsf{bool}`이다. 빈 문맥에서 함수에는 $`\mathsf{bool}\to\mathsf{bool}`의 유도가 있고, 인자에는 T-Lit에 의한 $`\mathsf{bool}`의 유도가 있다.

```lean
example :
    ∃ A, HasType [] (.lam .bool (.var 0)) (.arr A .bool) ∧
      HasType [] (.lit true) A :=
  app_inv applyBoolId

end STLC
```

*더 읽을거리 · Church와 Curry.* 이 장의 람다 추상은 Church의 정식화처럼 매개변수의 타입을 달고 있다. Mimram §4.1.2–4.1.4는 이 방식으로 문맥과 타입 규칙을 제시하고, Nederpelt와 Geuvers §2.4는 Church식 $`\lambda{\to}`의 유도 규칙을 유도 예와 함께 제시한다. Curry의 정식화에서는 람다 추상에 주석이 없어서 $`\lambda x.\,x` 같은 항이 여러 타입을 가진다. 주석이 있으면 타입이 있는 항은 주어진 문맥에서 타입을 정확히 하나 가진다. 12장은 이 관찰을 알고리즘으로 바꾼다.

*더 읽을거리 · 기본 성질.* Mimram §4.1.5는 타입 체계의 기본 성질을 나열한다. 쓰지 않는 항목을 문맥에 추가해도, 변수에 타입이 있는 항을 치환해도 타입이 보존된다. 이것이 10장의 주제다.

# 출처와 형식화
%%%
tag := "ch09-s6"
number := false
%%%

타입 규칙은 Mimram, *Program = Proof*(2026-12-03 편집본) §§4.1.2–4.1.4와 Nederpelt–Geuvers §2.4의 불 값이 있는 단순 타입 람다 계산의 규칙이며, 문맥이 목록이 되도록 de Bruijn 인덱스로 썼다. [Mimram, §4.1.2, 175쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=175) · [Mimram, §4.1.4, 176쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176) · [Nederpelt–Geuvers 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 9.1과 9.2.* Mimram §§4.1.2–4.1.4, Nederpelt–Geuvers §2.4, TAPL §9.2. Lean으로 검사됨.
* *예 9.1과 9.2.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 9.1과 9.4).
* *보조정리 9.1.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 9.2).
* *보조정리 9.2.* TAPL §9.3, 타입 관계의 역전. Lean으로 검사됨(연습문제 9.3).
