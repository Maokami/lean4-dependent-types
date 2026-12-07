-- English SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
-- Terminology SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
import DTBook.Disclosure
import DTBook.Translations.Ch08
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "System F: 타입에 대한 추상화" =>
%%%
tag := "ch14"
file := "chapter-14"
%%%

8–13장의 단순 타입 람다 계산에서는 람다 추상마다 매개변수의 타입을 적는다. 불 값의 항등 함수는 타입이 $`\mathsf{bool}\to\mathsf{bool}`인 $`\lambda{:}\mathsf{bool}.\,\#0`이다. 불 함수의 항등 함수는 타입이 $`(\mathsf{bool}\to\mathsf{bool})\to(\mathsf{bool}\to\mathsf{bool})`인 다른 항 $`\lambda{:}\mathsf{bool}\to\mathsf{bool}.\,\#0`이다. 두 본체는 같은데도, 이 언어로는 둘을 모두 인스턴스로 갖는 하나의 함수를 표현할 수 없다. 타입마다 따로 사본이 필요하다.

Girard와 Reynolds의 다형 람다 계산인 System F는 타입에 대한 추상화를 더한다. 항 $`\Lambda\alpha.\,\lambda x{:}\alpha.\,x`는 타입 $`\alpha`를 받아 $`\alpha` 위의 항등 함수를 돌려준다. 그 타입은 *전칭 타입* $`\forall\alpha.\,\alpha\to\alpha`이다. *타입 적용* $`t\,[A]`는 타입을 공급하고, 결과는 $`\alpha` 자리에 $`A`를 치환해 얻은 타입을 가진다. 그래서 $`(\Lambda\alpha.\,\lambda x{:}\alpha.\,x)\,[\mathsf{bool}]`의 타입은 $`\mathsf{bool}\to\mathsf{bool}`이다.

이제 타입 자체에 변수와 바인더가 생긴다. de Bruijn 인덱스로 쓰면 서로 독립된 두 종류의 인덱스가 있다. $`\forall`와 $`\Lambda`가 묶는 타입 변수와 $`\lambda`가 묶는 항 변수다. 타입 판단은 어떤 타입 변수가 범위 안에 있는지 기록해야 하고, 타입 인자는 범위 밖의 타입 변수를 언급해서는 안 된다. 8장의 이름 변경과 치환이 이번에는 타입 위에서 다시 등장한다.

이 장을 마치면 불 값이 있는 System F의 타입, 항, 타입 규칙을 Lean으로 정의하고, 다형 항등 함수의 타입 $`\forall\alpha.\,\alpha\to\alpha`를 유도하며, 그것을 $`\mathsf{bool}`과 $`\mathsf{bool}\to\mathsf{bool}`에서 인스턴스화하고, 묶이지 않은 타입 변수를 가진 타입 인자가 거부됨을 증명하게 된다.

# 변수가 있는 타입
%%%
tag := "ch14-s1"
%%%

*정의 14.1 (타입).* System F의 타입은 다음 문법으로 주어진다.

$$`A,B ::= \#i \mid \mathsf{bool} \mid A\to B \mid \forall.\,A,`

여기서 $`\#i`는 de Bruijn 인덱스가 $`i`인 타입 변수다. 타입 $`\forall.\,A`는 $`A`에서 타입 변수 하나를 묶는다. 이름 붙은 표기의 $`\forall\alpha.\,\alpha\to\alpha`는 $`\forall.\,\#0\to\#0`으로 쓴다.

타입 변수의 이름 변경과 치환은 8장에서 항 변수를 다룬 방식과 똑같다. $`\forall` 아래의 이름 변경은 정의 8.3의 올리기 $`{\Uparrow}\rho`를 쓰며, Lean 코드는 8장의 `STLC.liftRen`을 다시 쓴다. $`\forall` 아래의 치환은 인덱스 $`0`을 유지하고 치환할 타입을 이동한다.

*정의 14.2 (인스턴스화).* 타입 $`A`와 $`B`에 대해 타입 $`\mathrm{inst}(A,B)`는 $`B`에서 타입 변수 $`0`에 $`A`를 치환하고 나머지 자유 타입 변수를 모두 하나씩 내린 타입이다. 이것은 정의 8.7의 치환 $`\sigma_A`를 타입 위에서 쓴 것이다.

예를 들어 $`\mathrm{inst}(\mathsf{bool},\#0\to\#0)=\mathsf{bool}\to\mathsf{bool}`이다. $`\forall.\,B`가 다형 항의 타입일 때, $`\mathrm{inst}(A,B)`는 그 항을 $`A`에 적용한 결과의 타입이다.

*정의 14.3 (범위가 맞는 타입).* 타입 $`A`의 모든 자유 타입 변수의 인덱스가 $`n`보다 작으면 $`A`가 깊이 $`n`에서 *범위가 맞는다*고 하고 $`\mathrm{Scoped}_n(A)`로 쓴다. $`\forall` 아래에서는 깊이가 하나 늘어난다.

$$`\mathrm{Scoped}_n(\#i)\iff i<n,\qquad\mathrm{Scoped}_n(\forall.\,A)\iff\mathrm{Scoped}_{n+1}(A),`

$`\mathsf{bool}`은 언제나 범위가 맞고, 화살표는 양쪽이 범위가 맞을 때 범위가 맞는다.

깊이 $`n`은 범위 안의 타입 변수 개수다. 타입 추상화 $`n`개 안에서 쓴 타입은 타입 변수 $`\#0,\dots,\#(n-1)`만 언급할 수 있다. 이것이 타입의 정형 조건이다. 범위가 맞는 타입이 그 문맥의 *정형 타입*이다.

```lean
namespace SystemF

inductive Ty where
  | var (i : Nat)
  | bool
  | arr (a b : Ty)
  | all (body : Ty)
  deriving DecidableEq, Repr

def rename (ρ : Nat → Nat) : Ty → Ty
  | .var i => .var (ρ i)
  | .bool => .bool
  | .arr a b => .arr (rename ρ a) (rename ρ b)
  | .all b => .all (rename (STLC.liftRen ρ) b)

def subst (σ : Nat → Ty) : Ty → Ty
  | .var i => σ i
  | .bool => .bool
  | .arr a b => .arr (subst σ a) (subst σ b)
  | .all b =>
    .all (subst (fun | 0 => .var 0
                     | i+1 => rename Nat.succ (σ i)) b)

def inst (a b : Ty) := subst (fun | 0 => a | i+1 => .var i) b

def Scoped (n : Nat) : Ty → Prop
  | .var i => i < n
  | .bool => True
  | .arr a b => Scoped n a ∧ Scoped n b
  | .all b => Scoped (n+1) b
```

# 항과 타입 판단
%%%
tag := "ch14-s2"
%%%

*정의 14.4 (항).* 불 값이 있는 System F의 항은 다음 문법으로 주어진다.

$$`t ::= \#i \mid \mathsf{true} \mid \mathsf{false} \mid \lambda{:}A.\,t \mid t_1\,t_2 \mid \Lambda.\,t \mid t\,[A].`

*타입 추상화* $`\Lambda.\,t`는 $`t`에서 타입 변수 하나를 묶고, *타입 적용* $`t\,[A]`는 타입 인자를 공급한다. 항 변수 $`\#i`의 인덱스는 출현과 그 바인더 사이의 $`\lambda` 바인더만 센다. 타입 안의 타입 변수 인덱스는 $`\Lambda`와 $`\forall` 바인더만 센다. 두 종류의 인덱스는 서로 간섭하지 않는다. 이 장에서는 조건식을 뺐다.

*정의 14.5 (타입 판단).* 판단 $`n;\Gamma\vdash t:A`는 타입 변수 $`n`개의 범위와 항 변수의 문맥 $`\Gamma`에서 $`t`가 타입 $`A`를 가진다는 뜻이다. $`\Gamma`의 모든 타입을 이동해 얻은 문맥을 $`\Gamma{\uparrow}`로 쓴다. 규칙은 변수, 리터럴, 적용에 대해서는 $`n`을 그대로 둔 9장의 규칙이고, 여기에 다음 규칙이 더해진다.

$$`\frac{\mathrm{Scoped}_n(A)\quad n;A::\Gamma\vdash t:B}{n;\Gamma\vdash\lambda{:}A.\,t:A\to B}\ \textsf{T-Abs}\qquad\frac{n+1;\Gamma{\uparrow}\vdash t:B}{n;\Gamma\vdash\Lambda.\,t:\forall.\,B}\ \textsf{T-TAbs}`

$$`\frac{n;\Gamma\vdash t:\forall.\,B\quad\mathrm{Scoped}_n(A)}{n;\Gamma\vdash t\,[A]:\mathrm{inst}(A,B)}\ \textsf{T-TApp}`

규칙 T-TAbs와 T-TApp은 전칭 타입의 도입 규칙과 제거 규칙이다. T-TAbs는 새 타입 변수의 범위로 들어간다. 새 변수가 인덱스 $`0`을 받으므로, 바깥 타입 변수를 가리키던 $`\Gamma`의 타입은 모두 하나씩 이동해야 한다. 이것은 10장의 약화에 대응하는 타입 수준의 연산이다. T-TApp과 T-Abs는 둘 다 자신이 도입하는 타입이 현재 깊이에서 범위가 맞는지 검사한다.

```lean
inductive Tm where
  | var (i : Nat)
  | lit (b : Bool)
  | lam (a : Ty) (b : Tm)
  | app (f x : Tm)
  | tabs (b : Tm)
  | tapp (f : Tm) (a : Ty)

inductive Has : Nat → List Ty → Tm → Ty → Prop where
  | var : Γ[i]? = some A → Has n Γ (.var i) A
  | lit : Has n Γ (.lit b) .bool
  | lam : Scoped n A → Has n (A::Γ) b B →
      Has n Γ (.lam A b) (.arr A B)
  | app : Has n Γ f (.arr A B) → Has n Γ x A →
      Has n Γ (.app f x) B
  | tabs : Has (n+1) (Γ.map (rename Nat.succ)) b B →
      Has n Γ (.tabs b) (.all B)
  | tapp : Has n Γ f (.all B) → Scoped n A →
      Has n Γ (.tapp f A) (inst A B)
```

# 다형 항등 함수
%%%
tag := "ch14-s3"
%%%

*예 14.1 (다형 항등 함수).* 이름 붙은 표기로 다형 항등 함수는 $`\Lambda\alpha.\,\lambda x{:}\alpha.\,x`이다. de Bruijn 표기로는 $`\Lambda.\,\lambda{:}\#0.\,\#0`이다. 인덱스 $`0`이 두 번 나오는데 뜻이 다르다. 주석의 $`\#0`은 타입 변수이고 가장 가까운 $`\Lambda`인 $`\alpha`를 가리킨다. 본체의 $`\#0`은 항 변수이고 가장 가까운 $`\lambda`인 $`x`를 가리킨다.

```lean
def polyId := Tm.tabs (.lam (.var 0) (.var 0))
```

빈 범위와 빈 문맥에서의 유도는 다음과 같다. T-TAbs가 깊이 $`1`로 들어간다. 빈 문맥은 이동해도 바뀌지 않는다. T-Abs는 $`\mathrm{Scoped}_1(\#0)`, 곧 $`0<1`을 요구하고 문맥 $`[\#0]`에서 본체를 검사한다. T-Var가 거기서 인덱스 $`0`을 조회해 $`\#0`을 찾는다.

$$`\frac{\dfrac{0<1\qquad\dfrac{[\#0](0)=\#0}{1;[\#0]\vdash\#0:\#0}\ \textsf{T-Var}}{1;[]\vdash\lambda{:}\#0.\,\#0:\#0\to\#0}\ \textsf{T-Abs}}{0;[]\vdash\Lambda.\,\lambda{:}\#0.\,\#0:\forall.\,\#0\to\#0}\ \textsf{T-TAbs}`

*예 14.2 (특수화).* 다형 항등 함수를 $`\mathsf{bool}`에 적용하면 $`0;[]\vdash(\Lambda.\,\lambda{:}\#0.\,\#0)\,[\mathsf{bool}]:\mathsf{bool}\to\mathsf{bool}`이다. 규칙 T-TApp에는 예 14.1의 유도와, 자명하게 성립하는 $`\mathrm{Scoped}_0(\mathsf{bool})`이 필요하다. 결론의 타입은 $`\mathrm{inst}(\mathsf{bool},\#0\to\#0)`이고, 화살표 양쪽이 모두 $`\mathsf{bool}`로 바뀐다.

*명제 14.1 (묶이지 않은 타입 인자).* 어떤 타입 $`T`에 대해서도 $`0;[]\vdash(\Lambda.\,\lambda{:}\#0.\,\#0)\,[\#0]:T`의 유도는 없다.

*증명.* 항이 타입 적용이므로 마지막 규칙은 T-TApp이다. 그 둘째 전제는 $`\mathrm{Scoped}_0(\#0)`, 곧 $`0<0`이다. 이것은 거짓이다. $`\square`

인자 $`\#0`은 구문으로서는 올바른 타입 변수이지만, 깊이 $`0`에서는 범위 안에 타입 변수가 없다. 타입 변수의 범위와 항 변수의 범위는 따로 검사한다. 항 문맥에 항목을 더해도 소용이 없다. 항 변수는 타입 변수를 범위 안으로 가져오지 않기 때문이다.

# 연습문제
%%%
tag := "ch14-s4"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 증명으로 바꾸고 선언 머리는 그대로 둔다.

*14.1.* 예 14.1의 유도를 제시하라. 생성자 `tabs`는 타입 범위의 깊이를 하나 늘린다. `lam`의 전제 `Scoped`와 `var`의 조회를 따로 증명하자.

```lean -keep
theorem universal :
    Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) := by
  sorry
```

:::disclosure
힌트

항 변수를 추가하는 `lam`과 타입 변수를 추가하는 `tabs`에서 문맥이 어떻게 바뀌는지 비교하자.
:::

*14.2.* `tapp`의 두 전제를 채워 예 14.2의 유도를 제시하라.

```lean -keep
theorem specialized :
    Has 0 [] (.tapp polyId .bool) (.arr .bool .bool) := by
  sorry
```

*14.3.* 명제 14.1을 증명하라. 깊이 $`0`에서 $`\#0`에 대한 전제 `Scoped`가 어떤 산술 진술이 되는지 계산하자.

```lean -keep
theorem unbound {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T := by
  sorry
```

*14.4.* 다형 항등 함수를 $`\mathsf{bool}` 대신 $`\mathsf{bool}\to\mathsf{bool}`에서 인스턴스화하자. 결과 함수의 정의역과 공역은 무엇인가? 타입 판단을 증명하라.

```lean -keep
theorem arrowSpecialization :
    Has 0 [] (.tapp polyId (.arr .bool .bool))
      (.arr (.arr .bool .bool) (.arr .bool .bool)) := by
  sorry
```

*14.5.* 타입 인자 자리에 리터럴 $`\mathsf{true}`를 넣어 보자. `Tm.tapp`로 구문을 만드는 단계와 `Has.tapp`로 유도를 만드는 단계 중 어디에서 막히는가?

:::disclosure
힌트

`Tm.tapp`의 둘째 필드의 타입은 `Ty`이다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch14-s5"
number := false
%%%

*14.1.* 유도는 T-Var 위에 T-Abs, 그 위에 T-TAbs를 쌓은 것이다. 전제 `Scoped 1 (.var 0)`은 `0 < 1`로 펼쳐지고 `decide`가 증명한다. 조회는 계산으로 성립한다.

```lean
theorem universal :
    Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) :=
  .tabs (.lam (by change 0 < 1; decide) (.var rfl))
```

*14.2.* 첫 전제는 연습문제 14.1이다. 둘째 전제는 `True`인 `Scoped 0 .bool`이다. Lean은 결론을 검사하면서 `inst .bool (.arr (.var 0) (.var 0))`을 `.arr .bool .bool`로 계산한다.

```lean
theorem specialized :
    Has 0 [] (.tapp polyId .bool) (.arr .bool .bool) :=
  Has.tapp universal trivial
```

*14.3.* 역전하면 `tapp`만 남고, 그 전제 `Scoped 0 (.var 0)`은 `0 < 0`이다.

```lean
theorem unbound {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T := by
  intro h
  cases h with
  | tapp _ scope => exact Nat.not_lt_zero _ scope
```

*14.4.* 정의역과 공역이 모두 $`\mathsf{bool}\to\mathsf{bool}`이다. 전칭 타입 본체의 두 타입 변수 자리에 같은 화살표 타입이 들어간다. 타입 인자에 나오는 두 $`\mathsf{bool}`은 깊이 $`0`에서도 범위가 맞으므로, 전제 `Scoped`는 자명한 사실의 쌍이다.

```lean
theorem arrowSpecialization :
    Has 0 [] (.tapp polyId (.arr .bool .bool))
      (.arr (.arr .bool .bool) (.arr .bool .bool)) :=
  Has.tapp universal ⟨trivial, trivial⟩
```

이름을 붙인 생성자로 쓴 같은 증명은 다음과 같다.

```lean
example :
    Has 0 [] (.tapp polyId (.arr .bool .bool))
      (.arr (.arr .bool .bool) (.arr .bool .bool)) := by
  exact Has.tapp universal (And.intro True.intro True.intro)
```

*14.5.* 구문 단계에서 막힌다. 리터럴 $`\mathsf{true}`는 `Tm`이므로, `Ty`를 요구하는 `Tm.tapp`의 둘째 인자 자리에 들어가지 않는다. Lean은 `Has.tapp`의 전제를 검사하기 전에 항의 구성 자체를 거부한다. `Ty.var 0`처럼 타입 문법 안에서 표현할 수 있는 잘못된 타입 인자는 연습문제 14.3처럼 깊이 $`0`에서 타입 규칙이 거부한다. 다음 장은 타입에 의존하는 항을 서로 독립된 세 축 가운데 하나로 다룬다.

이 장의 세 가지 주요 사실은 다음과 같다.

```lean
example : Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) :=
  universal

example : Has 0 [] (.tapp polyId .bool) (.arr .bool .bool) :=
  specialized

example {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T :=
  unbound

end SystemF
```

*더 읽을거리 · System F.* TAPL 23장은 이름 붙은 변수로 System F를 제시하고, §23.3에서 T-TAbs와 T-TApp을 포함한 타입 규칙을 준다. Nederpelt와 Geuvers 3장은 같은 체계를 2차 타입 람다 계산 $`\lambda 2`로 §§3.1–3.5에서 제시하며, 첫 예가 다형 항등 함수다. Mimram 예 8.1.10.1은 의존 타입 이론에서 다형 항등 함수의 타입을 유도하는데, 거기서 타입 인자는 타입이 $`\mathsf{Type}`인 보통의 인자이고, 함수의 타입은 의존 곱 $`\Pi(A:\mathsf{Type}).\,\Pi(x:A).\,A`이다. 15장과 16장이 이 길을 따른다.

*더 읽을거리 · 정규화와 비술어성.* System F도 정규화되지만, 13장의 논리 관계는 곧바로 확장되지 않는다. 그 관계는 타입에 대한 재귀로 정의되는데, $`\forall.\,B`에 대한 절은 $`\forall.\,B` 자신보다 큰 타입을 포함한 모든 타입 $`A`에 대해 $`\mathrm{inst}(A,B)`를 언급해야 한다. 정의되는 타입 자신을 포함하는 모임 위를 도는 한정사를 *비술어적*(impredicative)이라고 한다. Girard의 증명은 타입을 인덱스로 하는 술어를 환원 가능성 후보로 바꾼다. TAPL 23장이 이 결과를 논의하고, Mimram §4.2는 단순 타입의 경우에 대해 환원 가능성 후보를 전개한다.

# 출처와 형식화
%%%
tag := "ch14-s6"
number := false
%%%

타입, 항, 타입 규칙은 TAPL §23.3의 System F와 Nederpelt–Geuvers §§3.1–3.5의 $`\lambda 2`를 불 값으로 제한하고, de Bruijn 인덱스와 타입 범위의 명시적 깊이로 쓴 것이다. [Mimram, §8.1.10, 377쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) · [Mimram, 예 8.1.10.1, 378쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=378) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) · [Nederpelt–Geuvers 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *정의 14.1–14.5.* TAPL §23.3, Nederpelt–Geuvers §§3.1–3.5. 깊이와 조건 $`\mathrm{Scoped}`는 de Bruijn 인덱스를 위해 이 책에서 정식화했다. Lean으로 검사됨.
* *예 14.1과 14.2.* TAPL §23.3과 Nederpelt–Geuvers §3.1의 다형 항등 함수. Mimram 예 8.1.10.1과 비교하라. Lean으로 검사됨(연습문제 14.1, 14.2, 14.4).
* *명제 14.1.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 14.3).
