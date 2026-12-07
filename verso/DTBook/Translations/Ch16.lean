-- English SHA-256: 57f58fc789a04d4dde19b05ec8167f17904aa472613de23fdbbfc515b3b88e68
-- Terminology SHA-256: dff69d23195c50b1855148507107bdd6356d04b8b4243b22edb0ddb8db65f3f5
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "문맥과 의존 곱" =>
%%%
tag := "ch16"
file := "chapter-16"
%%%

[15장](chapter-15/index.html)에서는 타입이 항에 의존하는 축 $`(\ast,\square)`에 이름을 붙였지만, 그것은 설정 안의 플래그일 뿐이었다. 이 축을 실제로 쓰려면 타입이 항을 담을 수 있어야 한다. 9–14장의 언어는 그렇지 못했다. 타입과 항이 서로 다른 문법이어서 타입은 타입 변수를 언급할 수 있어도 항 변수는 언급할 수 없었다. 이 장에서는 타입과 항을 한 문법으로 쓰고, 같은 변수가 둘 모두를 가리킨다.

타입에 변수가 들어가면 두 가지가 달라진다. 첫째, 문맥의 순서가 중요해진다. 문맥 $`X{:}\mathsf{U}_0,\ x{:}X`에서 $`x`의 타입은 $`X`를 언급하므로 $`X`를 먼저 선언해야 한다. 문맥은 각 타입이 그보다 앞선 가정들의 문맥에서 타입일 때에만 *적형*(well formed)이다. 둘째, 적용의 결과 타입을 계산해야 한다. $`f:\Pi x{:}A.\,B`이고 $`a:A`이면 $`f\,a:B[x:=a]`이다. 즉 인자를 공역에 대입한다. de Bruijn 인덱스를 쓰면 이 대입이 바인더 아래로 들어갈 때마다 $`a`의 자유 변수를 조정해야 한다.

이 장의 타입 판단에는 매개변수 $`R`가 있다. 한 타입을 다른 타입으로 바꿔도 되는 때를 정하는 관계다. [17장](chapter-17/index.html)에서 $`R`에 축약을 넣는다. 여기서는 $`R`를 구문적 등식으로 두므로, 변환 규칙은 타입을 그 자신으로만 바꿀 수 있다.

이 장을 마치면 의존하는 가정이 들어 있는 적형 문맥, $`\mathsf{U}_0` 위의 항등 함수의 타입과 그 항, 그리고 결과 타입이 자기 인자인 의존 적용을 유도할 수 있다. 또 바인더 아래에서 자유 변수를 대입할 때 어떤 인덱스가 나타나는지 계산한다.

# 항과 타입을 위한 하나의 문법
%%%
tag := "ch16-s1"
%%%

*정의 16.1 (식).* 코어 언어의 식은 다음과 같다.

$$`e ::= \#i \mid \mathsf{U}_i \mid c_k \mid \Pi\,e_1.\,e_2 \mid \lambda.\,e \mid e_1\,e_2`

여기서 $`i`와 $`k`는 자연수다. 변수 $`\#i`는 [8장](chapter-08/index.html)에서처럼 de Bruijn 인덱스다. 가장 안쪽 바인더를 $`0`으로 세어 $`i`번째로 둘러싼 바인더를 가리킨다. 우주 $`\mathsf{U}_i`는 원소가 타입인 타입이다. 레벨 $`i`는 [18장](chapter-18/index.html)에서 다룬다. 상수 $`c_k`는 *이름*이다. 등록된 이름은 $`c_0` 하나뿐이며, 본문이 $`\mathsf{U}_0`인 정의다. 이 이름을 펼치는 규칙은 17장에서 더한다.

곱 $`\Pi\,A.\,B`는 변수 하나를 바인딩한다. 공역 $`B`에서 인덱스 $`\#0`은 타입이 $`A`인 매개변수를 가리키고, 다른 인덱스는 모두 하나씩 밀린다. 이름 붙인 표기로 $`\Pi\,A.\,B`는 $`\Pi x{:}A.\,B`이다. 추상화 $`\lambda.\,b`도 $`b`에서 변수 하나를 바인딩하지만, [12장](chapter-12/index.html)의 추상화와 달리 타입 주석이 없다. 정의역은 이 항을 검사할 때 기대하는 타입에서 얻는다.

```lean
namespace Core

inductive E where
  | var (i : Nat)
  | univ (level : Nat)
  | name (key : Nat)
  | pi (dom cod : E)
  | lam (body : E)
  | app (f a : E)
  deriving DecidableEq, Repr
```

이 문법은 *객체언어*(object language)에 속한다. `E`의 원소는 구문 트리이고, `E` 위의 Lean 등식은 구문 트리를 비교한다. 아래의 판단들은 이 트리들에 관한 *메타언어*(metalanguage), 곧 Lean의 귀납 명제다.

# 이름 바꾸기와 치환
%%%
tag := "ch16-s2"
%%%

*정의 16.2 (이름 바꾸기).* 이름 바꾸기 $`\rho:\mathbb N\to\mathbb N`는 식의 자유 변수에 작용한다. 바인더 아래로 들어가면 인덱스 $`0`은 새로 바인딩된 변수를 가리키므로 그대로 두고, 나머지 인덱스 $`i+1`은 $`\rho(i)+1`로 보낸다.

```lean
def ren (ρ : Nat → Nat) : E → E
  | .var i => .var (ρ i)
  | .univ i => .univ i
  | .name k => .name k
  | .pi A B => .pi (ren ρ A) (ren (fun | 0 => 0 | i+1 => ρ i + 1) B)
  | .lam b => .lam (ren (fun | 0 => 0 | i+1 => ρ i + 1) b)
  | .app f a => .app (ren ρ f) (ren ρ a)
```

*정의 16.3 (치환).* 치환 $`\sigma:\mathbb N\to E`는 각 자유 변수 $`\#i`를 $`\sigma(i)`로 바꾼다. 바인더 아래에서는 치환을 *들어 올린* 것으로 바꾼다. 인덱스 $`0`은 그대로 두고, 인덱스 $`i+1`에 놓이는 식 $`\sigma(i)`는 바인더 하나 아래에 놓이게 되므로 하나 올린다. 인스턴스화 $`B[a]`는 $`\#0`에 $`a`를 대입하고 다른 자유 인덱스를 모두 하나씩 내린다. 바인더를 없앨 때 쓰는 치환이다.

```lean
def lift (σ : Nat → E) : Nat → E
  | 0 => .var 0
  | i+1 => ren Nat.succ (σ i)

def sub (σ : Nat → E) : E → E
  | .var i => σ i
  | .name k => .name k
  | .univ i => .univ i
  | .pi A B => .pi (sub σ A) (sub (lift σ) B)
  | .lam b => .lam (sub (lift σ) b)
  | .app f a => .app (sub σ f) (sub σ a)

def instantiate (B a : E) := sub (fun | 0 => a | i+1 => .var i) B
```

`sub`에서 곱의 정의역은 $`\sigma`로, 공역은 `lift σ`로 치환한다. 바인더 아래에 있는 것은 공역뿐이다.

*예 16.1.* $`B=\Pi\,\mathsf{U}_0.\,\#1`이라 하자. 안쪽 곱 안에서 $`\#0`은 안쪽 매개변수이므로, $`\#1`은 그것을 건너 $`B[a]`가 대체하는 변수를 가리킨다. $`\mathsf{U}_0`처럼 닫힌 인자에는 올리기가 아무 영향을 주지 않으므로 $`B[\mathsf{U}_0]=\Pi\,\mathsf{U}_0.\,\mathsf{U}_0`이다. 자유 변수가 있는 인자에서는 올리기가 중요하다. 연습문제 16.5와 16.6에서 그런 경우 두 가지를 계산한다.

```lean
example : instantiate (.pi (.univ 0) (.var 1)) (.univ 0) = .pi (.univ 0) (.univ 0) := rfl
```

# 문맥과 의존 곱
%%%
tag := "ch16-s3"
%%%

*정의 16.4 (문맥과 조회).* 문맥은 가장 최근 가정이 머리에 오는 식의 목록이며, $`\#0`은 머리를 가리킨다. 위치 $`i`에 저장된 타입은 그보다 오래된 가정들의 문맥에서 쓴 것이다. 이를 전체 문맥에서 읽으려면 위치 $`i`에서 머리까지 가정 하나마다 한 칸씩, 모두 $`i+1`만큼 올린다. `lookup Γ i`는 올린 타입을 돌려주고, $`i`가 범위를 벗어나면 아무것도 돌려주지 않는다.

```lean
def lookup : List E → Nat → Option E
  | [], _ => none
  | A :: _, 0 => some (ren Nat.succ A)
  | _ :: Γ, i+1 => (lookup Γ i).map (ren Nat.succ)
```

예를 들어 목록 `[.var 0, .univ 0]`은 문맥 $`X{:}\mathsf{U}_0,\ x{:}\#0`을 머리부터 쓴 것이다. $`x`의 타입 $`\#0`은 문맥 $`X{:}\mathsf{U}_0`에서 쓴 것이고, 거기서는 $`X`를 가리킨다. 전체 문맥에서 $`X`는 $`\#1`이며, 실제로 `lookup`은 위치 $`0`에서 $`\#1`을 돌려준다.

*정의 16.5 (타입 판단).* $`R`를 식 위의 관계라 하자. 어떤 식 $`w`에 대해 $`R\,A\,w`이고 $`R\,B\,w`이면 $`A`와 $`B`가 $`R` 아래에서 *합류한다*(joinable)고 하고 $`A\Join_R B`로 쓴다. 판단 $`\Gamma\vdash_R t:A`는 다음 규칙으로 정의한다.

$$`\dfrac{\mathrm{lookup}\ \Gamma\ i=A}{\Gamma\vdash_R\#i:A}\;\textsf{var}\qquad\dfrac{}{\Gamma\vdash_R\mathsf{U}_i:\mathsf{U}_{i+1}}\;\textsf{sort}\qquad\dfrac{}{\Gamma\vdash_R c_0:\mathsf{U}_1}\;\textsf{alias}`

$$`\dfrac{\Gamma\vdash_R A:\mathsf{U}_i\qquad A::\Gamma\vdash_R B:\mathsf{U}_j}{\Gamma\vdash_R\Pi\,A.\,B:\mathsf{U}_{\max(i,j)}}\;\textsf{pi}\qquad\dfrac{\Gamma\vdash_R A:\mathsf{U}_i\qquad A::\Gamma\vdash_R b:B}{\Gamma\vdash_R\lambda.\,b:\Pi\,A.\,B}\;\textsf{lam}`

$$`\dfrac{\Gamma\vdash_R f:\Pi\,A.\,B\qquad\Gamma\vdash_R a:A}{\Gamma\vdash_R f\,a:B[a]}\;\textsf{app}\qquad\dfrac{\Gamma\vdash_R t:A\qquad A\Join_R B}{\Gamma\vdash_R t:B}\;\textsf{conv}`

```lean
-- R is a path from a type to a reduct. Chapter 17 supplies its rules.
abbrev Join (R : E → E → Prop) (a b : E) := ∃ w, R a w ∧ R b w

inductive Has (R : E → E → Prop) : List E → E → E → Prop where
  | var : lookup Γ i = some A → Has R Γ (.var i) A
  | sort : Has R Γ (.univ i) (.univ (i+1))
  | alias : Has R Γ (.name 0) (.univ 1)
  | pi : Has R Γ A (.univ i) → Has R (A :: Γ) B (.univ j) →
      Has R Γ (.pi A B) (.univ (max i j))
  | lam : Has R Γ A (.univ i) → Has R (A :: Γ) b B → Has R Γ (.lam b) (.pi A B)
  | app : Has R Γ f (.pi A B) → Has R Γ a A → Has R Γ (.app f a) (instantiate B a)
  | conv : Has R Γ t A → Join R A B → Has R Γ t B
```

규칙 `pi`와 `lam`은 의존 곱의 형성 규칙과 도입 규칙이고, `app`은 제거 규칙이다. `pi`와 `lam`의 둘째 전제는 확장된 문맥 $`A::\Gamma`에서의 판단이다. 공역이 매개변수를 언급할 수 있는 자리가 바로 여기다. `pi`의 전제는 $`A`와 $`B`를 어떤 레벨의 우주에든 놓을 수 있게 하므로, 15장의 뜻으로는 세 축이 모두 켜져 있다. 곱은 두 우주 가운데 큰 쪽에 놓인다. `app`에서는 공역 $`B`를 인자 $`a`로 인스턴스화하므로 결과 타입이 인자의 값에 의존할 수 있다.

규칙 `var`에는 문맥에 관한 전제가 없다. 문맥이 적형인지는 별도의 판단이다.

*정의 16.6 (적형 문맥).* 빈 문맥은 적형이다. $`\Gamma`가 적형이고 어떤 $`i`에 대해 $`\Gamma\vdash_R A:\mathsf{U}_i`이면 $`A::\Gamma`도 적형이다.

```lean
inductive WF (R : E → E → Prop) : List E → Prop where
  | nil : WF R []
  | cons : WF R Γ → Has R Γ A (.univ i) → WF R (A :: Γ)
```

$`R`가 Lean의 `Eq`이면 $`A\Join_{=}B`는 정확히 $`A=B`일 때 성립하므로, 아직 `conv`가 더하는 것은 없다.

*예 16.2.* $`[\,]\vdash_{=}\mathsf{U}_0:\mathsf{U}_1`과 $`[\,]\vdash_{=}c_0:\mathsf{U}_1`은 공리 `sort`와 `alias`로 유도한다.

```lean
example : Has Eq [] (.univ 0) (.univ 1) := .sort
example : Has Eq [] (.name 0) (.univ 1) := .alias
```

# 연습문제
%%%
tag := "ch16-s4"
number := false
%%%

연습문제는 아래 Lean 편집기에서 풀거나 이 장의 코드를 로컬에 복사해 푼다. `sorry`마다 완성할 증명이 하나씩 있다.

*16.1.* §16.3의 문맥 $`X{:}\mathsf{U}_0,\ x{:}X`가 적형임을 보여라. 두 번의 확장에 각각 어떤 우주 유도가 필요한가?

```lean -keep
theorem sampleCtx : WF Eq [.var 0, .univ 0] := by
  sorry
```

:::disclosure
힌트

가장 오래된 가정부터 문맥을 쌓는다. 첫 확장에는 어떤 $`i`에 대해 $`[\,]\vdash\mathsf{U}_0:\mathsf{U}_{i}`가 필요하다. 둘째 확장에는 $`[\mathsf{U}_0]\vdash\#0:\mathsf{U}_{i}`가 필요하다. `lookup [.univ 0] 0`을 계산해 보라.
:::

*16.2.* 타입에서 타입으로 가는 함수의 타입 $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0`를 유도하라. 정의역과 공역이 모두 $`\mathsf{U}_1`에 놓임을 보여라.

```lean -keep
theorem identityFamily : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := by
  sorry
```

:::disclosure
힌트

`pi`에 `sort`를 두 번 쓴다. 결론의 레벨은 $`\max(1,1)`이다.
:::

*16.3.* $`\mathsf{U}_0` 위의 항등 함수를 유도하라.

```lean -keep
theorem identityTerm : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := by
  sorry
```

:::disclosure
힌트

`lam`을 쓴다. 몸 $`\#0`은 확장된 문맥 $`[\mathsf{U}_0]`에서 위치 $`0`을 조회해 타입을 얻는다.
:::

*16.4.* 결과 타입이 자기 인자인 함수 $`f:\Pi\,A.\,\#0`를 생각하자. 어떤 관계 $`R`에 대해서든, 모든 $`a:A`에 대해 $`f\,a:a`임을 보여라.

```lean -keep
theorem dependentApp (f : Has R Γ fn (.pi A (.var 0))) (a : Has R Γ arg A) :
    Has R Γ (.app fn arg) arg := by
  sorry
```

:::disclosure
힌트

규칙 `app`의 결론 타입은 `instantiate (.var 0) arg`이다. 이것을 계산하라.
:::

*16.5.* $`\Pi\,\mathsf{U}_0.\,\#1`의 바깥 변수에 자유 변수 $`\#2`를 대입하라. 몸에는 어떤 인덱스가 나타나는가? 답을 증명하라.

```lean -keep
theorem captureBoundary : instantiate (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := by
  sorry
```

:::disclosure
힌트

`lookup`은 저장된 타입의 자유 변수를 현재 문맥에 맞게 올린다. `sub`도 치환을 들어 올릴 때 같은 일을 한다. 곱에 대한 `sub`의 두 재귀 호출 가운데 어느 쪽이 `lift σ`를 쓰는지 확인하라.
:::

*16.6.* 중첩된 바인더 아래로 자유 변수 $`\#4`를 대입하면 그 인덱스가 그대로인가? 답을 예측한 뒤 증명하라.

```lean -keep
theorem nestedIndex : instantiate (.pi (.univ 0) (.var 1)) (.var 4) = .pi (.univ 0) (.var 5) := by
  sorry
```

:::disclosure
힌트

계산은 연습문제 16.5와 같다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch16-s5"
number := false
%%%

*16.1.* 첫 확장에는 `sort`로 얻는 $`[\,]\vdash\mathsf{U}_0:\mathsf{U}_1`이 필요하다. 둘째 확장에는 `var`로 얻는 $`[\mathsf{U}_0]\vdash\#0:\mathsf{U}_0`이 필요하다. 저장된 타입 $`\mathsf{U}_0`은 닫힌 식이므로 올려도 바뀌지 않는다.

```lean
theorem sampleCtx : WF Eq [.var 0, .univ 0] :=
  .cons (.cons .nil .sort) (.var rfl)
```

*16.2.* `pi`의 두 전제는 모두 `sort`의 사례다.

```lean
theorem identityFamily : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := .pi .sort .sort
```

*16.3.* 정의역 $`\mathsf{U}_0`은 `sort`로 $`\mathsf{U}_1`에 놓이고, 몸 $`\#0`은 `var`로 $`[\mathsf{U}_0]`에서 타입 $`\mathsf{U}_0`을 갖는다.

```lean
theorem identityTerm : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := .lam .sort (.var rfl)
```

*16.4.* 규칙 `app`은 타입 `instantiate (.var 0) arg`를 주고, 이 인스턴스화는 `arg`로 계산된다. $`R`의 성질은 전혀 쓰지 않는다.

```lean
theorem dependentApp (f : Has R Γ fn (.pi A (.var 0))) (a : Has R Γ arg A) :
    Has R Γ (.app fn arg) arg := Has.app f a
```

*16.5.* 몸은 $`\#3`이다. 안쪽 바인더 아래에서는 치환을 들어 올리고, 들어 올린 치환은 $`\#2`를 $`\#3`으로 올린다. $`\#2`를 그대로 두면 원래 $`\#2`보다 한 칸 가까운 가정을 가리키게 된다. 안쪽 바인더가 문맥의 일부를 포획한 것이다.

```lean
theorem captureBoundary : instantiate (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := rfl
```

*16.6.* 그대로가 아니다. 안쪽 바인더가 새 인덱스 $`0`을 차지하므로, 바깥 변수 $`\#4`를 계속 가리키려면 공역에는 $`\#5`가 들어가야 한다.

```lean
theorem nestedIndex : instantiate (.pi (.univ 0) (.var 1)) (.var 4) = .pi (.univ 0) (.var 5) :=
  rfl
```

*이 장의 공개 진술.* 뒤의 장들은 이 장의 정의와 다음 진술에 기댄다.

```lean
example : WF Eq [.var 0,.univ 0] := sampleCtx
example (h : Has R Γ f (.pi A (.var 0))) (k : Has R Γ a A) : Has R Γ (.app f a) a := dependentApp h k
example : instantiate (.pi (.univ 0) (.var 1)) (.var 2) = .pi (.univ 0) (.var 3) := captureBoundary
example : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := identityFamily
example : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := identityTerm

end Core
```

*더 읽을거리 · 빠진 것.* 정의 16.5의 판단은 일부러 작게 만들었다. 규칙 `lam`은 곱 $`\Pi\,A.\,B` 자체가 타입인지 검사하지 않고, `conv`는 새 타입이 우주에 놓이는지 검사하지 않는다. Mimram의 체계는 규칙에 이런 전제를 두고(§8.1.10), 약화나 치환 같은 허용 규칙을 증명한다(§8.1.11). 우리에게는 필요 없다. [20장](chapter-20/index.html)의 건전성 정리는 이 판단의 유도를 돌려줄 뿐 그 메타이론에 관해서는 아무것도 주장하지 않는다.

*더 읽을거리 · 의존 곱과 논리.* 공역이 매개변수를 언급하지 않으면 $`\Pi\,A.\,B`는 함수 타입 $`A\to B`이다. 타입을 명제로 읽으면 의존 곱은 전칭 한정이다. Nederpelt와 Geuvers의 §5.2와 Mimram의 §8.1.10을 보라.

# 출처와 형식화
%%%
tag := "ch16-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, 2026-12-03 편집본. 자유 변수와 치환은 §8.1.2(373쪽), 문맥은 §8.1.3(373쪽), 문맥 규칙은 §8.1.6(375쪽), Π 타입의 규칙은 §8.1.10(377쪽). [§8.1.2](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=373) · [§8.1.6](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375) · [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)

Rob Nederpelt·Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §5.2(105쪽), $`\lambda P`의 유도 규칙. [도서 DOI](https://doi.org/10.1017/CBO9781139567725) · [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

Benjamin C. Pierce, _Types and Programming Languages_ (MIT Press, 2002), §30.5(462쪽), 의존 타입으로 나아가기. [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 16.1–16.3.* 자체 진술. de Bruijn 인덱스는 8장과 같다. Mimram §8.1.1–8.1.2와 비교하라.
* *정의 16.4–16.6.* 자체 진술. Mimram §8.1.6, §8.1.10, Nederpelt–Geuvers §5.2와 비교하라.
* *예 16.1–16.2.* Lean으로 검사됨.
* *연습문제 16.1–16.6.* Lean으로 검사됨 (`sampleCtx`, `identityFamily`, `identityTerm`, `dependentApp`, `captureBoundary`, `nestedIndex`).
