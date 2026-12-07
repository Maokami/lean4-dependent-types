-- English SHA-256: 827144a79fe7e0780a37e196fbc92a510e01625070ce4a115f91cc4f5f6f11c7
-- Terminology SHA-256: 72a7d044f39aee0409d86b6a2bf2e88fed07ef38551b205f5ce7a3c9df215bc8
import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "변수, 바인더, de Bruijn 인덱스" =>
%%%
tag := "ch08"
file := "chapter-08"
%%%

7장의 불 조건식에는 변수가 없다. 모든 항이 닫혀 있고, $`\mathsf{if}\ \mathsf{T}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T}` 같은 항은 고정된 불 값 하나의 부정을 계산할 뿐이다. 임의의 불 값을 부정하려면 함수 $`\lambda x{:}\mathsf{bool}.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`를 쓰고 그것을 인자에 적용해야 한다. 그러려면 새로운 형태가 셋 필요하다. 변수 $`x`, 본체 $`t`에서 $`x`를 묶는 람다 추상 $`\lambda x{:}A.\,t`, 그리고 적용 $`t_1\,t_2`이다.

함수를 적용한다는 것은 본체에서 묶인 변수 자리에 인자를 치환한다는 뜻이다. 이름 붙은 변수에서는 이 연산이 까다롭다. 첫째 인자를 돌려주는 함수 $`\lambda x.\lambda y.\,x`를 자유 변수 $`y`에 적용해 보자. $`x`를 글자 그대로 $`y`로 바꾸면 항등 함수 $`\lambda y.\,y`가 된다. 바깥의 무언가를 가리키던, 새로 넣은 $`y`가 안쪽 바인더에 *포획*된 것이다. 올바른 치환은 먼저 안쪽 바인더의 이름을 바꿔야 하고, 치환에 대한 증명은 새 이름을 고르는 방법까지 따져야 한다.

이 장에서는 이름을 아예 쓰지 않는다. 변수는 자연수, 즉 *de Bruijn 인덱스*로 쓰며, 이 수는 출현과 그것이 가리키는 바인더 사이에 있는 바인더의 개수다. 알파 동치인 항은 똑같은 항이 되고, 포획은 바인더의 이름을 바꾸는 대신 인덱스를 조정해서 피한다. 대가는 산술이다. 항이 바인더 아래로 들어가면 그 항의 자유 변수를 하나씩 밀어야 한다.

이 장을 마치면 불 값이 있는 단순 타입 람다 계산의 타입과 항, de Bruijn 항의 이름 변경과 동시 치환, 그리고 β 축약에 쓰는 인자 하나의 치환을 정의하게 된다. 항등 이름 변경이 모든 항을 그대로 둔다는 사실을 항에 대한 구조적 귀납법으로 증명하고, 바인더 아래의 치환이 포획을 일으키지 않음을 계산으로 확인한다.

# 타입과 항
%%%
tag := "ch08-s1"
%%%

*정의 8.1 (타입).* 타입은 문법 $`A,B ::= \mathsf{bool} \mid A\to B`로 주어진다. 화살표는 오른쪽으로 결합한다.

이 장의 계산에서 타입은 아무 역할도 하지 않는다. 단순 타입 람다 계산의 Church식 표현처럼 람다 추상마다 매개변수의 타입이 붙어 있기 때문에 등장할 뿐이다. 9장은 이 주석을 이용해 항에 타입을 부여한다.

*정의 8.2 (항).* 항은 다음 문법으로 주어진다.

$$`t ::= \#i \mid \mathsf{true} \mid \mathsf{false} \mid \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3 \mid \lambda{:}A.\,t \mid t_1\,t_2,`

여기서 $`i`는 자연수를 나타낸다. 람다 추상 $`\lambda{:}A.\,t`는 변수 하나를 묶고, 그 범위는 본체 $`t`이다. 람다 추상 $`k`개 안에 있는 출현 $`\#i`는 $`i<k`이면 바깥쪽으로 $`(i+1)`번째 람다 추상을 가리킨다. 이때 그 출현은 *묶여* 있다. $`i\geq k`이면 *자유*이고, 바깥 문맥에서 가장 최근 항목부터 센 $`i-k`번째 항목을 가리킨다.

변수의 인덱스는 이름이 아니다. 출현에서 그 바인더까지 바인더 단위로 잰 거리다. 그래서 같은 변수라도 깊이가 다르면 다른 인덱스를 받는다.

*예 8.1.* 항 $`\lambda x{:}\mathsf{bool}.\,\lambda y{:}\mathsf{bool}.\,x`는 $`\lambda{:}\mathsf{bool}.\,\lambda{:}\mathsf{bool}.\,\#1`로 쓴다. $`x`의 출현과 그 바인더 사이에 다른 바인더가 하나 있기 때문이다. 항등 함수 $`\lambda x{:}\mathsf{bool}.\,x`는 $`\lambda{:}\mathsf{bool}.\,\#0`이다. $`\lambda{:}\mathsf{bool}.\,\#0\,\#1`에서 출현 $`\#0`은 그 람다 추상에 묶여 있고 $`\#1`은 자유다. 이 출현은 람다 추상 바깥 문맥의 $`0`번 항목을 가리킨다.

이 표현은 각 출현이 어느 바인더를 가리키는지만 기록하므로, 알파 동치인 이름 붙은 항의 쌍은 언제나 같은 de Bruijn 표현을 가진다. 아래 Lean 타입이 대상 언어를 표현한다. `Tm.var i`는 변수 $`\#i`, `Tm.lit b`는 불 리터럴, `Tm.ite`는 7장의 조건식, `Tm.lam A b`는 주석 $`A`와 본체 $`b`를 가진 람다 추상, `Tm.app f a`는 적용이다.

```lean
namespace STLC

inductive Ty where
  | bool
  | arr (dom cod : Ty)
  deriving DecidableEq, Repr

inductive Tm where
  | var (i : Nat)
  | lit (b : Bool)
  | ite (c t e : Tm)
  | lam (A : Ty) (body : Tm)
  | app (f a : Tm)
  deriving DecidableEq, Repr
```

# 이름 변경
%%%
tag := "ch08-s2"
%%%

*이름 변경*(renaming)은 인덱스 위의 함수 $`\rho:\mathbb N\to\mathbb N`이다. 이것은 메타언어의 함수다. 이를 항에 적용하면 모든 자유 변수 $`\#i`가 $`\#\rho(i)`로 바뀌고 묶인 변수는 그대로 남아야 한다. 그런데 람다 추상 안에서 인덱스 $`0`은 그 람다 추상의 묶인 변수이고, 인덱스 $`i+1`은 바깥에서 인덱스 $`i`가 가리키던 것을 가리킨다. 따라서 이름 변경은 바인더를 지날 때마다 조정되어야 한다.

*정의 8.3 (이름 변경 올리기).* 이름 변경 $`\rho`에 대해 이름 변경 $`{\Uparrow}\rho`를 다음과 같이 정의한다.

$$`({\Uparrow}\rho)(0)=0,\qquad({\Uparrow}\rho)(i+1)=\rho(i)+1.`

인덱스 $`0`은 새 바인더의 것이므로 유지한다. 바깥 변수는 먼저 바인더 바깥으로 되돌리고, 이름을 바꾼 다음, 다시 바인더 안으로 옮긴다.

*정의 8.4 (항의 이름 변경).* 항 $`t\langle\rho\rangle`는 $`t`에 대한 구조적 재귀로 정의한다.

$$`\begin{aligned}
\#i\langle\rho\rangle&=\#\rho(i)\\
b\langle\rho\rangle&=b\quad(b\in\{\mathsf{true},\mathsf{false}\})\\
(\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3)\langle\rho\rangle&=\mathsf{if}\ t_1\langle\rho\rangle\ \mathsf{then}\ t_2\langle\rho\rangle\ \mathsf{else}\ t_3\langle\rho\rangle\\
(\lambda{:}A.\,t)\langle\rho\rangle&=\lambda{:}A.\,t\langle{\Uparrow}\rho\rangle\\
(t_1\,t_2)\langle\rho\rangle&=t_1\langle\rho\rangle\,t_2\langle\rho\rangle.
\end{aligned}`

가장 중요한 이름 변경은 후속자 함수다. 항 $`t\langle\mathsf{succ}\rangle`를 $`t`의 *이동*(shift)이라고 하며, 이는 $`t`의 모든 자유 변수에 1을 더한다. 맨 앞에 항목이 하나 더 있는 문맥, 예를 들어 바인더 하나 더 아래로 항을 옮길 때 그 항을 이동해야 한다.

*예 8.2.* 항 $`\lambda{:}\mathsf{bool}.\,\#0\,\#1`을 이동해 보자. 람다 추상 아래에서 이름 변경은 $`{\Uparrow}\mathsf{succ}`가 되고, 이는 $`0`을 $`0`으로, $`1`을 $`\mathsf{succ}(0)+1=2`로 보낸다. 결과는 $`\lambda{:}\mathsf{bool}.\,\#0\,\#2`이다. 묶인 출현은 인덱스를 유지하고, 자유 출현은 이제 람다 추상 바깥 문맥의 $`1`번 항목을 가리킨다. 이것은 앞에 새 항목이 추가된 뒤의 옛 $`0`번 항목이다.

*보조정리 8.1 (항등 이름 변경).* 모든 항 $`t`에 대해 $`t\langle\mathrm{id}\rangle=t`이다.

*증명.* 먼저 $`{\Uparrow}\mathrm{id}=\mathrm{id}`이다. 두 함수 모두 $`0`을 $`0`으로, $`i+1`을 $`i+1`로 보낸다. 이제 $`t`에 대한 구조적 귀납법을 쓴다. 변수는 $`\#\mathrm{id}(i)=\#i`가 되고 리터럴은 바뀌지 않는다. 조건식과 적용은 직접 부분 항에 대한 귀납가정에서 결과가 나온다. 람다 추상에서는 $`(\lambda{:}A.\,t)\langle\mathrm{id}\rangle=\lambda{:}A.\,t\langle{\Uparrow}\mathrm{id}\rangle=\lambda{:}A.\,t\langle\mathrm{id}\rangle`이고, 본체 $`t`에 대한 귀납가정이 이 경우를 끝낸다. $`\square`

귀납 성질이 중요한 곳은 람다 추상 경우다. 본체에 대한 귀납가정은 $`\mathrm{id}`에 대한 것인데, 정의는 $`{\Uparrow}\mathrm{id}`를 적용한다. 함수 사이의 등식 $`{\Uparrow}\mathrm{id}=\mathrm{id}`가 둘을 잇는다.

# 치환
%%%
tag := "ch08-s3"
%%%

*치환*은 모든 인덱스에 항을 하나씩 대응시키는 함수 $`\sigma:\mathbb N\to\mathrm{Tm}`이다. 이를 항에 적용하면 모든 자유 변수 $`\#i`가 한꺼번에 $`\sigma(i)`로 바뀐다. 이 *동시 치환*은 $`\sigma(i)=\#\rho(i)`인 특수한 경우로 이름 변경을 포함하고, 곧 보듯이 한 변수에 한 항을 넣는 치환도 포함한다. 이름 변경처럼 치환도 바인더를 지날 때 조정해야 한다.

*정의 8.5 (치환 올리기).* 치환 $`\sigma`에 대해 치환 $`{\Uparrow}\sigma`를 다음과 같이 정의한다.

$$`({\Uparrow}\sigma)(0)=\#0,\qquad({\Uparrow}\sigma)(i+1)=\sigma(i)\langle\mathsf{succ}\rangle.`

새 바인더의 변수는 유지한다. 바깥 변수 $`i+1`은 $`\sigma`가 $`i`에 대응시킨 항으로 바뀐다. 그 항은 바인더 바깥 문맥을 위한 것이었으므로 통째로 이동한다.

*정의 8.6 (치환).* 항 $`t[\sigma]`는 정의 8.4처럼 $`t`에 대한 구조적 재귀로 정의하며, 다음 두 절이 있다.

$$`\#i[\sigma]=\sigma(i),\qquad(\lambda{:}A.\,t)[\sigma]=\lambda{:}A.\,t[{\Uparrow}\sigma],`

나머지 생성자는 성분별로 처리한다.

*정의 8.7 (인자 하나의 치환).* 항 $`a`에 대해 치환 $`\sigma_a`를 $`\sigma_a(0)=a`, $`\sigma_a(i+1)=\#i`로 정의한다. Lean에서는 `plug a`이다.

치환 $`\sigma_a`는 함수 $`\lambda{:}A.\,b`를 $`a`에 적용할 때 쓰인다. 본체 $`b`는 적용 항보다 항목이 하나, 즉 인덱스 $`0`이 더 많은 문맥에 있다. 이 치환은 인덱스 $`0`에 $`a`를 넣고, 인덱스 $`0`을 차지하던 바인더가 사라지므로 $`b`의 다른 자유 변수를 모두 하나씩 내린다. 11장의 β 축약은 $`(\lambda{:}A.\,b)\,a`를 $`b[\sigma_a]`로 보낸다.

*예 8.3 (포획 없음).* 이름 붙은 표기로 $`\lambda x.\lambda y.\,x`를 자유 변수에 적용해 보자. de Bruijn 표기로 안쪽 함수는 $`\lambda{:}\mathsf{bool}.\,\#1`이고, 그 바깥 변수, 즉 안쪽 람다 추상 바깥의 인덱스 $`0`에 자유 변수 $`\#0`을 치환한다.

$$`(\lambda{:}\mathsf{bool}.\,\#1)[\sigma_{\#0}]=\lambda{:}\mathsf{bool}.\,\#1[{\Uparrow}\sigma_{\#0}]=\lambda{:}\mathsf{bool}.\,\#0\langle\mathsf{succ}\rangle=\lambda{:}\mathsf{bool}.\,\#1.`

바인더 아래에서 새로 넣은 $`\#0`이 $`\#1`로 이동했으므로 여전히 바깥을 가리킨다. 이동 없이 $`\#0`을 치환했다면 결과는 항등 함수 $`\lambda{:}\mathsf{bool}.\,\#0`이 되었을 것이다. 이것이 바로 앞에서 본 포획이며, 이제는 틀린 인덱스로 드러난다.

*예 8.4.* 닫힌 항을 바인더 아래에 치환해도 묶인 변수에는 아무 변화가 없다. $`({\Uparrow}\sigma_{\mathsf{true}})(0)=\#0`이므로 $`(\lambda{:}\mathsf{bool}.\,\#0)[\sigma_{\mathsf{true}}]=\lambda{:}\mathsf{bool}.\,\#0`이다.

이름 변경, 치환, `plug`의 Lean 정의는 정의 8.3–8.7을 절마다 그대로 따른다. 두 올리기 연산이 연습문제 8.1과 8.2이므로, 이 정의들은 해답에서 두 연산 다음에 나온다. 9장은 이 장의 인덱스로 문맥에서 타입을 조회하고, 10장은 이름 변경과 치환이 타입을 보존함을 증명한다.

# 연습문제
%%%
tag := "ch08-s4"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 정의나 증명으로 바꾸고 선언 머리는 그대로 둔다. 연습문제 8.1–8.5는 뒤의 진술이 앞에서 정의한 함수를 언급하므로 한 블록에 함께 있다. 블록 안의 `rename`, `subst`, `plug` 정의는 고정되어 있다.

*8.1.* 정의 8.3을 따라 `liftRen`을 정의하라. 인덱스 $`0`은 새 바인더의 것이다.

*8.2.* 정의 8.5를 따라 `liftSub`를 정의하라. 바깥에서 가져온 항 전체에 `rename Nat.succ`를 적용한다.

*8.3.* 보조정리 8.1을 항에 대한 구조적 귀납법으로 증명하라.

:::disclosure
힌트

먼저 함수 외연성으로 `liftRen id = id`를 증명하자. 이 등식이 있으면 람다 추상 경우에서 귀납가정을 쓸 수 있다.
:::

*8.4.* 예 8.3을 계산으로 확인하라. 자유 변수 $`\#0`을 $`\lambda{:}\mathsf{bool}.\,\#1`에 치환하면 $`\lambda{:}\mathsf{bool}.\,\#1`이 된다.

*8.5.* 이동 `rename Nat.succ`는 람다 추상 본체의 인덱스 $`0`과 $`1`을 각각 어디로 보내는가? 예 8.2처럼 답을 등식으로 쓰고 증명하라.

```lean -keep
def liftRen (ρ : Nat → Nat) : Nat → Nat := by
  sorry

def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .lit b => .lit b
  | .ite c t e =>
    .ite (rename ρ c) (rename ρ t) (rename ρ e)
  | .lam A b => .lam A (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)

def liftSub (σ : Nat → Tm) : Nat → Tm := by
  sorry

def subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .lit b => .lit b
  | .ite c t e =>
    .ite (subst σ c) (subst σ t) (subst σ e)
  | .lam A b => .lam A (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)

def plug (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => .var i

theorem rename_id (t : Tm) : rename id t = t := by
  sorry

theorem free_stays_free :
    subst (plug (.var 0)) (.lam .bool (.var 1))
      = .lam .bool (.var 1) := by
  sorry

theorem renameAcrossBinder :
    rename Nat.succ (.lam .bool (.app (.var 0) (.var 1)))
      = .lam .bool (.app (.var 0) (.var 2)) := by
  sorry
```

*8.6.* $`\sigma(0)=\#2`인 치환 $`\sigma`가 있다고 하자. $`(\lambda{:}\mathsf{bool}.\,\#1)[\sigma]`의 본체는 무엇인가?

# 해답과 더 읽을거리
%%%
tag := "ch08-s5"
number := false
%%%

*8.1.* 첫 절은 새 바인더의 변수를 유지한다. 둘째 절은 바깥 변수를 바인더 바깥으로 되돌려 이름을 바꾼 뒤 다시 안으로 옮긴다.

```lean
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1
```

이제 정의 8.3의 두 등식이 계산으로 성립한다.

```lean
example (ρ : Nat → Nat) : liftRen ρ 0 = 0 := rfl

example (ρ : Nat → Nat) (i : Nat) :
    liftRen ρ (i+1) = ρ i + 1 := rfl
```

`liftRen`이 정의되었으니 이름 변경은 정의 8.4 그대로다.

```lean
def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .lit b => .lit b
  | .ite c t e =>
    .ite (rename ρ c) (rename ρ t) (rename ρ e)
  | .lam A b => .lam A (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)
```

*8.2.* 새 바인더의 변수는 유지한다. 바깥 변수에 대응하는 항은 통째로 이동한다.

```lean
def liftSub (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i+1 => rename Nat.succ (σ i)
```

치환은 정의 8.6이고, `plug a`는 정의 8.7의 치환 $`\sigma_a`이다.

```lean
def subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .lit b => .lit b
  | .ite c t e =>
    .ite (subst σ c) (subst σ t) (subst σ e)
  | .lam A b => .lam A (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)

def plug (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => .var i
```

*8.3.* 등식 `liftRen id = id`는 인덱스에 대한 경우 나누기로 증명한다. 그다음 `t`에 대한 귀납법이 `rename`을 펼치고 귀납가정으로 다시 써서 모든 경우를 닫는다.

```lean
theorem rename_id (t : Tm) : rename id t = t := by
  have lift : liftRen id = id := by
    funext i; cases i <;> rfl
  induction t <;> simp_all [rename]
```

*8.4.* 양변이 같은 항으로 계산된다.

```lean
theorem free_stays_free :
    subst (plug (.var 0)) (.lam .bool (.var 1))
      = .lam .bool (.var 1) := rfl
```

§8.3의 다른 계산도 같은 방법으로 확인할 수 있다. 예 8.4는 계산으로 성립한다. 예 8.3에 대해서는 `decide`가 항의 결정 가능한 등식을 이용해, 결과가 이동 없이 치환했을 때 나왔을 항등 함수 $`\lambda{:}\mathsf{bool}.\,\#0`이 아님을 확인한다. 마지막 확인은 예 8.2에서처럼 이동이 묶인 변수를 바꾸지 않음을 보여 준다.

```lean
example :
    subst (plug (.lit true)) (.lam .bool (.var 0))
      = .lam .bool (.var 0) := rfl

example :
    subst (plug (.var 0)) (.lam .bool (.var 1))
      ≠ .lam .bool (.var 0) := by decide

example :
    rename Nat.succ (.lam .bool (.var 0))
      = .lam .bool (.var 0) := rfl
```

*8.5.* 인덱스 $`0`은 람다 추상이 묶은 변수이므로 $`0`으로 남는다. 인덱스 $`1`은 바깥 문맥의 $`0`번 항목을 가리킨다. 이동이 바깥에서 그것을 $`1`로 옮기고 바인더를 지나며 하나가 더해져 $`2`가 된다.

```lean
theorem renameAcrossBinder :
    rename Nat.succ (.lam .bool (.app (.var 0) (.var 1)))
      = .lam .bool (.app (.var 0) (.var 2)) :=
  rfl
```

*8.6.* 본체는 $`\#3`이다. 바인더 아래의 인덱스 $`1`은 바깥의 인덱스 $`0`에 해당하고, $`\sigma`는 이를 $`\#2`로 보낸다. 올리기가 이 항을 하나 이동해 $`\#3`이 된다. 새 바인더 자신의 $`\#0`은 `liftSub`의 첫 절이 유지한다. 치환 `plug (.var 2)`가 그런 $`\sigma`의 하나이며, 이것으로 계산하면 답이 확인된다.

```lean
example :
    subst (plug (.var 2)) (.lam .bool (.var 1))
      = .lam .bool (.var 3) := rfl

end STLC
```

*더 읽을거리 · 이름, 인덱스, 레벨.* Mimram §3.6.2는 구문 트리를 그리고 출현에서 바인더까지 올라가며 건너뛰는 람다 추상의 수를 세어 de Bruijn 인덱스를 도입한다. TAPL 6장은 기준값(cutoff)을 받는 이동 함수와 한 변수의 치환으로 같은 표현을 전개한다. 이 장은 그 대신 이름 변경과 동시 치환을 쓰고, 기준값이 하던 일을 올리기 연산이 맡는다. Nederpelt와 Geuvers §§1.4–1.6은 이름 붙은 항에 대해 자유 변수, 알파 변환, 치환을 정의한다. 그 정의를 정의 8.3–8.7과 비교하면 새 이름에 대한 측면 조건이 어디로 갔는지 보인다. 바로 $`{\Uparrow}\sigma` 안의 이동이다.

*더 읽을거리 · 합성.* 이름 변경과 치환은 합성된다. 예를 들어 이름 변경 뒤의 치환은 치환 $`\sigma\circ\rho`이고, 연이은 두 치환은 치환 하나가 된다. 정규화 증명이 닫는 치환과 β 축약의 치환을 결합하므로 13장에서 이 법칙들을 Lean으로 증명한다.

# 출처와 형식화
%%%
tag := "ch08-s6"
number := false
%%%

항은 Mimram, *Program = Proof*(2026-12-03 편집본) §4.1과 TAPL 9장의 Church식 단순 타입 람다 계산에 불 값을 더한 것이며, Mimram §3.6.2와 TAPL §§6.1–6.2처럼 de Bruijn 인덱스로 썼다. [Mimram, §3.1.4, 120쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=120) · [Mimram, §3.6.2, 157쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=157) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) · [Nederpelt–Geuvers 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *정의 8.1과 8.2.* Mimram §3.6.2와 §4.1, TAPL §6.1. Lean으로 검사됨.
* *정의 8.3–8.7.* 동시 치환의 방식으로 이 책에서 정식화했다. 이름 없는 항의 이동과 치환은 TAPL §6.2와, 이름 붙은 항의 치환은 Mimram §3.1.4와 비교하라. Lean으로 검사됨(연습문제 8.1과 8.2).
* *예 8.2–8.4.* 이 책에서 정식화했다. Lean으로 검사됨: 예 8.2는 연습문제 8.5에서, 예 8.3은 연습문제 8.4에서, 예 8.4는 연습문제 8.4 해답의 계산에서.
* *보조정리 8.1.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 8.3).
* *이름 붙은 항.* 자유 변수, 알파 변환, 치환은 Nederpelt–Geuvers §§1.4–1.6.
