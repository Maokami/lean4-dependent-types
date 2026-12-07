-- English SHA-256: e1e8df5ee32069d381c43347702b1320c9d6edde8bd1f244470b25af79778ceb
-- Terminology SHA-256: 4cc8ffac2dcd660fe395669ed6f4ad9fd77bcb1b544a9921c95bcaca075483bb
import DTBook.Disclosure
import DTBook.Translations.Ch09
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "약화와 치환" =>
%%%
tag := "ch10"
file := "chapter-10"
%%%

9장은 고정된 문맥에서 타입 유도를 쌓았다. 프로그램을 실행하면 항이 바뀌고, 그와 함께 부분 항의 타입을 매기는 문맥도 바뀐다. 함수 $`\lambda{:}A.\,b`를 인자 $`a`에 적용하면 β 축약이 그 적용을 $`b[\sigma_a]`, 즉 매개변수 자리에 $`a`를 치환한 본체로 바꾼다. 본체는 적용의 문맥 $`\Gamma`보다 항목이 하나 많은 문맥 $`A::\Gamma`에서 타입을 받았다. 인자는 $`\Gamma`에서 타입을 받았다. 결과가 여전히 적용의 타입을 가진다는 것을 알려면 다음 보조정리가 필요하다. $`A::\Gamma\vdash b:B`와 $`\Gamma\vdash a:A`로부터 $`\Gamma\vdash b[\sigma_a]:B`를 결론짓는 것이다.

$`b`의 유도에 대한 귀납법으로 곧장 증명하면 $`b` 안의 첫 람다 추상에서 막힌다. 그 바인더 아래에서 치환이 올려지고, 정의 8.5에 따라 올린 치환은 새로 넣는 항을 이동한다. 그래서 귀납 과정에서 이동한 항이 항목이 하나 더 많은 문맥에서도 같은 타입을 가진다는 사실이 필요하다. 이 사실이 *약화*(weakening)다. 그런데 약화를 귀납법으로 증명하려 해도 같은 장애물을 만난다. 바인더 아래에서 이동은 올린 이름 변경이 되고, 그것은 더 이상 이동이 아니다.

해결책은 더 일반적인 진술을 먼저 증명하는 것이다. 이동 대신 $`\Gamma`의 각 변수를 $`\Delta`에서 같은 타입을 가진 변수로 보내는 임의의 이름 변경을 다룬다. $`\sigma_a` 대신 $`\Gamma`의 각 변수를 $`\Delta`에서 같은 타입을 가진 항으로 보내는 임의의 치환을 다룬다. 두 조건 모두 올리기에 대해 보존되므로 귀납법이 통과한다.

이 장을 마치면 타입을 존중하는 이름 변경과 타입을 존중하는 치환이 타입을 보존한다는 사실을 타입 유도에 대한 귀납법으로 증명하게 된다. 약화와 β 축약의 타입 보존은 그 특수한 경우로 따라 나온다. 11장은 마지막 결과를 이용해 축약 한 걸음이 타입을 보존함을 증명한다.

# 타입을 존중하는 이름 변경
%%%
tag := "ch10-s1"
%%%

*정의 10.1 (타입을 존중하는 이름 변경).* 모든 인덱스 $`i`와 모든 타입 $`A`에 대해 $`\Gamma(i)=A`이면 $`\Delta(\rho(i))=A`일 때, 이름 변경 $`\rho`가 $`\Gamma`에서 $`\Delta`로 *타입을 존중한다*고 한다. Lean에서는 `RenOK Γ Δ ρ`이다.

이 조건은 $`\Gamma`에 있는 변수에 대해서만 말한다. $`\Gamma`의 길이를 넘는 인덱스는 어디로 가도 된다. 모든 타입 $`B`에 대해 $`(B::\Gamma)(i+1)=\Gamma(i)`이므로 후속자 함수는 $`\Gamma`에서 $`B::\Gamma`로 타입을 존중한다.

*예 10.1.* 문맥 $`[\mathsf{bool}]`에서 $`\#0:\mathsf{bool}`이다. 맨 앞에 $`\mathsf{bool}\to\mathsf{bool}`을 추가해 $`[\mathsf{bool}\to\mathsf{bool},\mathsf{bool}]`을 만들자. 원래 변수는 이제 $`\#1`이고 $`[\mathsf{bool}\to\mathsf{bool},\mathsf{bool}]\vdash\#1:\mathsf{bool}`이다. 새 문맥에서 항 $`\#0`의 타입은 $`\mathsf{bool}\to\mathsf{bool}`이므로, 인덱스를 그대로 두면 엉뚱한 항목을 읽게 된다.

```lean
namespace STLC

abbrev RenOK (Γ Δ : Ctx) (ρ : Nat → Nat) :=
  ∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A
```

*보조정리 10.1 (타입을 존중하는 이름 변경 올리기).* $`\rho`가 $`\Gamma`에서 $`\Delta`로 타입을 존중하면, $`{\Uparrow}\rho`는 $`B::\Gamma`에서 $`B::\Delta`로 타입을 존중한다.

*증명.* 인덱스에 대한 경우 나누기로 증명한다. 인덱스 $`0`은 $`0`으로 가고, 두 문맥 모두 그 자리에 $`B`가 있다. 인덱스 $`i+1`은 $`\rho(i)+1`로 가고, $`(B::\Delta)(\rho(i)+1)=\Delta(\rho(i))=\Gamma(i)=(B::\Gamma)(i+1)`이다. $`\square`

```lean
theorem liftRenOK (h : RenOK Γ Δ ρ) :
    RenOK (B :: Γ) (B :: Δ) (liftRen ρ) := by
  intro i A look
  cases i with
  | zero => exact look
  | succ i => exact h look
```

*정리 10.2 (이름 변경).* $`\Gamma\vdash t:A`이고 $`\rho`가 $`\Gamma`에서 $`\Delta`로 타입을 존중하면 $`\Delta\vdash t\langle\rho\rangle:A`이다.

*증명.* 모든 $`\Delta`와 $`\rho`에 대해 한꺼번에, $`\Gamma\vdash t:A`의 유도에 대한 귀납법으로 증명한다. T-Abs 경우에는 전제의 문맥과 이름 변경이 결론과 다르므로, 문맥 $`\Delta`와 이름 변경 $`\rho`는 귀납 성질에 포함된다.

*T-Var 경우.* 이때 $`t=\#i`이고 $`\Gamma(i)=A`이다. $`\rho`가 타입을 존중하므로 $`\Delta(\rho(i))=A`이고, T-Var가 $`\Delta\vdash\#\rho(i):A`를 준다.

*T-Lit 경우.* 리터럴은 이름 변경으로 바뀌지 않고 모든 문맥에서 타입 $`\mathsf{bool}`을 가진다.

*T-If와 T-App 경우.* 이름 변경은 성분별로 작용하고, 전제의 문맥은 결론과 같다. 같은 $`\Delta`와 $`\rho`로 귀납가정을 적용한 뒤 같은 규칙을 쓴다.

*T-Abs 경우.* 이때 $`t=\lambda{:}B.\,b`이고 전제는 $`B::\Gamma\vdash b:C`이다. 정의 8.4에 따라 $`t\langle\rho\rangle=\lambda{:}B.\,b\langle{\Uparrow}\rho\rangle`이다. 보조정리 10.1에 따르면 $`{\Uparrow}\rho`는 $`B::\Gamma`에서 $`B::\Delta`로 타입을 존중한다. 이 문맥과 이 이름 변경으로 전제에 대한 귀납가정을 적용하면 $`B::\Delta\vdash b\langle{\Uparrow}\rho\rangle:C`를 얻고, T-Abs로 결론을 낸다. $`\square`

*따름정리 10.3 (약화).* $`\Gamma\vdash t:A`이면 모든 타입 $`B`에 대해 $`B::\Gamma\vdash t\langle\mathsf{succ}\rangle:A`이다.

*증명.* 후속자 함수는 $`\Gamma`에서 $`B::\Gamma`로 타입을 존중한다. 정리 10.2를 적용한다. $`\square`

약화는 유도를 맨 앞에 항목이 하나 더 있는 문맥으로 옮긴다. 항을 바인더 아래로 가져갈 때 일어나는 일이 바로 이것이다. 항의 자유 변수가 계속 같은 항목을 가리키도록 항을 이동해야 한다.

# 타입을 존중하는 치환
%%%
tag := "ch10-s2"
%%%

*정의 10.2 (타입을 존중하는 치환).* 모든 인덱스 $`i`와 모든 타입 $`A`에 대해 $`\Gamma(i)=A`이면 $`\Delta\vdash\sigma(i):A`일 때, 치환 $`\sigma`가 $`\Gamma`에서 $`\Delta`로 *타입을 존중한다*고 한다. Lean에서는 `SubOK Γ Δ σ`이다.

```lean
abbrev SubOK (Γ Δ : Ctx) (σ : Nat → Tm) :=
  ∀ {i A}, Γ[i]? = some A → HasType Δ (σ i) A
```

이 조건은 각 항 $`\sigma(i)`에 대해 목적 문맥 $`\Delta`에서의 타입 유도를 요구한다. 타입을 존중하는 이름 변경은 T-Var에 의해 타입을 존중하는 치환을 준다.

*보조정리 10.4 (타입을 존중하는 치환 올리기).* $`\sigma`가 $`\Gamma`에서 $`\Delta`로 타입을 존중하면, $`{\Uparrow}\sigma`는 $`B::\Gamma`에서 $`B::\Delta`로 타입을 존중한다.

*증명.* 인덱스에 대한 경우 나누기로 증명한다. 인덱스 $`0`은 $`\#0`으로 가고, 이는 T-Var에 의해 $`B::\Delta`에서 타입 $`B`를 가진다. $`(B::\Gamma)(i+1)=\Gamma(i)=A`인 인덱스 $`i+1`은 $`\sigma(i)\langle\mathsf{succ}\rangle`로 간다. 가정에서 $`\Delta\vdash\sigma(i):A`이고, 약화(따름정리 10.3)가 $`B::\Delta\vdash\sigma(i)\langle\mathsf{succ}\rangle:A`를 준다. $`\square`

*정리 10.5 (치환).* $`\Gamma\vdash t:A`이고 $`\sigma`가 $`\Gamma`에서 $`\Delta`로 타입을 존중하면 $`\Delta\vdash t[\sigma]:A`이다.

*증명.* 정리 10.2와 똑같이, 모든 $`\Delta`와 $`\sigma`에 대해 $`\Gamma\vdash t:A`의 유도에 대한 귀납법으로 증명한다. T-Var 경우에는 $`\sigma`에 대한 가정이 곧바로 유도를 준다. T-Abs 경우에는 보조정리 10.4가 전제의 귀납가정에 넘길 올린 치환을 제공한다. $`\square`

*따름정리 10.6 (β 축약의 타입).* $`A::\Gamma\vdash b:B`이고 $`\Gamma\vdash a:A`이면 $`\Gamma\vdash b[\sigma_a]:B`이다.

*증명.* 치환 $`\sigma_a`는 $`A::\Gamma`에서 $`\Gamma`로 타입을 존중한다. 인덱스 $`0`은 $`A::\Gamma`에서 타입 $`A`를 가지며 $`a`로 가는데, 그 항은 $`\Gamma`에서 타입 $`A`를 가진다. 인덱스 $`i+1`은 타입 $`\Gamma(i)`를 가지며 $`\#i`로 가는데, T-Var에 의해 그 변수가 그 타입을 가진다. 정리 10.5를 적용한다. $`\square`

이 따름정리가 이 장 첫머리에서 요구한 보조정리다. 증명에서 일반적인 치환 정리는 한 번만 쓰이지만, $`b` 안의 람다 추상을 귀납법이 통과할 수 있게 하는 것은 바로 그 일반적인 형태다.

# 연습문제
%%%
tag := "ch10-s3"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 증명으로 바꾸고 선언 머리는 그대로 둔다.

*10.1.* 정리 10.2를 증명하라. 원래 조회를 목적 문맥의 조회로 보내는 가정 `RenOK`를 쓴다.

```lean -keep
theorem renames (t : HasType Γ e A) (h : RenOK Γ Δ ρ) :
    HasType Δ (rename ρ e) A := by
  sorry
```

:::disclosure
힌트

람다 추상 아래로 들어가면 출발 문맥과 목적 문맥 양쪽의 맨 앞에 같은 타입이 추가된다. 귀납에서 목적 문맥과 이름 변경을 일반화하고 귀납가정에 `liftRenOK h`를 넘긴다.
:::

*10.2.* 연습문제 10.1에서 따름정리 10.3을 이끌어 내라.

```lean -keep
theorem weaken (t : HasType Γ e A) :
    HasType (B :: Γ) (rename Nat.succ e) A := by
  sorry
```

*10.3.* 보조정리 10.4를 증명하라. 후속자 경우에 `weaken`을 적용한다.

```lean -keep
theorem liftSubOK (h : SubOK Γ Δ σ) :
    SubOK (B :: Γ) (B :: Δ) (liftSub σ) := by
  sorry
```

*10.4.* 정리 10.5를 증명하라.

```lean -keep
theorem substitutes (t : HasType Γ e A) (h : SubOK Γ Δ σ) :
    HasType Δ (subst σ e) A := by
  sorry
```

:::disclosure
힌트

연습문제 10.1처럼 목적 문맥과 치환을 일반화하고, 람다 추상 경우에 `liftSubOK h`를 넘긴다.
:::

*10.5.* 연습문제 10.4를 `plug a`에 특수화해 따름정리 10.6을 증명하라.

```lean -keep
theorem betaType (body : HasType (A :: Γ) b B)
    (arg : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := by
  sorry
```

*10.6.* 예 10.1에서 문맥 $`[\mathsf{bool}]` 앞에 함수 타입을 추가하면 원래 변수의 인덱스는 얼마인가? 그 변수에 대한 타입 판단을 증명하라.

```lean -keep
theorem weakenBool :
    HasType [.arr .bool .bool, .bool] (.var 1) .bool := by
  sorry
```

*10.7.* 따름정리 10.6처럼 $`\sigma_{\mathsf{true}}`로 문맥 $`[\mathsf{bool}]`의 변수 $`\#0`을 빈 문맥으로 옮겨 보자. 정의 10.2의 조건은 어떤 유도를 요구하는가?

# 해답과 더 읽을거리
%%%
tag := "ch10-s4"
number := false
%%%

*10.1.* 유도에 대한 귀납법에서 `Δ`와 `ρ`를 일반화한다. 람다 추상 경우에는 올린 이름 변경에 귀납가정을 적용하고, 그 가정으로 `liftRenOK h`를 준다.

```lean
theorem renames (t : HasType Γ e A) (h : RenOK Γ Δ ρ) :
    HasType Δ (rename ρ e) A := by
  induction t generalizing Δ ρ with
  | var g => exact .var (h g)
  | lit => exact .lit
  | ite _ _ _ ic it ie => exact .ite (ic h) (it h) (ie h)
  | lam _ ih => exact .lam (ih (liftRenOK h))
  | app _ _ ih ik => exact .app (ih h) (ik h)
```

*10.2.* `B :: Γ`의 인덱스 $`i+1` 조회는 `Γ`의 $`i` 조회이므로 후속자 함수는 타입을 존중한다.

```lean
theorem weaken (t : HasType Γ e A) :
    HasType (B :: Γ) (rename Nat.succ e) A :=
  renames t (by intro i T look; exact look)
```

*10.3.* 인덱스 $`0`에서 올린 치환은 `.var 0`을 돌려주고, 그 타입은 T-Var가 준다. 인덱스 $`i+1`에서는 이동한 항을 돌려주고, 그 타입은 약화가 준다.

```lean
theorem liftSubOK (h : SubOK Γ Δ σ) :
    SubOK (B :: Γ) (B :: Δ) (liftSub σ) := by
  intro i A look
  cases i with
  | zero => exact .var look
  | succ i => exact weaken (h look)
```

*10.4.* 증명의 구조는 연습문제 10.1과 같다. 변수 경우에는 `σ`에 대한 가정을 곧바로 쓴다.

```lean
theorem substitutes (t : HasType Γ e A) (h : SubOK Γ Δ σ) :
    HasType Δ (subst σ e) A := by
  induction t generalizing Δ σ with
  | var g => exact h g
  | lit => exact .lit
  | ite _ _ _ ic it ie => exact .ite (ic h) (it h) (ie h)
  | lam _ ih => exact .lam (ih (liftSubOK h))
  | app _ _ ih ik => exact .app (ih h) (ik h)
```

*10.5.* 남은 일은 `plug a`가 `A :: Γ`에서 `Γ`로 타입을 존중함을 보이는 것이다. 인덱스 $`0` 조회는 인자의 타입을 준다. 후속자 인덱스 조회는 문맥의 꼬리로 돌아간다.

```lean
theorem betaType (body : HasType (A :: Γ) b B)
    (arg : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := by
  apply substitutes body
  intro i T look
  cases i with
  | zero => simp at look; cases look; exact arg
  | succ i => exact .var look
```

*10.6.* 인덱스는 $`1`이다. `rename Nat.succ`를 적용하면 모든 자유 변수가 하나씩 올라가고, `weaken`은 원래 유도를 이름을 바꾼 항의 유도로 바꾼다. 확장 뒤 $`0`번 변수의 타입은 $`\mathsf{bool}\to\mathsf{bool}`이고, 원래 변수가 가리키던 $`\mathsf{bool}` 바인딩은 이제 $`1`번 위치에 있다.

```lean
theorem weakenBool :
    HasType [.arr .bool .bool, .bool] (.var 1) .bool :=
  weaken (HasType.var (i := 0) (by rfl))
```

문맥의 $`1`번 항목이 $`\mathsf{bool}`이므로 조회를 직접 확인할 수도 있다. 반대로 확장된 문맥에서 $`\#0`의 타입은 $`\mathsf{bool}`이 아니다.

```lean
example :
    HasType [.arr .bool .bool, .bool] (.var 1) .bool := by
  exact HasType.var rfl

example :
    ¬ HasType [.arr .bool .bool, .bool] (.var 0) .bool := by
  intro h; cases h with | var h => cases h
```

*10.7.* $`0`번 조회가 치환할 인자의 타입을 정하므로, 필요한 유도는 T-Lit이 주는 $`[]\vdash\mathsf{true}:\mathsf{bool}`이다. 후속자 인덱스는 문맥의 꼬리로 돌아가지만, $`[\mathsf{bool}]`에는 그 자리에 항목이 없다.

```lean
example :
    HasType [] (subst (plug (.lit true)) (.var 0)) .bool :=
  betaType (HasType.var rfl) .lit
```

참고로, 두 조건을 펼친 모양과 이 장의 주요 결과를 가정을 드러내어 쓰면 다음과 같다.

```lean
example (Γ Δ : Ctx) (ρ : Nat → Nat) :
    RenOK Γ Δ ρ =
      (∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A) := rfl

example (Γ Δ : Ctx) (σ : Nat → Tm) :
    SubOK Γ Δ σ =
      (∀ {i A}, Γ[i]? = some A → HasType Δ (σ i) A) := rfl

example (h : HasType Γ e A) (k : RenOK Γ Δ ρ) :
    HasType Δ (rename ρ e) A := renames h k

example (h : HasType Γ e A) :
    HasType (B :: Γ) (rename Nat.succ e) A := weaken h

example (h : HasType Γ e A) (k : SubOK Γ Δ σ) :
    HasType Δ (subst σ e) A := substitutes h k

example (h : HasType (A :: Γ) b B) (k : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := betaType h k

end STLC
```

*더 읽을거리 · 왜 일반화하는가.* Mimram §4.1.5는 이름 붙은 변수에 대해 약화와 치환 보조정리를 증명하는데, 거기서 약화는 항의 이름 변경을 필요로 하지 않는다. de Bruijn 인덱스에서는 문맥이 커지면 항 자체가 바뀌므로, 약화는 이름 변경에 대한 진술이 된다. 먼저 올리기에 대한 보조정리를, 그다음 유도에 대한 귀납법으로 모든 이름 변경이나 치환에 대한 정리를 증명하는 이 장의 방식은 바인더를 인덱스로 형식화할 때마다 되풀이된다. Nederpelt와 Geuvers §2.10은 $`\lambda{\to}`의 솎기(thinning) 보조정리와 치환 보조정리를 진술한다. TAPL §9.3은 이름 붙은 변수에 대해 순열, 약화, 치환에 대한 타입 보존을 증명한다.

# 출처와 형식화
%%%
tag := "ch10-s5"
number := false
%%%

이 장의 진술은 Mimram, *Program = Proof*(2026-12-03 편집본) §4.1.5와 Nederpelt–Geuvers §2.10의 타입 체계 기본 성질에 대응하며, 타입을 존중하는 이름 변경과 치환으로 de Bruijn 인덱스에 맞게 다시 정식화했다. [Mimram, §4.1.5, 177쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=177) · [Nederpelt–Geuvers 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 10.1과 10.2.* 이 책에서 정식화했다. Lean으로 검사됨.
* *보조정리 10.1.* 이 책에서 정식화했다. Lean으로 검사됨.
* *정리 10.2, 따름정리 10.3.* Mimram 보조정리 4.1.5.1과 TAPL §9.3, 약화. Lean으로 검사됨(연습문제 10.1과 10.2).
* *보조정리 10.4.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 10.3).
* *정리 10.5, 따름정리 10.6.* Mimram 보조정리 4.1.8.1, Nederpelt–Geuvers §2.10, TAPL §9.3, 치환 보조정리. Lean으로 검사됨(연습문제 10.4와 10.5).
* *예 10.1.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 10.6).
