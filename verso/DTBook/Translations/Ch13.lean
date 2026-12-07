-- English SHA-256: 24e1f0ecf2d19838acaac19c43247249bd3f97066f385923758555b84d0f4bfb
-- Terminology SHA-256: 94e2a6ad3a4d846b9ab7f8c1d7f3ccaba07ef36f3ab5aebde97a1958efc0acd7
import DTBook.Disclosure
import DTBook.Translations.Ch11
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "논리 관계에 의한 정규화" =>
%%%
tag := "ch13"
file := "chapter-13"
%%%

11장은 타입 안전성을 증명했다. 타입이 있는 닫힌 항은 막힌 항에 이르지 않는다. 안전성은 한 가지 가능성을 열어 둔다. 항이 막히지도 끝나지도 않은 채 영원히 걸음을 계속할 수도 있다. 타입 없는 람다 계산에서는 실제로 그런 일이 일어난다. $`\Omega=(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)`는 한 걸음에 자기 자신으로 축약된다. 항 $`x\,x`는 단순 타입 람다 계산에서 타입을 가질 수 없으며, 이 장의 주장은 타입이 있는 닫힌 항은 영원히 실행되지 않는다는 것이다. 그런 항은 모두 유한한 걸음 안에 값에 이른다.

자연스러운 첫 시도는 "항이 값에 이른다"를 귀납 성질로 삼아 타입 유도에 대해 귀납하는 것이다. 이 시도는 T-App에서 실패한다. 귀납가정은 함수 $`t_1`이 어떤 값 $`\lambda{:}A.\,b`에, 인자 $`t_2`가 어떤 값 $`v`에 이른다고 말한다. 그러면 적용은 $`b[\sigma_v]`로 축약되는데, 이것은 $`t_1\,t_2`의 부분 항이 아니어서 아무것도 알려져 있지 않다. 귀납 성질은 함수 값이 존재한다고 말할 뿐, 그 값을 적용하면 끝난다고 말하지 않는다.

해결책은 타입에 대한 재귀로 정의한 더 강한 성질이다. 타입 $`\mathsf{bool}`의 항은 리터럴에 이르면 좋은 항이다. 타입 $`A\to B`의 항은 값에 이르고, 타입 $`A`의 좋은 값 어느 것에 적용해도 타입 $`B`의 좋은 항이 되면 좋은 항이다. 타입을 인덱스로 하는 이런 술어의 모임을 *논리 관계*라고 한다. 그 정의가 적용에 대해 필요한 사실을 귀납법에 넘겨주며, 할 일은 타입이 있는 모든 항이 좋은 항임을 증명하는 쪽으로 옮겨 간다.

이 장을 마치면 이 논리 관계를 Lean으로 정의하고, 기본적인 닫힘 성질을 증명하며, 그 기본 정리를 증명하게 된다. $`\Gamma\vdash t:A`이고 $`\sigma`가 $`\Gamma`의 각 변수를 그 타입의 좋은 항으로 바꾸면 $`t[\sigma]`는 좋은 항이라는 정리다. 이를 빈 문맥에 특수화하면 정규화를 얻는다. 타입이 있는 닫힌 항은 모두 값에 이른다.

# 멈추는 항
%%%
tag := "ch13-s1"
%%%

*정의 13.1 (멈춤).* $`t\longrightarrow^* v`인 값 $`v`가 있으면 항 $`t`가 *멈춘다*고 한다.

경로의 길이는 $`0`일 수 있다. 그러므로 값은 빈 경로로 멈춘다. 람다 추상은 본체와 상관없이 값이므로, 본체에 레덱스가 있어도 0걸음에 멈춘다. 도달한 값이 완전 β 축약의 의미에서 정규형인 것은 아니다. 멈춤은 11장의 값 호출 전략에 대한 약정규화이며, 이 전략은 결정적이다. 이 전략에서는 약정규화와 강정규화가 일치한다.

*예 13.1.* $`\mathsf{true}`는 빈 경로로 멈춘다. $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}`는 예 11.1에 따라 한 걸음 뒤에 멈춘다.

*예 13.2.* 열린 항 $`\#0`은 멈추지 않는다. 값이 아니고 그것을 축약하는 규칙도 없으므로, 거기서 출발하는 경로는 값에서 끝나지 않는 빈 경로뿐이다. 이 때문에 정규화도 진행처럼 닫힌 항에 대해 진술한다.

```lean
namespace STLC

def Halts (t : Tm) := ∃ v, Steps t v ∧ Value v
```

# 논리 관계
%%%
tag := "ch13-s2"
%%%

*정의 13.2 (좋은 항).* 항에 대한 술어 $`\mathrm{Good}_A`를 타입 $`A`에 대한 재귀로 정의한다.

$$`\begin{aligned}
\mathrm{Good}_{\mathsf{bool}}(t)&\iff t\longrightarrow^* b\ \text{for some literal}\ b\\
\mathrm{Good}_{A\to B}(t)&\iff t\ \text{halts, and}\ \mathrm{Good}_B(t\,a)\ \text{for every value}\ a\ \text{with}\ \mathrm{Good}_A(a).
\end{aligned}`

재귀는 항이 아니라 타입에 대한 것이다. 둘째 절의 항 $`t\,a`는 $`t`보다 크지만 그 술어는 $`\mathrm{Good}_B`이고, $`B`는 $`A\to B`보다 작은 타입이다. 화살표 절은 좋은 *값* $`a`에 대해서만 한정한다. 값 호출에서 함수는 인자가 값에 이른 뒤에야 그것을 받으므로, 증명에 필요한 경우는 이것뿐이다.

```lean
def Good : Ty → Tm → Prop
  | .bool, t => ∃ b, Steps t (.lit b)
  | .arr A B, t =>
    Halts t ∧ ∀ a, Value a → Good A a → Good B (.app t a)
```

*보조정리 13.1 (좋은 항은 멈춘다).* $`\mathrm{Good}_A(t)`이면 $`t`는 멈춘다.

*증명.* $`A`에 대한 경우 나누기로 증명한다. $`\mathsf{bool}`이면 리터럴이 값이다. 화살표 타입이면 멈춤이 정의의 첫 성분이다. $`\square`

```lean
private theorem halts_of_good (h : Good A t) : Halts t := by
  cases A with
  | bool => obtain ⟨b, ss⟩ := h; exact ⟨_, ss, .lit⟩
  | arr => exact h.1
```

경로는 이을 수 있고, 합동 규칙은 부분 항의 경로를 전체 항의 경로로 끌어올린다. 예를 들어 E-App1은 $`t\longrightarrow^* u`를 $`t\,a\longrightarrow^* u\,a`로 끌어올린다.

```lean
private theorem appendSteps (h : Steps t u) (k : Steps u v) :
    Steps t v := by
  induction h with
  | refl => exact k
  | next s _ ih => exact .next s (ih k)

private theorem mapSteps {F : Tm → Tm}
    (rule : ∀ {x y}, Step x y → Step (F x) (F y))
    (h : Steps t u) : Steps (F t) (F u) := by
  induction h with
  | refl => exact .refl
  | next s _ ih => exact .next (rule s) ih
```

*보조정리 13.2 (뒤쪽 닫힘).* $`t\longrightarrow^* u`이고 $`\mathrm{Good}_A(u)`이면 $`\mathrm{Good}_A(t)`이다.

*증명.* 모든 $`t`와 $`u`에 대해 $`A`에 대한 귀납법으로 증명한다. $`\mathsf{bool}`이면 $`u`에서 리터럴로 가는 경로 앞에 경로 $`t\longrightarrow^* u`를 붙인다. $`A\to B`이면 같은 방법으로 $`t`가 멈춤을 보인다. 좋은 값 $`a`에 대해 E-App1이 경로를 $`t\,a\longrightarrow^* u\,a`로 끌어올리고, $`B`에 대한 귀납가정이 $`\mathrm{Good}_B(u\,a)`를 $`t\,a`로 되돌린다. $`\square`

```lean
private theorem backward (h : Steps t u) (g : Good A u) :
    Good A t := by
  induction A generalizing t u with
  | bool => obtain ⟨b, k⟩ := g; exact ⟨b, appendSteps h k⟩
  | arr A B _ ih =>
    obtain ⟨⟨v, k, hv⟩, app⟩ := g
    exact ⟨⟨v, appendSteps h k, hv⟩, fun a va ga =>
      ih (mapSteps (F := fun x => .app x a) Step.fn h)
        (app a va ga)⟩
```

반대 방향에는 결정성이 필요하다. $`t`가 어떤 경로를 따라 값에 이르고 $`t\longrightarrow u`이면, $`u`가 $`t`의 유일한 다음 항이므로 그 경로는 $`u`를 지나야 한다. 전체 관계의 결정성 증명은 규칙이 셋 더 있을 뿐 정리 7.3의 증명과 같다. 값이 한 걸음도 가지 않는다는 사실이 보조정리 7.1의 역할을 한다.

```lean
private theorem valueStops (v : Value t) (s : Step t u) :
    False := by
  cases v <;> cases s

private theorem step_unique (s : Step t u) (k : Step t v) :
    u = v := by
  induction s generalizing v <;> cases k <;> first
    | rfl
    | solve_by_elim [congrArg, valueStops, False.elim,
        Value.lam, Value.lit]
    | grind [valueStops, Value.lam, Value.lit]
```

*보조정리 13.3 (앞쪽 닫힘).* $`\mathrm{Good}_A(t)`이고 $`t\longrightarrow^* u`이면 $`\mathrm{Good}_A(u)`이다.

*증명.* 한 걸음 $`t\longrightarrow u`만 다룬 뒤 경로에 대해 귀납하면 충분하다. 값 $`v`에 대해 $`t\longrightarrow^* v`이면, 값은 한 걸음도 가지 않으므로 그 경로는 비어 있지 않고, 결정성에 따라 첫 걸음은 $`u`로 간다. 그러므로 $`u\longrightarrow^* v`이다. 이제 $`A`에 대해 귀납한다. $`\mathsf{bool}`이면 이것이 $`u`에서 리터럴로 가는 경로를 준다. $`A\to B`이면 $`u`가 멈춤을 보이고, 좋은 값 $`a`에 대해 E-App1에 의한 걸음 $`t\,a\longrightarrow u\,a`와 $`B`에 대한 귀납가정이 $`\mathrm{Good}_B(t\,a)`를 $`u\,a`로 옮긴다. $`\square`

```lean
private theorem afterStep (g : Good A t) (s : Step t u) :
    Good A u := by
  have tail : ∀ {t u v}, Step t u → Steps t v → Value v →
      Steps u v := by
    intro t u v h k vval; cases k with
    | refl => exact (valueStops vval h).elim
    | next first rest => cases step_unique h first; exact rest
  induction A generalizing t u with
  | bool => obtain ⟨b,k⟩ := g; exact ⟨b, tail s k .lit⟩
  | arr A B _ ih =>
    obtain ⟨⟨v,k,vv⟩, app⟩ := g
    exact ⟨⟨v, tail s k vv, vv⟩,
      fun a va ga => ih (app a va ga) (.fn s)⟩

private theorem afterSteps (g : Good A t) (s : Steps t u) :
    Good A u := by
  induction s with
  | refl => exact g
  | next k _ ih => exact ih (afterStep g k)
```

# 치환 보조정리
%%%
tag := "ch13-s3"
%%%

기본 정리는 치환 $`\sigma`를 항 전체에 적용한다. 람다 추상 $`\lambda{:}A.\,b`의 경우 결과는 $`\lambda{:}A.\,b[{\Uparrow}\sigma]`이고, 이를 값 $`a`에 적용하면 β에 의해 $`b[{\Uparrow}\sigma][\sigma_a]`로 축약된다. 본체에 대한 귀납가정은 $`b`에 적용한 치환 하나에 대해 말한다. 두 치환을 하나로 볼 수 있어야 한다.

*정의 13.3 (확장).* 항 $`a`와 치환 $`\sigma`에 대해 치환 $`a\cdot\sigma`는 $`0`을 $`a`로, $`i+1`을 $`\sigma(i)`로 보낸다.

*보조정리 13.4 (바인더 아래의 치환).* 모든 항 $`b,a`와 모든 치환 $`\sigma`에 대해 다음이 성립한다.

$$`b[{\Uparrow}\sigma][\sigma_a]=b[a\cdot\sigma].`

증명에는 8장 끝에서 언급한 이름 변경과 치환의 합성 법칙을 쓴다. 각 법칙은 올린 연산에 대한 보조정리를 먼저 증명한 뒤 항에 대한 구조적 귀납법으로 증명한다. 두 이름 변경의 합성은 이름 변경이고, 이름 변경 뒤의 치환은 치환이며, 치환 뒤의 이름 변경도 치환이고, 두 치환은 합성되며, 항등 치환 $`\#i\mapsto\#i`는 아무것도 바꾸지 않는다. 이 법칙들이 있으면 보조정리 13.4는 각 인덱스에서의 계산으로 귀결된다. 인덱스 $`0`에서는 양변 모두 $`a`이다. 인덱스 $`i+1`에서 왼쪽은 $`\sigma(i)\langle\mathsf{succ}\rangle[\sigma_a]`인데, 이동 뒤의 $`\sigma_a`는 항등 치환이므로 이것은 $`\sigma(i)`이다.

```lean
private theorem liftRen_comp (ρ τ : Nat → Nat) :
    liftRen τ ∘ liftRen ρ = liftRen (τ ∘ ρ) := by
  funext i; cases i <;> rfl

private theorem rename_comp (t : Tm) (ρ τ : Nat → Nat) :
    rename τ (rename ρ t) = rename (τ ∘ ρ) t := by
  induction t generalizing ρ τ <;>
    simp_all [rename, liftRen_comp]

private theorem subst_rename (t : Tm) (ρ : Nat → Nat)
    (σ : Nat → Tm) :
    subst σ (rename ρ t) = subst (σ ∘ ρ) t := by
  have lift : ∀ ρ σ,
      liftSub σ ∘ liftRen ρ = liftSub (σ ∘ ρ) := by
    intro r s; funext i; cases i <;> rfl
  induction t generalizing ρ σ <;> simp_all [subst, rename]

private theorem rename_subst (t : Tm) (σ : Nat → Tm)
    (ρ : Nat → Nat) :
    rename ρ (subst σ t) = subst (rename ρ ∘ σ) t := by
  have lift : ∀ r s, rename (liftRen r) ∘ liftSub s =
      liftSub (rename r ∘ s) := by
    intro r s; funext i; cases i with
    | zero => rfl
    | succ i =>
      change rename _ (rename _ _) = rename _ (rename _ _)
      simp only [rename_comp]; rfl
  induction t generalizing ρ σ <;> simp_all [subst, rename]

private theorem subst_comp (t : Tm) (σ τ : Nat → Tm) :
    subst τ (subst σ t) = subst (subst τ ∘ σ) t := by
  have lift : ∀ s r, subst (liftSub r) ∘ liftSub s =
      liftSub (subst r ∘ s) := by
    intro s r; funext i; cases i with
    | zero => rfl
    | succ i =>
      change subst _ (rename _ _) = rename _ (subst _ _)
      rw [subst_rename, rename_subst]; rfl
  induction t generalizing σ τ <;> simp_all [subst]

private theorem subst_id (t : Tm) : subst Tm.var t = t := by
  have lift : liftSub Tm.var = Tm.var := by
    funext i; cases i <;> rfl
  induction t <;> simp_all [subst]
```

```lean
private def extend (a : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => a
  | i+1 => σ i

private theorem plug_lift (b a : Tm) (σ : Nat → Tm) :
    subst (plug a) (subst (liftSub σ) b)
      = subst (extend a σ) b := by
  rw [subst_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change subst (plug a) (rename Nat.succ (σ i)) = σ i
    rw [subst_rename]
    exact subst_id _
```

# 기본 정리
%%%
tag := "ch13-s4"
%%%

*정리 13.5 (기본 정리).* $`\Gamma\vdash t:A`라 하고, $`\Gamma(i)=T`일 때마다 $`\mathrm{Good}_T(\sigma(i))`인 치환 $`\sigma`가 있다고 하자. 그러면 $`\mathrm{Good}_A(t[\sigma])`이다.

*증명.* 모든 $`\sigma`에 대해 $`\Gamma\vdash t:A`의 유도에 대한 귀납법으로 증명한다. T-Abs 경우에서 본체에 대한 귀납가정을 확장한 치환으로 쓰므로, 치환은 귀납 성질에 포함된다.

*T-Var 경우.* $`t[\sigma]=\sigma(i)`이고, $`\sigma`에 대한 가정에 따라 좋은 항이다.

*T-Lit 경우.* 리터럴은 빈 경로로 자기 자신에 이른다.

*T-If 경우.* 귀납가정에 따라 조건 $`t_1[\sigma]`는 리터럴 $`b`에 이른다. E-If가 이 경로를 조건식 전체로 끌어올리고, 조건식은 E-IfTrue나 E-IfFalse로 한 걸음 더 가서 $`b`가 고른 가지가 된다. 그 가지는 귀납가정에 따라 좋은 항이고, 뒤쪽 닫힘(보조정리 13.2)이 좋음을 경로 전체를 따라 되돌린다.

*T-App 경우.* 귀납가정에 따라 $`t_1[\sigma]`는 $`A\to B`에서, $`t_2[\sigma]`는 $`A`에서 좋은 항이다. 보조정리 13.1에 따라 인자는 값 $`v`에 이르고, 앞쪽 닫힘(보조정리 13.3)에 따라 $`v`는 좋은 항이다. 함수는 값 $`f`에 이르며, 그것도 좋은 항이다. $`f`와 $`v`에 $`\mathrm{Good}_{A\to B}`의 정의를 적용하면 $`\mathrm{Good}_B(f\,v)`를 얻는다. 끝으로 E-App1과 E-App2에 의해 $`t_1[\sigma]\,t_2[\sigma]\longrightarrow^* f\,t_2[\sigma]\longrightarrow^* f\,v`이고, 뒤쪽 닫힘이 $`\mathrm{Good}_B(t_1[\sigma]\,t_2[\sigma])`를 준다.

*T-Abs 경우.* 이때 $`t[\sigma]=\lambda{:}A.\,b[{\Uparrow}\sigma]`는 값이므로 빈 경로로 멈춘다. $`a`를 타입 $`A`의 좋은 값이라 하자. E-AppAbs에 의해 $`(\lambda{:}A.\,b[{\Uparrow}\sigma])\,a\longrightarrow b[{\Uparrow}\sigma][\sigma_a]`이고, 보조정리 13.4에 따라 이는 $`b[a\cdot\sigma]`와 같다. 치환 $`a\cdot\sigma`는 문맥 $`A::\Gamma`에 대한 가정을 만족한다. 인덱스 $`0`은 좋은 항 $`a`로, 인덱스 $`i+1`은 $`\sigma(i)`로 간다. 전제 $`A::\Gamma\vdash b:B`에 대한 귀납가정이 $`\mathrm{Good}_B(b[a\cdot\sigma])`를 주고, 뒤쪽 닫힘이 $`\mathrm{Good}_B((\lambda{:}A.\,b[{\Uparrow}\sigma])\,a)`를 준다. $`\square`

강화한 귀납 성질이 효과를 보는 곳이 적용 경우다. 함수에 대한 귀납가정은 이제 "값에 이른다"에 그치지 않고, 그 값을 좋은 인자에 적용했을 때 일어나는 일까지 포함한다.

*따름정리 13.6 (정규화).* $`[]\vdash t:A`이면 $`t`는 멈춘다.

*증명.* 항등 치환 $`\#i\mapsto\#i`로 정리 13.5를 적용한다. 빈 문맥에서는 $`\sigma`에 대한 조건이 공허하게 성립한다. 정리가 $`\mathrm{Good}_A(t[\mathrm{id}])`를 주고 $`t[\mathrm{id}]=t`이다. 보조정리 13.1로 결론을 낸다. $`\square`

# 연습문제
%%%
tag := "ch13-s5"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 증명으로 바꾸고 선언 머리는 그대로 둔다. §§13.1–13.3의 모든 정의와 보조정리를 쓸 수 있다.

*13.1.* 정리 13.5를 증명하라. 치환 `σ`는 임의의 문맥을 좋은 항으로 채운다. 조건식 경우에서는 조건이 이르는 리터럴을 따른다. 적용 경우에서는 함수와 인자의 경로를 먼저 잇는다. 람다 추상 경우에서는 `extend`로 방금 받은 인자를 인덱스 $`0`에 넣고 `plug_lift`로 β 축약의 결과를 맞춘다.

```lean -keep
theorem fundamental (h : HasType Γ t A) (σ : Nat → Tm)
    (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) :
    Good A (subst σ t) := by
  sorry
```

:::disclosure
힌트

`afterSteps`는 경로를 따라 `Good`을 앞으로, `backward`는 뒤로 옮긴다. 적용 경우에는 둘 다 필요하다. 함수와 인자의 값까지는 앞으로, 원래 적용 항까지는 뒤로 옮긴다.
:::

*13.2.* 연습문제 13.1을 빈 문맥에 특수화해 따름정리 13.6을 증명하라.

```lean -keep
theorem normalize (h : HasType [] t A) :
    ∃ v, Steps t v ∧ Value v := by
  sorry
```

*13.3.* 리터럴 $`\mathsf{true}`는 이미 값이다. 그래도 정규화의 결론은 경로를 요구하는가? 정규화를 이 리터럴에 특수화하라.

```lean -keep
theorem literalHalts : ∃ v, Steps (.lit true) v ∧ Value v := by
  sorry
```

*13.4.* 본체에 레덱스가 있는 람다 추상이 값에 이르려면 몇 걸음이 필요한가?

:::disclosure
힌트

`Steps.refl`로 경로의 시작점과 끝점을 같게 두고, `Value.lam`에서 본체에 대해 어떤 전제가 필요한지 찾아보자.
:::

# 해답과 더 읽을거리
%%%
tag := "ch13-s6"
number := false
%%%

*13.1.* 경우들은 정리 13.5의 증명을 따른다. 조건식 경우에서는 `mapSteps`가 `Step.ifCond`로 조건의 경로를 끌어올리고, 한 걸음 더 가서 가지를 고른다. 적용 경우에서는 인자의 경로와 함수의 경로를 `Step.arg`와 `Step.fn`으로 끌어올린다. 람다 추상 경우에서는 `plug_lift`가 β 축약의 결과를 `subst (extend a σ) b`로 다시 쓴다.

```lean
theorem fundamental (h : HasType Γ t A) (σ : Nat → Tm)
    (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) :
    Good A (subst σ t) := by
  induction h generalizing σ with
  | var look => exact env look
  | lit => exact ⟨_, .refl⟩
  | ite _ _ _ ic iy ineg =>
    obtain ⟨b,k⟩ := ic σ env
    apply backward
      (mapSteps (F := fun c => .ite c _ _) Step.ifCond k)
    cases b with
    | true => exact backward (.next .ifTrue .refl) (iy σ env)
    | false => exact backward (.next .ifFalse .refl) (ineg σ env)
  | app _ _ ih ik =>
    have arg := ik σ env
    obtain ⟨v,k,vv⟩ := halts_of_good arg
    obtain ⟨⟨f,j,vf⟩,_⟩ := ih σ env
    have gf := afterSteps (ih σ env) j
    exact backward (mapSteps (F := fun x => .app x _) Step.fn j)
      (backward (mapSteps (F := fun x => .app f x) (Step.arg vf) k)
        (gf.2 v vv (afterSteps arg k)))
  | lam body ih =>
    refine ⟨⟨_, .refl, .lam⟩, ?_⟩
    intro a va ga
    apply backward (.next (.beta va) .refl)
    rw [plug_lift]
    apply ih
    intro i T look
    cases i with
    | zero => simp at look; cases look; exact ga
    | succ i => exact env look
```

*13.2.* 빈 문맥에서는 모든 조회가 실패하므로 항등 치환 `Tm.var`에 대한 조건이 공허하게 성립한다. `subst_id`가 치환을 없애고, 보조정리 13.1이 좋음을 멈춤으로 바꾼다.

```lean
theorem normalize (h : HasType [] t A) :
    ∃ v, Steps t v ∧ Value v := by
  have g := fundamental h Tm.var (by intro i T look; simp at look)
  rw [subst_id] at g
  exact halts_of_good g
```

*13.3.* 길이 $`0`인 경로도 허용된다. 증인은 리터럴 $`\mathsf{true}` 자신이고, 그 근거는 `Steps.refl`과 `Value.lit`이다.

```lean
theorem literalHalts : ∃ v, Steps (.lit true) v ∧ Value v :=
  normalize (HasType.lit (b := true))
```

길이 $`0`인 경로를 직접 제시할 수도 있다.

```lean
example : ∃ v, Steps (.lit true) v ∧ Value v := by
  exact ⟨_, Steps.refl, Value.lit⟩
```

*13.4.* 0걸음이다. `Value.lam`은 본체에 대한 전제가 없으므로, 람다 추상은 빈 경로의 시작점에서 이미 값이다. 이 장의 목표는 값 우선 전략에서의 약정규화이지 본체까지 정규화하는 것이 아니다. 14장은 타입에 대한 추상화라는 람다 추상을 하나 더 더한다.

예 13.2의 열린 변수는 멈추지 않는다. 주요 결과는 다음과 같다.

```lean
example : ¬ Halts (.var 0) := by
  rintro ⟨_, ss, v⟩
  cases ss with
  | refl => cases v
  | next s _ => cases s

example (h : HasType [] t A) : ∃ v, Steps t v ∧ Value v :=
  normalize h

example (h : HasType Γ t A) (σ : Nat → Tm)
    (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) :
    Good A (subst σ t) :=
  fundamental h σ env

end STLC
```

*더 읽을거리 · 관계의 두 판본.* Mimram §4.2.5는 닫힌 항의 집합 $`R_A`로 값 호출의 약정규화를 증명한다. 항이 $`R_A`에 속하려면 빈 문맥에서 타입 $`A`를 가져야 하고, 화살표 절은 $`R_A`의 모든 항에 대해 한정한다. 여기서는 타입 판단이 $`\mathrm{Good}_A`의 일부가 아니라 기본 정리의 가정이다. 값 호출에서는 인자가 값에 이른 뒤에야 쓰이므로 화살표 절은 좋은 값에 대해서만 한정한다. 문맥을 채우는 치환 $`\sigma`는 각 항목 $`\Gamma(i)=T`에 대해 $`\mathrm{Good}_T(\sigma(i))`를 요구한다. TAPL §12.1은 관계 $`R_T`와 닫는 치환으로 단순 타입 람다 계산에 대해 같은 정리를 증명한다.

*더 읽을거리 · 강정규화.* Mimram §4.2는 먼저 환원 가능성 후보(reducibility candidates)로 완전 β 축약의 강정규화를 증명하는데, 이는 같은 발상을 더 정교하게 만든 것이다. 각 걸음에서 어떤 레덱스를 고르든 타입이 있는 항에서 출발한 모든 축약 열은 유한하다. 이 장의 결정적 전략에는 축약 열이 하나뿐이므로 멈춤으로 충분하다.

# 출처와 형식화
%%%
tag := "ch13-s7"
number := false
%%%

논리 관계와 기본 정리는 Mimram, *Program = Proof*(2026-12-03 편집본) §4.2.5와 TAPL §12.1의 값 호출 약정규화 증명을 따르며, 11장의 값 우선 전략과 de Bruijn 치환에 맞게 고쳤다. [Mimram, §4.2.5, 193쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 13.1과 13.2.* Mimram §4.2.5와 TAPL §12.1을 관계에서 타입 판단을 빼고 다시 정식화했다. Lean으로 검사됨.
* *보조정리 13.1–13.3.* 이 관계에 대한 Mimram 보조정리 4.2.5.4–4.2.5.6과 TAPL §12.1. Lean으로 검사됨.
* *정의 13.3, 보조정리 13.4.* 이 책에서 정식화했다. Lean으로 검사됨.
* *정리 13.5.* Mimram 보조정리 4.2.5.7(적절성), TAPL §12.1. Lean으로 검사됨(연습문제 13.1).
* *따름정리 13.6.* Mimram 정리 4.2.5.8, TAPL §12.1. Lean으로 검사됨(연습문제 13.2와 13.3).
* *예 13.1과 13.2.* 이 책에서 정식화했다. Lean으로 검사됨.
