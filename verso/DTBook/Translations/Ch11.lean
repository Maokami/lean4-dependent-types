-- English SHA-256: bd93d9f4d9eb7c16ce32d8d49a92c695ae9f858522afcdd1b04f6b644caa0a3e
-- Terminology SHA-256: dd9ed0a82f7576286b891b2fe3a4ba2e2310f71f3c04a690a914b65b7f0df576
import DTBook.Disclosure
import DTBook.Translations.Ch10
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "타입 안전성: 진행과 보존" =>
%%%
tag := "ch11"
file := "chapter-11"
%%%

7장은 불 조건식의 한 걸음 축약을 정의하고 그것이 결정적임을 증명했다. 8–10장은 함수, 타입 판단, β 축약에 대한 치환 보조정리를 더했다. 아직 빠진 것은 언어 전체의 축약 관계와 두 판단 사이의 연결이다. 타입은 항의 실행에 대해 무엇을 약속하는가?

타입이 없으면 답은 '아무것도 약속하지 않는다'이다. 항 $`\mathsf{true}\ \mathsf{false}`는 값이 아니지만, 적용의 연산자가 함수가 아니므로 어떤 규칙으로도 축약할 수 없다. 항 $`\mathsf{if}\ (\lambda{:}\mathsf{bool}.\,\#0)\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`도 같은 이유로 조건 자리에서 막힌다. 이런 *막힌 항*이 실행 중 타입 오류의 형식적 대응물이다. 두 항 모두 타입이 없다. 이 장의 주장은 그것이 우연이 아니라는 것이다. 타입이 있는 닫힌 항은 몇 걸음을 가든 막힌 항에 이르지 않는다.

이 주장은 TAPL을 따라 두 부분으로 증명한다. *진행*(progress)은 타입이 있는 닫힌 항이 값이거나 한 걸음 갈 수 있다는 것이다. *보존*(preservation)은 한 걸음이 타입을 유지한다는 것이다. β 축약에 대한 보존은 따름정리 10.6 그 자체다. 걸음의 경로를 따라 둘을 결합하면 *타입 안전성*을 얻는다.

이 장을 마치면 불 값이 있는 단순 타입 람다 계산의 값, 값 우선 한 걸음 축약, 걸음의 경로를 Lean으로 정의하고, 진행을 타입 유도에 대한 귀납법으로, 보존을 걸음의 유도에 대한 귀납법으로, 안전성을 경로에 대한 귀납법으로 증명하게 된다. 안전성은 평가가 끝난다고 말하지 않는다. 그것은 13장의 주제다.

# 값과 한 걸음 축약
%%%
tag := "ch11-s1"
%%%

*정의 11.1 (값).* *값*은 불 리터럴과 람다 추상이다. $`v ::= \mathsf{true}\mid\mathsf{false}\mid\lambda{:}A.\,t`.

람다 추상은 본체에 무엇이 있든 값이다. 본체는 함수가 적용될 때까지 축약되지 않는다.

*정의 11.2 (한 걸음 축약).* 관계 $`t\longrightarrow t'`는 이제 8장의 항에 대한 정의 7.2의 세 규칙과 다음 세 규칙에 대해 닫힌 가장 작은 관계다.

$$`\frac{t_1\longrightarrow t_1'}{t_1\,t_2\longrightarrow t_1'\,t_2}\ \textsf{E-App1}\qquad\frac{v_1\ \text{value}\quad t_2\longrightarrow t_2'}{v_1\,t_2\longrightarrow v_1\,t_2'}\ \textsf{E-App2}`

$$`\frac{v_2\ \text{value}}{(\lambda{:}A.\,t_{12})\,v_2\longrightarrow t_{12}[\sigma_{v_2}]}\ \textsf{E-AppAbs}`

규칙은 순서를 정한다. 적용에서는 함수 자리가 먼저 한 걸음 간다(E-App1). 함수가 값이 되면 인자가 한 걸음 간다(E-App2). 둘 다 값이고 함수가 람다 추상이면 β 축약이 정의 8.7의 치환 $`\sigma_{v_2}`로 인자를 본체에 치환한다(E-AppAbs). 이 순서가 *값 호출*(call by value)이다. E-AppAbs의 전제 "$`v_2` value"는 걸음이 아니라 인자에 대한 판단이다.

Lean에서 `Value`와 `Step`은 귀납 술어다. `Step`의 생성자는 7장처럼 `ifTrue`, `ifFalse`, `ifCond`이고, E-App1, E-App2, E-AppAbs에 해당하는 것은 `fn`, `arg`, `beta`이다.

```lean
namespace STLC

inductive Value : Tm → Prop where
  | lit : Value (.lit b)
  | lam : Value (.lam A b)

inductive Step : Tm → Tm → Prop where
  | ifTrue : Step (.ite (.lit true) t e) t
  | ifFalse : Step (.ite (.lit false) t e) e
  | ifCond : Step c c' → Step (.ite c t e) (.ite c' t e)
  | fn : Step f f' → Step (.app f a) (.app f' a)
  | arg : Value f → Step a a' → Step (.app f a) (.app f a')
  | beta : Value a →
      Step (.app (.lam A b) a) (subst (plug a) b)
```

*정의 11.3 (경로).* 관계 $`t\longrightarrow^* t'`는 한 걸음 축약의 반사적·추이적 닫힘이다. $`t\longrightarrow^* t`이고, $`t\longrightarrow u`이며 $`u\longrightarrow^* v`이면 $`t\longrightarrow^* v`이다. $`t\longrightarrow^* v`의 유도는 $`t`에서 $`v`로 가는 걸음의 유한 경로다.

```lean
inductive Steps : Tm → Tm → Prop where
  | refl : Steps t t
  | next : Step t u → Steps u v → Steps t v
```

*예 11.1.* E-AppAbs에 의해 $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}\longrightarrow\mathsf{true}`이다. 인자 $`\mathsf{true}`는 값이고, 본체의 $`\#0`에 그것을 치환하면 $`\mathsf{true}`가 된다. 결과는 적용 항과 마찬가지로 T-Lit에 의해 타입 $`\mathsf{bool}`을 가진다.

*예 11.2.* 열린 항 $`\#0`은 값이 아니고, 변수를 축약하는 규칙도 없다. 그래서 $`\#0`은 막힌 항이다. 이 항은 문맥 $`[\mathsf{bool}]`에서 타입을 가지므로, 진행은 빈 문맥에서 타입을 얻는 닫힌 항으로 제한해야 한다.

# 진행
%%%
tag := "ch11-s2"
%%%

진행을 증명하려면 주어진 타입의 값이 어떤 모양인지 알아야 한다. 이는 타입 규칙에서 읽어 낼 수 있다.

*보조정리 11.1 (정준형).* 값 $`v`에 대해 $`\Gamma\vdash v:A`라 하자. $`A=\mathsf{bool}`이면 $`v`는 리터럴이다. $`A`가 화살표 타입이면 $`v`는 람다 추상이다.

*증명.* 값은 리터럴이거나 람다 추상이다. 리터럴은 타입이 $`\mathsf{bool}`인 T-Lit으로만 타입을 얻는다. 람다 추상은 타입이 화살표인 T-Abs로만 타입을 얻는다. $`\square`

*정리 11.2 (진행).* $`[]\vdash t:A`이면 $`t`는 값이거나 $`t\longrightarrow t'`인 $`t'`가 있다.

*증명.* $`[]\vdash t:A`의 유도에 대한 귀납법으로 증명한다. T-Abs를 제외한 모든 규칙의 모든 전제는 결론과 문맥이 같으므로, 그 전제에 대한 귀납가정도 빈 문맥에 대한 것이다.

*T-Var 경우.* 측면 조건이 빈 문맥의 항목을 요구하므로 이 경우는 일어날 수 없다.

*T-Lit과 T-Abs 경우.* 항이 값이다.

*T-If 경우.* 귀납가정에 따라 조건 $`t_1`은 값이거나 한 걸음 간다. 한 걸음 가면 E-If가 조건식의 한 걸음을 준다. 값이면 타입이 $`\mathsf{bool}`이므로 보조정리 11.1에 따라 $`\mathsf{true}`나 $`\mathsf{false}`이고, E-IfTrue나 E-IfFalse가 적용된다.

*T-App 경우.* 함수 $`t_1`에 대한 귀납가정에 따라 그것은 한 걸음 가거나 값이다. 한 걸음 가면 E-App1이 적용된다. 값이면 인자 $`t_2`에 대한 귀납가정을 쓴다. $`t_2`가 한 걸음 가면 값 $`t_1`과 함께 E-App2가 적용된다. $`t_2`도 값이면 $`t_1`은 화살표 타입의 값이므로 보조정리 11.1에 따라 람다 추상이고, E-AppAbs가 적용된다. $`\square`

Lean에서 `HasType [] e A`의 유도에 `induction`을 쓰면 문맥을 `[]`로 고정해 둘 수 없다. 문맥이 귀납족의 인덱스이기 때문이다. 그래서 연습문제는 임의의 `Γ`와 가정 `Γ = []`로 진행을 진술한다. T-Var 경우에서 이 가정이 조회를 실패하게 만든다.

# 보존과 안전성
%%%
tag := "ch11-s3"
%%%

*정리 11.3 (보존).* $`t\longrightarrow t'`이고 $`\Gamma\vdash t:A`이면 $`\Gamma\vdash t':A`이다.

*증명.* 모든 $`\Gamma`와 $`A`에 대해 $`t\longrightarrow t'`의 유도에 대한 귀납법으로 증명한다. 각 경우에서 $`t`의 타입 유도를 역전한다.

*E-IfTrue와 E-IfFalse 경우.* T-If를 역전하면 두 가지 모두에 대해 타입 $`A`의 유도를 얻고, 결과는 그중 하나다.

*E-If 경우.* T-If를 역전하면 $`\Gamma\vdash t_1:\mathsf{bool}`과 타입 $`A`인 두 가지를 얻는다. 전제 $`t_1\longrightarrow t_1'`에 대한 귀납가정이 $`\Gamma\vdash t_1':\mathsf{bool}`을 주고, T-If로 유도를 다시 쌓는다.

*E-App1과 E-App2 경우.* T-App을 역전하면(보조정리 9.2) 함수와 인자의 유도를 얻는다. 한 걸음 가는 부분에 귀납가정을 적용하고 T-App으로 유도를 다시 쌓는다.

*E-AppAbs 경우.* T-App을 역전하면 $`\Gamma\vdash\lambda{:}B.\,t_{12}:B'\to A`와 $`\Gamma\vdash v_2:B'`를 얻는다. 첫 유도에서 T-Abs를 역전하면 $`B'=B`이고 $`B::\Gamma\vdash t_{12}:A`이다. 따름정리 10.6이 $`\Gamma\vdash t_{12}[\sigma_{v_2}]:A`를 준다. $`\square`

진행과 달리 보존은 모든 문맥에서 성립한다. 어떤 역전이 필요한지는 걸음이 정하므로, 귀납법은 타입 유도가 아니라 걸음에 대해 한다.

*따름정리 11.4 (경로를 따른 보존).* $`t\longrightarrow^* v`이고 $`\Gamma\vdash t:A`이면 $`\Gamma\vdash v:A`이다.

*증명.* 경로에 대한 귀납법으로 증명한다. 빈 경로는 유도를 그대로 둔다. 경로 $`t\longrightarrow u\longrightarrow^* v`에 대해서는 정리 11.3이 $`\Gamma\vdash u:A`를 주고, 나머지 경로에 대한 귀납가정이 $`\Gamma\vdash v:A`를 준다. $`\square`

*정리 11.5 (타입 안전성).* $`[]\vdash t:A`이고 $`t\longrightarrow^* v`이면 $`v`는 값이거나 $`v\longrightarrow v'`인 $`v'`가 있다.

*증명.* 따름정리 11.4가 $`[]\vdash v:A`를 주고, 정리 11.2를 $`v`에 적용한다. $`\square`

안전성은 임의의 유한 경로의 끝에 대해 말한다. 도달할 수 있는 항 가운데 막힌 항이 없다는 것이다. 남은 걸음 수나, 언젠가 값에 이른다는 사실은 말하지 않는다.

# 연습문제
%%%
tag := "ch11-s4"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 증명으로 바꾸고 선언 머리는 그대로 둔다.

*11.1.* §11.2 끝에서 설명한 일반화된 형태로 정리 11.2를 증명하라. 적용 경우에서 함수가 한 걸음 가면 `fn`을 쓰고, 함수가 값이면 인자를 조사한다.

```lean -keep
theorem progressAux (t : HasType Γ e A) (closed : Γ = []) :
    Value e ∨ ∃ u, Step e u := by
  sorry
```

:::disclosure
힌트

생성자 `Value.lam`에는 본체에 대한 전제가 없다. 조건식과 적용 경우에서는 부분 항이 값이라는 증거와 같은 부분 항의 타입 유도를 함께 분해한다. 이것이 보조정리 11.1이다.
:::

*11.2.* 정리 11.3을 증명하라. β 경우에서는 적용과 람다 추상의 유도를 역전한다.

```lean -keep
theorem preservation (s : Step e u) (t : HasType Γ e A) :
    HasType Γ u A := by
  sorry
```

*11.3.* `Steps`에 대한 귀납법으로 따름정리 11.4를 증명하라.

```lean -keep
theorem reachableType (ss : Steps e v) (h : HasType Γ e A) :
    HasType Γ v A := by
  sorry
```

*11.4.* 경로의 끝에 진행을 적용해 정리 11.5를 증명하라. 연습문제 11.1이 진행을 `progressAux`로 주며, 그 가정 `closed : [] = []`은 `rfl`로 채운다.

```lean -keep
theorem safe (ss : Steps e v) (h : HasType [] e A) :
    Value v ∨ ∃ u, Step v u := by
  sorry
```

*11.5.* 항등 함수를 $`\mathsf{true}`에 적용한 뒤 남는 항은 어떤 유도를 물려받는가? `preservation`과 예 11.1의 걸음으로 증명하라.

```lean -keep
theorem betaBool
    (h : HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool) :
    HasType [] (.lit true) .bool := by
  sorry
```

*11.6.* 람다 추상의 본체 안에 조건식이 남아 있으면 평가가 끝난 것인가?

# 해답과 더 읽을거리
%%%
tag := "ch11-s5"
number := false
%%%

*11.1.* 귀납법은 타입 유도에 대해 한다. 변수 경우에는 가정 `closed`가 조회를 빈 문맥의 조회로 바꾸고, 그 조회는 실패한다. 조건식과 적용 경우에서는 타입이 `.bool`이나 화살표인 값을 분해하고, 불가능한 조합은 타입 유도를 역전해 닫는다.

```lean
theorem progressAux (t : HasType Γ e A) (closed : Γ = []) :
    Value e ∨ ∃ u, Step e u := by
  induction t with
  | var look => subst_vars; simp at look
  | lit => exact .inl .lit
  | lam => exact .inl .lam
  | ite hc _ _ ic _ _ =>
    rcases ic closed with v | ⟨_, s⟩
    · cases v with
      | lit =>
        rename_i b
        cases b with
        | false => exact .inr ⟨_, .ifFalse⟩
        | true => exact .inr ⟨_, .ifTrue⟩
      | lam => cases hc
    · exact .inr ⟨_, .ifCond s⟩
  | app hf _ ih ik =>
    rcases ih closed with vf | ⟨_, s⟩
    · rcases ik closed with va | ⟨_, s⟩
      · cases vf with
        | lam => exact .inr ⟨_, .beta va⟩
        | lit => cases hf
      · exact .inr ⟨_, .arg vf s⟩
    · exact .inr ⟨_, .fn s⟩
```

진행 자체는 `Γ = []`인 경우다.

```lean
theorem progress (t : HasType [] e A) :
    Value e ∨ ∃ u, Step e u :=
  progressAux t rfl
```

*11.2.* 문맥과 타입을 일반화하고 걸음에 대해 귀납한다. 각 경우에서 출발 항의 타입 유도를 역전한다. β 경우에서는 두 번 역전한 뒤 10장의 `betaType`을 쓴다.

```lean
theorem preservation (s : Step e u) (t : HasType Γ e A) :
    HasType Γ u A := by
  induction s generalizing Γ A with
  | ifTrue => cases t with | ite _ y _ => exact y
  | ifFalse => cases t with | ite _ _ n => exact n
  | ifCond _ ih =>
    cases t with | ite c y n => exact .ite (ih c) y n
  | fn _ ih => cases t with | app f a => exact .app (ih f) a
  | arg _ _ ih =>
    cases t with | app f a => exact .app f (ih a)
  | beta =>
    cases t with
    | app f a =>
      cases f with | lam body => exact betaType body a
```

*11.3.* 빈 경로는 유도를 그대로 둔다. 한 걸음으로 시작하는 경로에서는 먼저 보존을 적용한다.

```lean
theorem reachableType (ss : Steps e v) (h : HasType Γ e A) :
    HasType Γ v A := by
  induction ss with
  | refl => exact h
  | next s _ ih => exact ih (preservation s h)
```

*11.4.* 경로의 끝은 출발점의 타입을 가지므로 연습문제 11.1 형태의 진행을 적용할 수 있다. 문맥이 비었다는 증명은 `rfl`이다.

```lean
theorem safe (ss : Steps e v) (h : HasType [] e A) :
    Value v ∨ ∃ u, Step v u :=
  progressAux (reachableType ss h) rfl
```

*11.5.* 인자가 값이어서 β 걸음이 성립하고, 본체의 인덱스 $`0`이 $`\mathsf{true}`로 바뀐다. `preservation`은 이 한 걸음과 출발 항의 타입 유도를 받는다.

```lean
theorem betaBool
    (h : HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool) :
    HasType [] (.lit true) .bool :=
  preservation (.beta .lit) h
```

리터럴은 T-Lit으로 곧바로 타입을 얻으므로 걸음 없이도 이 진술을 증명할 수 있다. 보존이 중요한 이유는 결과를 계산하지 않고도 그 타입을 준다는 데 있다.

```lean
example
    (h : HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool) :
    HasType [] (.lit true) .bool := by
  exact HasType.lit
```

*11.6.* 그렇다. 이 값 우선 전략에서는 람다 추상이 본체와 상관없이 그 자체로 값이다. 본체는 함수를 적용할 때에야 드러나고, 그때 조건식은 β 축약의 결과 안에서 축약된다.

주요 결과와 예 11.1의 계산, 예 11.2의 막힌 열린 항은 다음과 같다.

```lean
example (h : HasType [] e A) : Value e ∨ ∃ u, Step e u :=
  progress h

example (s : Step e u) (h : HasType Γ e A) :
    HasType Γ u A :=
  preservation s h

example (s : Steps e v) (h : HasType [] e A) :
    Value v ∨ ∃ u, Step v u :=
  safe s h

example :
    Step (.app (.lam .bool (.var 0)) (.lit true)) (.lit true) :=
  .beta .lit

example : ¬ (Value (.var 0) ∨ ∃ u, Step (.var 0) u) := by
  rintro (v | ⟨u, s⟩)
  · cases v
  · cases s

end STLC
```

*더 읽을거리 · 두 언어의 안전성.* Mimram §1.4.3은 7장의 불 조건식에 정수, 덧셈, 비교를 더한 작은 언어에 대해 주어 축약(subject reduction)과 진행을 진술하고, §4.1.8은 항의 어느 곳에서나 한 걸음이 일어날 수 있는 완전 β 축약을 가진 단순 타입 람다 계산의 주어 축약을 증명한다. TAPL §8.3은 타입이 있는 산술식에 대해 "안전성 = 진행 + 보존"이라는 표어를 소개하고, §9.3은 값 호출 단순 타입 람다 계산에 대해 두 정리를 증명한다. 우리의 진행 증명은 TAPL을 따른다. 보존 증명은 타입 유도가 아니라 걸음에 대한 귀납법이다. 두 순서 모두 가능하며, 우리 방식은 항 형성자마다 따로 역전 보조정리를 두지 않아도 된다.

*더 읽을거리 · 안전성이 말하지 않는 것.* 안전성은 평가가 끝나는지를 열어 둔다. 이 언어에서는 언제나 끝난다. 타입이 있는 닫힌 항은 모두 값에 이른다. 그 증명에는 타입 유도가 주는 것보다 강한 귀납가정이 필요하며, 13장이 그것을 마련한다.

# 출처와 형식화
%%%
tag := "ch11-s6"
number := false
%%%

값과 평가 규칙은 TAPL §9.3의 규칙에 TAPL §3.5의 불 값 규칙을 더한 것이며, 치환은 8장처럼 de Bruijn 인덱스로 썼다. 안전성 정리는 TAPL §§8.3, 9.3과 Mimram, *Program = Proof*(2026-12-03 편집본) §§1.4.3, 4.1.8을 따른다. [Mimram, §1.4.3, 34쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=34) · [Mimram, §4.1.8, 183쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=183) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 11.1–11.3.* 값 호출을 쓴 TAPL §§3.5, 9.3. Lean으로 검사됨.
* *예 11.1과 11.2.* 이 책에서 정식화했다. Lean으로 검사됨.
* *보조정리 11.1.* TAPL §9.3, 정준형. 연습문제 11.1 안에서 Lean으로 검사됨.
* *정리 11.2.* TAPL §9.3, 진행. Mimram 정리 1.4.3.3. Lean으로 검사됨(연습문제 11.1).
* *정리 11.3.* TAPL §9.3, 보존. Mimram 정리 4.1.8.3, 주어 축약. Lean으로 검사됨(연습문제 11.2와 11.5).
* *따름정리 11.4, 정리 11.5.* TAPL §8.3, Mimram 정리 1.4.3.4. Lean으로 검사됨(연습문제 11.3과 11.4).
