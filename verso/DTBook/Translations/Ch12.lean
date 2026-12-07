-- English SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
-- Terminology SHA-256: 0000000000000000000000000000000000000000000000000000000000000000
import DTBook.Disclosure
import DTBook.Translations.Ch09
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "주석 있는 항의 타입 추론" =>
%%%
tag := "ch12"
file := "chapter-12"
%%%

9장에서는 타입 유도를 손으로 쌓았다. $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}`에 대해 T-App을 고르고, 인자 타입 $`\mathsf{bool}`을 직접 공급하고, 전제를 하나씩 확인했다. 11장은 유도의 가치를 보였다. 타입이 있는 닫힌 항은 막히지 않는다. 그러니 프로그램을 실행하기 전에 그것이 타입을 가지는지 알고 싶고, 유도를 찾는 사람이 아니라 그것을 알아내는 절차를 원한다.

타입 판단은 관계이고, 관계는 계산하지 않는다. 유도를 쌓는 각 단계에서 선택이 필요해 보인다. 어떤 규칙으로 유도를 끝낼까? $`A`가 결론에 나오지 않는데 T-App의 전제에는 어떤 타입 $`A`를 써야 할까? 8장의 주석 있는 항에서는 이 선택이 강제된다. §9.3의 역전 보조정리에서처럼 항의 모양이 마지막 규칙을 정하고, 람다 추상마다 붙은 주석이 매개변수의 타입을 준다. 그러면 모든 부분 항의 타입을 직접 부분 항의 타입으로부터 계산할 수 있다.

이 장은 그 계산을 문맥과 항에서 선택적 타입으로 가는 Lean 함수 `infer`로 정의하고, 그것이 타입 판단과 일치함을 증명한다. 일치에는 두 방향이 있다. *건전성*(soundness)은 함수가 타입을 돌려주면 그 타입의 유도가 있다는 것이다. *완전성*(completeness)은 유도가 있으면 함수가 그 타입을 돌려준다는 것이다.

이 장을 마치면 $`\Gamma\vdash t:A`일 때 그리고 그때에만 $`\mathrm{infer}(\Gamma,t)=A`임을 증명하게 된다. 완전성은 타입 유도에 대한 귀납법으로, 건전성은 항에 대한 구조적 귀납법으로 증명한다. 그 결과 한 항은 주어진 문맥에서 타입을 많아야 하나 가지며, 항에 타입이 있는지는 함수를 실행해 판정할 수 있다.

# 추론 함수
%%%
tag := "ch12-s1"
%%%

*정의 12.1 (타입 추론).* 부분 함수 $`\mathrm{infer}(\Gamma,t)`는 $`t`에 대한 구조적 재귀로 정의한다. 이 함수는 타입을 돌려주거나 실패한다.

$$`\begin{aligned}
\mathrm{infer}(\Gamma,\#i)&=\Gamma(i)\ \text{if this entry exists}\\
\mathrm{infer}(\Gamma,b)&=\mathsf{bool}\\
\mathrm{infer}(\Gamma,\lambda{:}A.\,t)&=A\to B\ \text{if}\ \mathrm{infer}(A::\Gamma,t)=B\\
\mathrm{infer}(\Gamma,t_1\,t_2)&=B\ \text{if}\ \mathrm{infer}(\Gamma,t_1)=A\to B\ \text{and}\ \mathrm{infer}(\Gamma,t_2)=A\\
\mathrm{infer}(\Gamma,\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3)&=A\ \text{if}\ \mathrm{infer}(\Gamma,t_1)=\mathsf{bool},\ \mathrm{infer}(\Gamma,t_2)=A\ \text{and}\ \mathrm{infer}(\Gamma,t_3)=A
\end{aligned}`

그 밖의 모든 경우에 함수는 실패한다. Lean에서 결과 타입은 `Option Ty`이다. 성공은 `some A`이고 실패는 `none`이다.

Lean 정의는 연습문제 12.1이다. 8–10장의 정의처럼 이름공간 `STLC` 안에 둔다.

```lean
namespace STLC
```

각 등식은 타입 규칙을 결론에서 전제 쪽으로 읽은 것이다. 람다 추상 경우는 T-Abs처럼 주석을 문맥 앞에 둔다. 적용 경우는 함수의 추론된 타입에서 정의역 $`A`를 꺼내 인자의 추론된 타입과 비교한다. T-App의 숨은 타입을 찾는 곳이 여기다. 조건식 경우는 두 가지의 타입을 비교한다.

*예 12.1.* 항등 함수에 대해 $`\mathrm{infer}([\mathsf{bool}],\#0)=\mathsf{bool}`이므로 $`\mathrm{infer}([],\lambda{:}\mathsf{bool}.\,\#0)=\mathsf{bool}\to\mathsf{bool}`이다.

*예 12.2.* $`\mathsf{true}\ \mathsf{false}`에서는 함수 자리의 추론된 타입이 화살표가 아닌 $`\mathsf{bool}`이므로 추론이 실패한다.

*예 12.3.* $`\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ (\lambda{:}\mathsf{bool}.\,\#0)\ \mathsf{else}\ \mathsf{true}`에서는 두 가지의 타입이 $`\mathsf{bool}\to\mathsf{bool}`과 $`\mathsf{bool}`이므로 추론이 실패한다. 평가는 else 가지를 택해 한 걸음 만에 $`\mathsf{true}`에 이를 것이다. 그런데도 타입 규칙 T-If는 두 가지가 같은 타입이기를 요구하고, 추론은 두 가지를 모두 검사한다.

# 완전성과 건전성
%%%
tag := "ch12-s2"
%%%

*정리 12.1 (완전성).* $`\Gamma\vdash t:A`이면 $`\mathrm{infer}(\Gamma,t)=A`이다.

*증명.* $`\Gamma\vdash t:A`의 유도에 대한 귀납법으로 증명한다. 각 경우에서 귀납가정이 직접 부분 항에 대한 $`\mathrm{infer}`의 결과를 주고, 정의 12.1의 해당 등식이 $`t`에 대한 결과를 준다. T-Abs에서 귀납가정은 확장된 문맥 $`A::\Gamma`에 대한 것인데, $`\mathrm{infer}`가 본체에 쓰는 문맥이 바로 그것이다. T-App에서는 귀납가정이 함수에 대해 $`A\to B`, 인자에 대해 $`A`를 주므로 비교가 성공한다. T-If에서는 두 가지의 추론된 타입이 모두 $`A`이다. $`\square`

*정리 12.2 (건전성).* $`\mathrm{infer}(\Gamma,t)=A`이면 $`\Gamma\vdash t:A`이다.

*증명.* 모든 $`\Gamma`와 $`A`에 대해 $`t`에 대한 구조적 귀납법으로 증명한다. 람다 추상 경우에서 본체에 대한 귀납가정을 확장된 문맥에서 쓰므로 문맥을 일반화해야 한다. 각 경우에서 $`\mathrm{infer}`가 $`t`에서 성공했다는 가정은 그 등식의 모든 재귀 호출이 명시된 결과로 성공했다는 뜻이다. 귀납가정이 이 결과들을 부분 항의 유도로 바꾸고, 해당 타입 규칙이 그것들을 결합한다. 적용에서 성공은 함수의 추론된 타입이 어떤 $`A\to B`이고 인자의 추론된 타입이 $`A`와 같다는 뜻이다. 이것이 $`A`를 숨은 타입으로 하는 T-App의 두 전제를 준다. $`\square`

두 귀납법의 대상은 다르다. 완전성은 유도에서 출발하므로 그 마지막 규칙을 분해하는 것이 자연스럽다. 건전성은 성공한 계산에서 출발하며, 아직 유도가 없다. 분해할 수 있는 것은 항이고, 항의 생성자가 $`\mathrm{infer}`의 어느 등식이 쓰였는지 알려 준다.

*따름정리 12.3 (타입의 유일성).* $`\Gamma\vdash t:A`이고 $`\Gamma\vdash t:B`이면 $`A=B`이다.

*증명.* 정리 12.1에 따라 $`\mathrm{infer}(\Gamma,t)`는 $`A`와도 같고 $`B`와도 같다. $`\square`

특히 예 12.3은 선택되지 않는 가지에 타입 오류가 있는 항도 타입을 갖지 못함을 보여 준다. 타입 체계는 실행 시 동작의 정적 근사다. 값으로 평가될 항 가운데 일부도 거부한다.

# 연습문제
%%%
tag := "ch12-s3"
number := false
%%%

각 연습문제는 아래 Lean 편집기나 이 장 코드의 로컬 사본에서 풀 수 있다. `sorry`를 정의나 증명으로 바꾸고 선언 머리는 그대로 둔다. 정리들이 연습문제 12.1의 함수에 대한 것이므로 연습문제 12.1–12.5는 한 블록에 함께 있다.

*12.1.* 정의 12.1을 따라 `infer`를 정의하라. 람다 추상 경우에는 주석을 문맥 앞에 둔다. 적용 경우에는 함수의 정의역과 인자의 결과를 비교한다.

*12.2.* 유도에 대한 귀납법으로 정리 12.1을 증명하라.

*12.3.* 항에 대한 귀납법으로 정리 12.2를 증명하라. 성공한 재귀 계산을 하나씩 유도로 바꾼다.

:::disclosure
힌트

재귀 호출을 `cases h : infer Γ t`로 나누면 귀납가정에 넘길 등식이 남는다. 타입이 맞지 않는 각 가지에서는 `some` 결과가 애초에 가능한지 살펴보자.
:::

*12.4.* 두 방향을 묶어라.

*12.5.* 예 12.3처럼 거짓 조건이 택하지 않는 가지에 함수를 넣자. 추론은 성공하는가? 답을 증명하라.

```lean -keep
def infer (Γ : Ctx) : Tm → Option Ty := by
  sorry

theorem infer_complete (h : HasType Γ e A) :
    infer Γ e = some A := by
  sorry

theorem infer_sound (e : Tm) {Γ A}
    (h : infer Γ e = some A) : HasType Γ e A := by
  sorry

theorem infer_iff : infer Γ e = some A ↔ HasType Γ e A := by
  sorry

theorem mixedBranches :
    infer [] (.ite (.lit false) (.lam .bool (.var 0))
      (.lit true)) = none := by
  sorry
```

*12.6.* 항 $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ (\lambda{:}\mathsf{bool}.\,\#0)`는 한 걸음 만에 $`\mathsf{false}`로 평가된다. 추론은 성공하는가?

# 해답과 더 읽을거리
%%%
tag := "ch12-s4"
number := false
%%%

*12.1.* 함수는 정의 12.1을 절마다 따른다. `Option`의 `do` 표기는 재귀 호출이 `none`을 돌려주거나 `.arr A B` 같은 패턴이 맞지 않으면 곧바로 실패한다.

```lean
def infer (Γ : Ctx) : Tm → Option Ty
  | .var i => Γ[i]?
  | .lit _ => some .bool
  | .lam A b => (infer (A :: Γ) b).map (.arr A)
  | .app f a => do
    let .arr A B ← infer Γ f | none
    if (← infer Γ a) = A then some B else none
  | .ite c t e => do
    let .bool ← infer Γ c | none
    let A ← infer Γ t
    if (← infer Γ e) = A then some A else none
```

*12.2.* 유도의 각 경우는 `infer`를 펼치고 귀납가정으로 다시 쓰면 닫힌다.

```lean
theorem infer_complete (h : HasType Γ e A) :
    infer Γ e = some A := by
  induction h <;> simp_all [infer]
```

*12.3.* 각 경우에서 `infer`의 재귀 호출을 하나씩 나눈다. 호출이 실패하거나 타입이 맞지 않는 가지는 가정 `h`에 모순이다. 남은 가지에서는 나누면서 얻은 등식을 귀납가정에 넘긴다.

```lean
theorem infer_sound (e : Tm) {Γ A}
    (h : infer Γ e = some A) : HasType Γ e A := by
  induction e generalizing Γ A with
  | var => exact .var h
  | lit => simp [infer] at h; subst_vars; exact .lit
  | lam T b ih =>
    cases hb : infer (T :: Γ) b <;> simp [infer, hb] at h
    subst_vars; exact .lam (ih hb)
  | app f a ic ia =>
    cases hf : infer Γ f with
    | none => simp [infer, hf] at h
    | some F =>
      cases F with
      | bool => simp [infer, hf] at h
      | arr D C =>
        cases ha : infer Γ a <;> simp [infer, hf, ha] at h
        rcases h with ⟨rfl, rfl⟩
        exact .app (ic hf) (ia ha)
  | ite c y n ic iy ine =>
    cases hc : infer Γ c with
    | none => simp [infer, hc] at h
    | some C =>
      cases C with
      | arr => simp [infer, hc] at h
      | bool =>
        cases hy : infer Γ y <;> simp [infer, hc, hy] at h
        cases hn : infer Γ n <;> simp [hn] at h
        rcases h with ⟨rfl, rfl⟩
        exact .ite (ic hc) (iy hy) (ine hn)
```

*12.4.* 두 방향은 연습문제 12.3과 12.2이다.

```lean
theorem infer_iff : infer Γ e = some A ↔ HasType Γ e A :=
  ⟨infer_sound e, infer_complete⟩
```

따름정리 12.3은 완전성에서 따라 나온다.

```lean
example (h₁ : HasType Γ e A) (h₂ : HasType Γ e B) :
    A = B := by
  have k := (infer_complete h₁).symm.trans (infer_complete h₂)
  injection k
```

*12.5.* 성공하지 않는다. 평가는 else 가지를 택하지만 추론은 두 가지를 모두 검사한다. then 가지의 화살표 타입과 else 가지의 타입 $`\mathsf{bool}`이 다르므로 결과는 `none`이다.

```lean
theorem mixedBranches :
    infer [] (.ite (.lit false) (.lam .bool (.var 0))
      (.lit true)) = none :=
  rfl
```

*12.6.* 결과는 역시 `none`이다. 한 평가 경로가 어디서 끝나는지 알아도 소용이 없다. 정적 규칙은 두 가지 모두 같은 타입이기를 요구하기 때문이다. 예 12.1과 12.2의 계산도 같은 방법으로 확인한다.

```lean
example :
    infer [] (.ite (.lit true) (.lit false)
      (.lam .bool (.var 0))) = none := rfl

example :
    infer [] (.lam .bool (.var 0))
      = some (.arr .bool .bool) := rfl

example :
    infer [] (.app (.lit true) (.lit false)) = none := rfl

end STLC
```

*더 읽을거리 · 검사, 추론, 타입 가능성.* Mimram §4.1.6은 세 문제를 구별한다. 타입 검사($`t`가 타입 $`A`를 가지는가?), 타입 추론($`t`의 타입을 찾아라), 타입 가능성($`t`가 어떤 타입을 가지는가?)이다. 람다 추상에 주석이 있으면 세 문제 모두 구조적 재귀 하나로 판정된다. Nederpelt와 Geuvers §§2.7–2.8은 같은 문제를 Church식과 Curry식 $`\lambda{\to}`에 대해 다룬다. Curry식처럼 주석이 없으면 추론은 매개변수의 타입을 만들어 내야 하고, $`\lambda x.\,x` 같은 항은 타입을 무한히 많이 가진다. 표준적인 해법은 미지의 타입 사이의 등식을 모아 단일화로 푸는 것이다. 19장은 타입 검사에 계산이 필요할 수 있는 의존 타입에 대해 알고리즘과 선언적 규칙의 비교로 돌아온다.

# 출처와 형식화
%%%
tag := "ch12-s5"
number := false
%%%

추론 함수는 Mimram, *Program = Proof*(2026-12-03 편집본) §4.1.6과 Nederpelt–Geuvers §§2.7–2.8에 있는 Church식 단순 타입 람다 계산의 표준 알고리즘이다. [Mimram, §4.1.6, 178쪽](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=178) · [Nederpelt–Geuvers 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [TAPL 목차](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *정의 12.1.* Mimram §4.1.6. Lean으로 검사됨(연습문제 12.1).
* *예 12.1–12.3.* 이 책에서 정식화했다. Lean으로 검사됨(연습문제 12.5와 12.6).
* *정리 12.1과 12.2.* 이 책에서 정식화했다. Mimram §4.1.6과 비교하라. Lean으로 검사됨(연습문제 12.2–12.4).
* *따름정리 12.3.* Mimram 정리 4.1.6.1, 타입의 유일성, TAPL §9.3. Lean으로 검사됨.
