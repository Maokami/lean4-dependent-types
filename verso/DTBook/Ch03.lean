import VersoManual
import DTBook.Disclosure
import DTBook.Lang.SimpleMeta
import DTBook.Demo.Ch03
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Type Safety" =>
%%%
tag := "ch03"
file := "chapter-03"
number := false
%%%

:::chapterGuide
*In this chapter.* Prove canonical forms, progress, and preservation so closed well-typed terms never reach a stuck term, and prove normalization by a logical relation.

*Prerequisites.* Chapter 2 (functions, simultaneous substitution, and simple typing).

*Next.* Chapter 4 opens Part 2 with unified syntax, universes, and computation inside types.
:::

*Lean 4* · [DTBook.Demo.Ch03](lean/Ch03.html) (canonical forms, safety, normalization) · [DTBook.Lang.SimpleMeta](lean/SimpleMeta.html) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [stuck term](glossary/index.html#term-stuck-term)
  * `Stuck t`
  * Term that is neither a value nor able to take a step
  * [§3.1](chapter-03/index.html#ch03-v2-s1)
*
  * [canonical form](glossary/index.html#term-canonical-form)
  * `canonical_arr`
  * Shape forced on a closed value by its type (`lit` for `Bool`, `lam` for `→`)
  * [§3.3](chapter-03/index.html#ch03-v2-s3)
*
  * [progress](glossary/index.html#term-progress)
  * `Value t ∨ ∃ u, Step t u`
  * Closed well-typed terms are values or can step
  * [§3.4](chapter-03/index.html#ch03-v2-s4)
*
  * [preservation](glossary/index.html#term-preservation)
  * `HasType Γ u A`
  * Stepping a well-typed term preserves its type in the same context
  * [§3.5](chapter-03/index.html#ch03-v2-s5)
*
  * [type safety](glossary/index.html#term-type-safety)
  * `¬ Stuck u`
  * Progress + preservation across multi-step paths `Steps t u`
  * [§3.6](chapter-03/index.html#ch03-v2-s6)
*
  * [logical relation](glossary/index.html#term-logical-relation)
  * $`\mathrm{Good}_A(t)`
  * Type-indexed reducibility predicate proving weak normalization
  * [§3.8](chapter-03/index.html#ch03-v2-s8)
:::

Can a closed call with a type get stuck? When we run the signal inverter, each step gives a new expression whose type must still permit its use. Progress and preservation give type safety, and an optional argument shows that a closed typed term can reach a value.

# 3.1 Stuck Terms
%%%
tag := "ch03-v2-s1"
number := false
%%%

The terms of Part 1 are Boolean literals, conditionals, variables, abstractions and applications. A variable is a de Bruijn index $`\#i`, and an abstraction $`\lambda x.\,b` carries no type annotation. The types are $`\mathsf{Bool}` and the arrows $`A\to B`. The values are the literals and the abstractions, whatever an abstraction's body contains. Execution is call by value: the rules of Chapters 1 and 2 run a condition before a branch is chosen, a function before its argument, and apply β only to a value.

$$`\dfrac{c\to_v c'}{\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ \mathsf{if}\,c'\,\mathsf{then}\,t\,\mathsf{else}\,e}\;\textsf{If-Cond}`

$$`\dfrac{}{\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ e}\;\textsf{If-False}`

$$`\dfrac{f\to_v f'}{f\,a\to_v f'\,a}\;\textsf{App-Fun}\qquad\dfrac{v\ \text{value}\qquad a\to_v a'}{v\,a\to_v v\,a'}\;\textsf{App-Arg}\qquad\dfrac{v\ \text{value}}{(\lambda x.\,b)\,v\to_v b[v/x]}\;\beta`

The typing judgment of Definition 2.2 has five rules. The premise $`(\#i:A)\in\Gamma` of Var says that position $`i` of the context $`\Gamma` holds $`A`.

$$`\dfrac{}{\Gamma\vdash b:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{(\#i:A)\in\Gamma}{\Gamma\vdash\#i:A}\;\textsf{Var}\qquad\dfrac{\Gamma\vdash c:\mathsf{Bool}\quad\Gamma\vdash t:A\quad\Gamma\vdash e:A}{\Gamma\vdash\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e:A}\;\textsf{If}`

$$`\dfrac{\Gamma,x{:}A\vdash b:B}{\Gamma\vdash\lambda x.\,b:A\to B}\;\textsf{Lam}\qquad\dfrac{\Gamma\vdash f:A\to B\quad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B}\;\textsf{App}`

*Definition (Stuck term).* A term is *stuck* if it is not a value and no step starts from it. In Lean, with `Value` and `Step` from the shared module `DTBook/Lang/Simple.lean`:

```lean
namespace Simple

def Stuck (t : Tm) : Prop :=
  ¬ Value t ∧ ∀ u, ¬ Step t u
```

The first half separates a stuck term from a finished one, the second from one that can go on.

*Example 3.1.* The term $`\mathsf{true}\,\mathsf{true}` is stuck: App-Fun and App-Arg need a step of the literal $`\mathsf{true}`, which has none, and β needs an abstraction. The variable $`\#0` is stuck as well, since no rule mentions a variable.

The code writes constructors with a leading dot: where a `Tm` is expected, `.app f a` and `.lit true` mean `Tm.app f a` and `Tm.lit true`, and where a proof of `Step` is expected, `.appArg` means `Step.appArg`. Lean looks the name up in the namespace of the type the position expects, so the notation works only when that type is known; otherwise the full name, as in Chapters 1 and 2, must be written.

```lean
theorem true_true_stuck :
    Stuck (.app (.lit true) (.lit true)) := by
  apply And.intro
  · intro h
    cases h
  · intro u h
    cases h with
    | appFun h => cases h
    | appArg _ h => cases h

theorem var_stuck : Stuck (.var 0) := by
  apply And.intro
  · intro h
    cases h
  · intro u h
    cases h
```

`apply And.intro` splits the conjunction into its two goals. In the second goal of the first proof the step `h` can only be `appFun` or `appArg`, each needing a step of a literal, and `cases` finds that no constructor of `Step` provides one.

Chapter 1 said that a term to which no rule applies has nothing left to compute. That holds for the literals and conditionals of that chapter, where every term without a step is a literal. With applications it is false: $`\mathsf{true}\,\mathsf{true}` has no step and is an error, not a result. An execution that ends in a value is finished, and one that ends in a stuck term has gone wrong. Typing is meant to exclude the second ending.

A type checker looks at a program before it runs. An execution is a path $`t_0\to_v t_1\to_v\cdots`, and the check looked at $`t_0` only. The later terms were checked by nobody, and they are not pieces of $`t_0`: β puts an argument in place of a variable, so $`t_1` can contain a term that never occurred in $`t_0`. Two questions follow: does a checked, unfinished term always have a next step, and does the next term pass the check again? The first is *progress* and the second is *preservation*. Progress (Theorem 3.2) reads: if a closed term has a type, then it is a value or it takes a step. Preservation (Theorem 3.3) reads: if a term has type $`A` in a context and takes a step, then the result also has type $`A` in that context. Types need not be unique; the claim is that the type already derived for the start survives. Together they give Corollary 3.4, *type safety*: no term reached in finitely many steps from a closed typed term is stuck. By preservation every term on the path is closed with the type of the first, and by progress a closed term with a type is not stuck. Progress asks for the empty context; preservation holds in every context.

:::figureDiagram "ch03-safety-chain"
Progress and Preservation along a finite execution path `t₀ →ᵥ t₁ →ᵥ … →ᵥ v`, reinforced by the logical relation `Good_A` for termination and bounded by the Part 1 expressiveness wall.
:::

# 3.2 Local Definitions with let
%%%
tag := "ch03-v2-s2"
number := false
%%%

To follow types along an execution we want a program in which one computation feeds another. Chapter 2 ran $`\mathsf{flip}\,m`, with the input line $`m=\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}` inside the application. A programmer would rather compute $`m`, call the answer $`s`, and flip $`s`. Such a local name needs no new construct.

*Abbreviation (let).* $`\mathsf{let}\ x=a\ \mathsf{in}\ t` stands for $`(\lambda x.\,t)\,a`. It is not a constructor of the term type. In Lean it is a function, `letIn a t = .app (.lam t) a`, and the bound variable $`x` is the index $`\#0` of $`t`.

*Example 3.2.* Let $`\mathsf{flipLet}=\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s`, whose body is $`\mathsf{flip}\,\#0`. We run it with the rules we already have, App-Arg and β, and record beside each term not the value but the type.

$$`\begin{aligned}\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s\ &\to_v\ \mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s&&\text{(App-Arg, If-False inside }m\text{)}\\&\to_v\ \mathsf{flip}\,\mathsf{true}&&(\beta)\\&\to_v\ \mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}&&(\beta)\\&\to_v\ \mathsf{false}&&(\textsf{If-True})\end{aligned}`

All five terms have type $`\mathsf{Bool}` in the empty context. What changes from term to term is the type of the parts:

:::table +header
*
  * Term
  * Type
  * Types of its parts
*
  * $`\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s`
  * $`\mathsf{Bool}`
  * $`m:\mathsf{Bool}`; the body $`\mathsf{flip}\,s:\mathsf{Bool}` under $`s{:}\mathsf{Bool}`
*
  * $`\mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s`
  * $`\mathsf{Bool}`
  * $`\mathsf{true}:\mathsf{Bool}`; the same body
*
  * $`\mathsf{flip}\,\mathsf{true}`
  * $`\mathsf{Bool}`
  * $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`; $`\mathsf{true}:\mathsf{Bool}`
*
  * $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}`
  * $`\mathsf{Bool}`
  * $`\mathsf{true}:\mathsf{Bool}`; $`\mathsf{false}:\mathsf{Bool}`; $`\mathsf{true}:\mathsf{Bool}`
*
  * $`\mathsf{false}`
  * $`\mathsf{Bool}`
  * none
:::

The body of the first two terms is typed under an assumption, so an open term sits inside a closed one, and $`\mathsf{flip}` is gone after β. The type of the whole stays the same while the shape of its derivation changes at every step. Section 3.5 shows how each new derivation is built from the old one.

The execution rules of the abbreviation are derived from App-Arg and β, and its typing rule from Lam and App; the computation above already used the former. For typing, Lam turns a derivation of $`\Gamma,x{:}A\vdash t:B` into one of $`\Gamma\vdash\lambda x.\,t:A\to B`, and App applies that to a derivation of $`\Gamma\vdash a:A`:

$$`\dfrac{\Gamma\vdash a:A\qquad\Gamma,x{:}A\vdash t:B}{\Gamma\vdash\mathsf{let}\ x=a\ \mathsf{in}\ t:B}\;\textsf{Let}`

Read Let as: if (1) $`a` has type $`A` and (2) the body $`t` has type $`B` when $`x` is some element of $`A`, then the whole has type $`B`. The body is checked once, for an arbitrary $`x`, so it covers whatever $`a` computes to.

For execution, $`\lambda x.\,t` is a value, so App-Fun never applies and the argument runs first. App-Arg and β give two derived rules:

$$`\dfrac{a\to_v a'}{\mathsf{let}\ x=a\ \mathsf{in}\ t\ \to_v\ \mathsf{let}\ x=a'\ \mathsf{in}\ t}\;\textsf{Let-Arg}\qquad\dfrac{v\ \text{value}}{\mathsf{let}\ x=v\ \mathsf{in}\ t\ \to_v\ t[v/x]}\;\textsf{Let-}\beta`

Each derived rule is one line in Lean, the derivation written as constructors:

```lean
def letIn (a t : Tm) : Tm := .app (.lam t) a

theorem letIn_typed (ha : HasType Γ a A)
    (ht : HasType (A :: Γ) t B) :
    HasType Γ (letIn a t) B :=
  .app (.lam ht) ha

theorem Step.letArg (s : Step a a') :
    Step (letIn a t) (letIn a' t) :=
  .appArg .lam s

theorem Step.letVal (hv : Value v) :
    Step (letIn v t) (inst t v) :=
  .beta hv
```

In `letIn_typed`, `.lam ht` is Lam and the outer `.app … ha` is App; in `Step.letArg`, the argument `.lam` proves `Value (.lam t)`.

# 3.3 Shapes of Values
%%%
tag := "ch03-v2-s3"
number := false
%%%

The proof of progress has to decide what to do with a value. When the condition of a conditional has reached a value, that value has type $`\mathsf{Bool}`, and when the function of an application has reached a value, that value has an arrow type; in each case we need to know which values can have such a type. Lemma 1.2 said that a literal has no step; this lemma gives the shape of a value from its type.

*Lemma 3.1 (Canonical forms).* Let $`v` be a closed value. (1) If $`\vdash v:\mathsf{Bool}`, then $`v` is $`\mathsf{true}` or $`\mathsf{false}`. (2) If $`\vdash v:A\to B`, then $`v=\lambda x.\,b` for some $`b`.

*Proof.* A value is a literal or an abstraction. The only rule that types a literal is Lit, and its type is $`\mathsf{Bool}`; the only rule that types an abstraction is Lam, and its type is an arrow. For (1): a literal is a literal, and an abstraction cannot have the type $`\mathsf{Bool}`. For (2): a literal cannot have an arrow type, and an abstraction is an abstraction. $`\square`

The proof uses that each form of term has exactly one typing rule, which Part 2 loses: a conversion rule can end any derivation, and its canonical forms need an inversion lemma first (Chapter 5, Section 5.8). The proof does not use that the context is empty, and the Lean statement in Section 3.6 holds in every context; closedness matters in progress, where a variable has a type but is not a value.

# 3.4 Progress
%%%
tag := "ch03-v2-s4"
number := false
%%%

Before proving the theorems, we look at what they guard. A tempting simplification of the rule If asks nothing of the false branch except that it have some type, since only one branch runs and the true branch already names the type of the result:

$$`\dfrac{\Gamma\vdash c:\mathsf{Bool}\quad\Gamma\vdash t:A\quad\Gamma\vdash e:B}{\Gamma\vdash\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e:A}\;\textsf{If-Type-Then}`

The new rule agrees with If whenever both branches have the same type, so every derivation of Part 1 is still a derivation. The companion file `DTBook/Demo/Ch03.lean` defines `HasThen`, a copy of `HasType` with this one rule changed, and proves `ofHasType`, which maps each derivation of `HasType` to one of `HasThen`:

```lean
namespace Mistaken

example (hc : HasThen Γ c .bool) (ht : HasThen Γ t A)
    (he : HasThen Γ e B) :
    HasThen Γ (.ite c t e) A :=
  HasThen.ite hc ht he
```

*Example 3.3.* Let $`g=(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}`. By If-Type-Then the conditional has type $`\mathsf{Bool}\to\mathsf{Bool}`, the type of its true branch $`\mathsf{flip}`, and $`\mathsf{true}:\mathsf{Bool}`, so App gives $`g:\mathsf{Bool}`. Running $`g` selects the false branch inside the function position:

$$`(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}\ \to_v\ \mathsf{true}\,\mathsf{true}`

The result is stuck by Example 3.1. The first step already lost the type that the derivation promised: the conditional had type $`\mathsf{Bool}\to\mathsf{Bool}`, but its result $`\mathsf{true}` has no such type. The term $`g` itself has a step, so it is no counterexample to progress; the mistaken rule breaks preservation first, and the stuck term at the end of the path is the damage. Lean checks the typing, the path and the lost type:

```lean
def g : Tm :=
  .app (.ite (.lit false) flipBit (.lit true)) (.lit true)

theorem g_typed : HasThen [] g .bool :=
  .app (.ite .lit (ofHasType flipBit_typed) .lit) .lit

theorem g_runs :
    Steps g (.app (.lit true) (.lit true)) :=
  .head (.appFun .iteFalse) .refl

theorem conditional_loses_its_type :
    HasThen [] (.ite (.lit false) flipBit (.lit true))
        (.arr .bool .bool) ∧
      Step (.ite (.lit false) flipBit (.lit true))
        (.lit true) ∧
      ¬ HasThen [] (.lit true) (.arr .bool .bool) :=
  ⟨.ite .lit (ofHasType flipBit_typed) .lit, .iteFalse,
    fun h => nomatch h⟩

end Mistaken
```

`Steps g u` is a finite execution from `g` to `u`, defined in Section 3.6. The mistaken rule keeps every correct derivation and adds new ones, wrong only on programs whose branches have different types; the rule If rules them out, so whichever branch runs, the result has the promised type.

*Theorem 3.2 (Progress).* If $`\vdash t:A`, then $`t` is a value, or $`t\to_v u` for some $`u`.

*Proof strategy.* Induct on the closed typing derivation $`\vdash t : A` (in Lean, generalize to arbitrary $`\Gamma` with $`h_\Gamma : \Gamma = [\,]` so `induction` does not lose the empty-context index). Open variables vanish against $`\Gamma = [\,]`, values (`Lit`, `Lam`) finish immediately, and eliminations (`If`, `App`) split each subterm's induction hypothesis into congruence steps versus canonical-form values (Lemma 3.1).

*Proof.* By induction on the derivation of $`\vdash t:A`. Every rule except Lam has its premises in the same context as its conclusion, so the induction hypotheses speak about the empty context again. Lam needs none, since an abstraction is a value.

*Case Var.* The premise $`(\#i:A)\in[\,]` claims an assumption in the empty context, which is false. The case cannot occur.

*Cases Lit and Lam.* A literal and an abstraction are values.

*Case If.* The term is $`\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e` with $`\vdash c:\mathsf{Bool}`. By the induction hypothesis for $`c`, either $`c\to_v c'` and If-Cond steps the conditional, or $`c` is a value. In the second case $`c` has type $`\mathsf{Bool}`, so by Lemma 3.1 it is $`\mathsf{true}` or $`\mathsf{false}`, and If-True or If-False steps the conditional.

*Case App.* The term is $`f\,a` with $`\vdash f:A\to B` and $`\vdash a:A`. By the induction hypothesis for $`f`, either $`f\to_v f'` and App-Fun steps the application, or $`f` is a value. Then use the hypothesis for $`a`: either $`a\to_v a'` and App-Arg steps the application, or $`a` is a value too. Now $`f` is a closed value of an arrow type, so by Lemma 3.1 it is an abstraction $`\lambda x.\,b`, and β steps the application. $`\square`

The order of the rules is the order of the case analysis: a step names a congruence rule, and a value names a computation rule once Lemma 3.1 has fixed its shape.

# 3.5 Preservation
%%%
tag := "ch03-v2-s5"
number := false
%%%

*Theorem 3.3 (Preservation).* If $`\Gamma\vdash t:A` and $`t\to_v u`, then $`\Gamma\vdash u:A`.

*Proof strategy.* Induct on the step derivation $`t \to_v u` while keeping $`\Gamma` and $`A` arbitrary. Because simple typing is syntax-directed (one typing rule per term constructor), each step rule uniquely determines which typing premise to invert, and the $`\beta` case invokes single-variable substitution (`HasType.inst`, Theorem 2.3).

*Proof.* By induction on the derivation of $`t\to_v u`, for all $`\Gamma` and $`A`. In each case we invert the typing derivation of $`t`: since each form of term has one typing rule, the form of $`t` fixes the last rule of the derivation.

*Cases If-True and If-False.* The derivation of $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,t\,\mathsf{else}\,e:A` ends in If, so it contains $`\Gamma\vdash t:A`, the result. For If-False the premise on $`e` is the one we need.

*Case If-Cond.* The derivation has $`\Gamma\vdash c:\mathsf{Bool}`. The induction hypothesis for $`c\to_v c'` gives $`\Gamma\vdash c':\mathsf{Bool}`, and If with the unchanged branches rebuilds a derivation.

*Cases App-Fun and App-Arg.* The same: the derivation ends in App, the induction hypothesis keeps the type of the part that stepped, and App rebuilds the derivation.

*Case β.* The term is $`(\lambda x.\,b)\,v` and the result is $`b[v/x]`. The derivation ends in App, with $`\Gamma\vdash\lambda x.\,b:A'\to A` and $`\Gamma\vdash v:A'`. The first ends in Lam, so $`\Gamma,x{:}A'\vdash b:A`. Theorem 2.3, in its single-variable form `HasType.inst`, gives $`\Gamma\vdash b[v/x]:A`. $`\square`

The case β is the only one that needs more than the induction hypothesis: the derivation of the body is about a variable $`x` of type $`A'`, the result has an argument in its place, and a theorem about substitutions is what is missing. The proof never used that $`v` is a value; that condition belongs to execution. We induct on the step, where TAPL (§8.3) inducts on the typing derivation; the step fixes which inversion is needed.

*Example 3.4.* Preservation promises a derivation of $`\mathsf{Bool}` for each term of Example 3.2 and says how to build it from the previous one. Let $`D_\mathsf{flip}` be Chapter 2's derivation of $`\Gamma\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`, valid in every context. The derivation for the first term is

$$`\dfrac{\dfrac{\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash m:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

The first step, Let-Arg, is the case App-Arg: the induction hypothesis replaces the derivation for $`m` by one for $`\mathsf{true}`, which is Lit.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

The second step, Let-β, is the case β, and the new derivation is not a subtree of the old one. Theorem 2.3 replaces the leaf Var in the derivation of $`s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}` by the derivation of $`\vdash\mathsf{true}:\mathsf{Bool}`:

$$`\dfrac{D_\mathsf{flip}\qquad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}}{\vdash\mathsf{flip}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{App}`

The third step is β again. Inverting the last derivation exposes a derivation of $`x{:}\mathsf{Bool}\vdash\mathsf{if}\,x\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}`, and Theorem 2.3 with $`x\mapsto\mathsf{true}` turns the leaf for $`x` into a Lit. The last step, If-True, takes the premise for the true branch.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}`

Five derivations, one type, each from the previous one by one case of the proof.

# 3.6 Lean: Disjunctions, Existentials and Execution Paths
%%%
tag := "ch03-v2-s6"
number := false
%%%

Progress concludes that $`t` is a value *or* it has a step, and the step is witnessed by a term: the connectives are `∨` and `∃`. Chapter 2 built evidence for `∧` and `∃` with `⟨_, _⟩`. This section takes such evidence apart, builds evidence for `∨`, and proves the theorems of Sections 3.3–3.5, after the one definition they still need, the finite executions $`t\to_v^{*}u`.

The shared module defines them as an inductive predicate, a reflexive–transitive closure of `Step` written out by hand. The declaration reads

```
inductive Steps : Tm → Tm → Prop where
  | refl : Steps a a
  | head : Step a b → Steps b c → Steps a c
```

and two examples restate its constructors:

```lean
example : Steps a a := .refl

example (s : Step a b) (rest : Steps b c) :
    Steps a c :=
  .head s rest
```

Every term reaches itself in zero steps, and if $`a` steps to $`b` and $`b` reaches $`c`, then $`a` reaches $`c`. We define the closure directly: a proof about paths is then an induction with one case per constructor, and with the step first in `head`, induction peels off the first step, as preservation needs. Lean's core library has no such closure (Mathlib's `Relation.ReflTransGen` is the same idea, but this book imports no Mathlib). Appending two paths is `Steps.trans` in the companion file.

Evidence for a disjunction is `Or.inl h`, with `h` proving the left side, or `Or.inr h` for the right. It is *eliminated* by cases: `rcases h with p | q` splits `h : P ∨ Q` into two goals, one with `p : P` and one with `q : Q`. The pattern `⟨u, s⟩` splits `h : ∃ u, Step t u` into a witness `u` and the evidence `s : Step t u`, and patterns nest, as in `rcases ih with v | ⟨u, s⟩`. The tactic `obtain pattern := proof` is `rcases` for a proof term. In `obtain ⟨b, rfl⟩ := canonical_bool v hc` the proof is `∃ b, v = .lit b`, and `rfl` *substitutes* the equation everywhere, so that `v` disappears in favour of `.lit b`. It needs a variable on one side of the equation, and `rcases` reports an error if neither side is one.

Canonical forms need no induction. A value is a literal or an abstraction, and in the impossible combination the typing derivation has no constructor that fits, which `cases h` finds. The proof for arrow types, `canonical_arr`, is the same with the roles exchanged and is in the companion file:

```lean
theorem canonical_bool (hv : Value v)
    (h : HasType Γ v .bool) : ∃ b, v = .lit b := by
  cases hv with
  | lit => exact ⟨_, rfl⟩
  | lam => cases h
```

Progress needs a trick from Section 6.7 of the Hitchhiker's Guide. `induction h` for `h : HasType [] t A` fails, since `[]` is an argument of `HasType` and not a variable. We prove the statement for an arbitrary `Γ` with a hypothesis `hΓ : Γ = []`, and the theorem for `[]` follows by `rfl`. Because `hΓ` mentions `Γ`, induction carries it into every case, so each induction hypothesis reads `Γ = [] → …`. The pattern `@ite Γ c t A e hc _ _ ihc _ _` names the implicit arguments `Γ c t A e`, the three premises, and the induction hypotheses that the induction tactic adds, of which `ihc` is the one for the condition. The proof is

```lean
theorem progress_aux (h : HasType Γ t A) (hΓ : Γ = []) :
    Value t ∨ ∃ u, Step t u := by
  induction h with
  | lit => exact .inl .lit
  | lam _ _ => exact .inl .lam
  | var hl =>
    subst_vars
    cases hl
  | @ite Γ c t A e hc _ _ ihc _ _ =>
    rcases ihc hΓ with v | ⟨c', s⟩
    · obtain ⟨b, rfl⟩ := canonical_bool v hc
      cases b
      · exact .inr ⟨_, .iteFalse⟩
      · exact .inr ⟨_, .iteTrue⟩
    · exact .inr ⟨_, .iteCond s⟩
  | @app Γ f A B a hf ha ihf iha =>
    rcases ihf hΓ with vf | ⟨f', s⟩
    · rcases iha hΓ with va | ⟨a', s⟩
      · obtain ⟨b, rfl⟩ := canonical_arr vf hf
        exact .inr ⟨_, .beta va⟩
      · exact .inr ⟨_, .appArg vf s⟩
    · exact .inr ⟨_, .appFun s⟩

theorem progress (h : HasType [] t A) :
    Value t ∨ ∃ u, Step t u :=
  progress_aux h rfl
```

In the case Var the goal and the evidence are

```
hl : Lookup Γ✝ i✝ A✝
hΓ : Γ✝ = []
⊢ Value (Tm.var i✝) ∨ ∃ u, Step (Tm.var i✝) u
```

where ✝ marks a name that Lean generated and the proof cannot mention. `subst_vars` replaces each variable that a hypothesis `x = e` or `e = x` equates with an expression, here `Γ✝` by `[]`, and removes the hypothesis. It cannot substitute an equation between two non-variables, such as `[] = A :: Γ`, which `cases` or `simp at` closes instead. Afterwards the state is

```
hl : Lookup [] i✝ A✝
⊢ Value (Tm.var i✝) ∨ ∃ u, Step (Tm.var i✝) u
```

A `Lookup` in the empty context has no constructor, so `cases hl` closes the goal: this is the paper case Var. In the case If, the first alternative of `rcases ihc hΓ` carries `v : Value c`, and after `obtain ⟨b, rfl⟩` the condition is a literal:

```
hc : HasType Γ (Tm.lit b) Ty.bool
v : Value (Tm.lit b)
⊢ Value ((Tm.lit b).ite t e) ∨ ∃ u, Step ((Tm.lit b).ite t e) u
```

`cases b` splits it into `true`, which uses `iteTrue`, and `false`, which uses `iteFalse`. In `⟨_, .iteFalse⟩` the underscore is the witness, which Lean reads off the step.

Preservation is an induction on the step. The type `A` must be generalized, because the induction hypothesis is used at the type of a part (`Bool` for a condition), not of the whole. Each case inverts the typing derivation with `cases h with | ite hc ht he => …`, which names its premises:

```lean
theorem preservation (s : Step t u)
    (h : HasType Γ t A) : HasType Γ u A := by
  induction s generalizing Γ A with
  | iteCond _ ih =>
    cases h with
    | ite hc ht he => exact .ite (ih hc) ht he
  | iteTrue =>
    cases h with
    | ite _ ht _ => exact ht
  | iteFalse =>
    cases h with
    | ite _ _ he => exact he
  | appFun _ ih =>
    cases h with
    | app hf ha => exact .app (ih hf) ha
  | appArg _ _ ih =>
    cases h with
    | app hf ha => exact .app hf (ih ha)
  | beta _ =>
    rename_i v b hv
    cases h with
    | app hf ha =>
      cases hf with
      | lam hb => exact ha.inst hb
```

The arm `beta` is the paper case β. The constructor `Step.beta : Value v → Step (.app (.lam b) v) (inst b v)` has two implicit arguments, `b` and `v`, which an `induction … with` arm does not name; Lean shows them as `b✝` and `v✝`. The goal reads

```
v✝ b✝ : Tm
a✝ : Value v✝
h : HasType Γ (b✝.lam.app v✝) A
⊢ HasType Γ (inst b✝ v✝) A
```

and `rename_i v b hv` names the last three inaccessible hypotheses of the context, in the order in which they appear, `v✝`, `b✝` and `a✝`:

```
v b : Tm
hv : Value v
h : HasType Γ (b.lam.app v) A
⊢ HasType Γ (inst b v) A
```

Counting matters: `rename_i b v` would name `b✝` and the evidence `a✝` and leave `v✝` anonymous. Inversion then gives `ha : HasType Γ v A'` and `hb : HasType (A' :: Γ) b A`, and `ha.inst hb` is Theorem 2.3, `HasType.inst`, proved in `Lang/SimpleMeta.lean`.

Preservation along a path is an induction on `Steps` with the two cases of the definition. For `head`, the step `s` comes first and `ih` is about the rest of the path:

```lean
theorem reachableType (hs : Steps t u)
    (h : HasType Γ t A) : HasType Γ u A := by
  induction hs with
  | refl => exact h
  | head s _ ih => exact ih (preservation s h)
```

The example path of Section 3.2 and its type are

```lean
def flipLet : Tm :=
  letIn m (.app flipBit (.var 0))

theorem flipLet_typed : HasType [] flipLet .bool :=
  letIn_typed m_typed (.app flipBit_typed (.var .here))

theorem flipLet_runs : Steps flipLet (.lit false) :=
  .head (.letArg .iteFalse)
    (.head (.letVal .lit)
      (.head (.beta .lit) (.head .iteTrue .refl)))

example : HasType [] (.lit false) .bool :=
  reachableType flipLet_runs flipLet_typed

example : HasType []
    (letIn (.lit true) (.app flipBit (.var 0))) .bool :=
  preservation (.letArg .iteFalse) flipLet_typed
```

Each `.head` is one line of the hand computation, and Lean computes the substitution itself. The first `example` gives the type of the end of the path from the type of the start, the second does the same for one step.

Safety needs two more tools. `simp [Stuck] at hstuck` rewrites the hypothesis instead of the goal and unfolds `Stuck`; if the result is `False` it closes the goal, and if nothing changes it reports an error:

```lean
theorem safety (hs : Steps t u)
    (h : HasType [] t A) : ¬ Stuck u := by
  intro hstuck
  simp [Stuck] at hstuck
  obtain ⟨hnv, hns⟩ := hstuck
  rcases progress (reachableType hs h) with hv | ⟨w, st⟩
  · exact hnv hv
  · exact hns w st
```

The hypothesis becomes `hstuck : ¬Value u ∧ ∀ (u_1 : Tm), ¬Step u u_1`, and `hnv` refutes a value while `hns` refutes a step. A shorter proof lets `simp_all` do the bookkeeping. After `rcases` there are two goals, both `False`:

```
hstuck : Stuck u
hv : Value u
⊢ False
```

```
hstuck : Stuck u
w : Tm
st : Step u w
⊢ False
```

`simp_all [Stuck]` simplifies every hypothesis and the goal, each with the help of the others, and unfolds the definition it is given. In the first goal `hv` turns the `Value u` of `Stuck u` into `True`, which makes the hypothesis false; in the second the step `st` contradicts `hns`. The combinator `tac₁ <;> tac₂` runs `tac₂` on every goal that `tac₁` leaves, so one call closes both:

```lean -keep
example (hs : Steps t u) (h : HasType [] t A) :
    ¬ Stuck u := by
  intro hstuck
  rcases progress (reachableType hs h) with
    hv | ⟨w, st⟩ <;> simp_all [Stuck]
```

When `simp_all` fails, its message does not say which hypothesis was at fault, so the long form above is the theorem.

The companion file and the solutions also use `refine`. The tactic `refine ⟨e₁, ?_⟩` supplies a term with holes written `?_`; Lean checks the parts that are given and returns each hole as a new goal, in order. So `refine ⟨?_, ?_⟩` splits the goal `P ∧ Q` into the goals `P` and `Q`.

# 3.7 Safety and Its Limits
%%%
tag := "ch03-v2-s7"
number := false
%%%

*Corollary 3.4 (Type safety).* If $`\vdash t:A` and $`t\to_v^{*}u`, then $`u` is not stuck: it is a value or it takes a step.

*Proof.* By induction on the path, with the empty path keeping the derivation and a path that begins with a step applying Theorem 3.3 first, we get $`\vdash u:A`. Theorem 3.2 applies to $`u`. $`\square`

The Lean version is `safety` of Section 3.6, with `¬ Stuck u` for “a value or a step”. Section 9.6 of the Hitchhiker's Guide checks for WHILE that a configuration is final exactly when the statement is `skip`, so that no rule was forgotten; here each case of progress found a rule.

The corollary says that a term reached by finitely many steps is not stuck, and no more. It does not say that the path ends: for the fragment of this chapter it does, by Section 3.8, but that is a separate theorem, and for a language with general recursion (TAPL §11.11) type safety survives and termination does not. Nor does it say that every program that runs well has a type: $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}` runs to $`\mathsf{true}` and has no type, because If asks for one type for both branches.

That requirement has a price, which opens Part 2. The signal reader has two modes: in immediate mode it returns the Boolean $`\mathsf{true}`, and in query mode it returns the function $`\mathsf{flip}`. A function that picks the reply by a mode $`b` would be $`\lambda b.\,\mathsf{if}\,b\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}`, and Part 1 cannot give it any type:

```lean
theorem reader_untypable : ¬ ∃ A, HasType []
    (.lam (.ite (.var 0) (.lit true) flipBit)) A := by
  intro hex
  obtain ⟨A, h⟩ := hex
  cases h with
  | lam h =>
    cases h with
    | ite _ ht he =>
      cases ht
      cases he
```

After `cases` for Lam and for If, the premises are `ht : HasType _ (.lit true) B` and `he : HasType _ flipBit B`. The first forces `B` to be `.bool`, and then `he` gives the abstraction `flipBit` the type `.bool`, for which `cases he` finds no constructor. The reader is not unsafe, only untypable. Section 3.4 shows what dropping the same-type requirement would cost: with If-Type-Then the reader has type $`\mathsf{Bool}\to\mathsf{Bool}`, and the caller $`\mathsf{if}\,(\mathsf{reader}\ \mathsf{false})\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{false}` has type $`\mathsf{Bool}`, yet two steps run it to $`\mathsf{if}\,\mathsf{flip}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{false}`, whose condition is an abstraction:

```lean
namespace Mistaken

def readerTm : Tm :=
  .lam (.ite (.var 0) (.lit true) flipBit)

def callerTm : Tm :=
  .ite (.app readerTm (.lit false)) (.lit true) (.lit false)

theorem callerTm_typed : HasThen [] callerTm .bool :=
  .ite (.app (.lam (.ite (.var .here) .lit
    (ofHasType flipBit_typed))) .lit) .lit .lit

theorem callerTm_runs : Steps callerTm
    (.ite flipBit (.lit true) (.lit false)) :=
  .head (.iteCond (.beta .lit))
    (.head (.iteCond .iteFalse) .refl)

theorem callerTm_stuck :
    Stuck (.ite flipBit (.lit true) (.lit false)) := by
  apply And.intro
  · intro h
    cases h
  · intro u h
    cases h with
    | iteCond h => cases h

end Mistaken
```

So the requirement of one type cannot simply be dropped. What is needed is a reply type that depends on $`b`, so that the true branch is checked against $`\mathsf{Bool}` and the false branch against $`\mathsf{Bool}\to\mathsf{Bool}`. Part 2 builds this type.

*A variable is stuck, and the context decides.* In the context $`[\mathsf{Bool}]`, the variable $`\#0` has type $`\mathsf{Bool}`, and by `var_stuck` it is not a value and has no step; this is why Theorem 3.2 asks for the empty context. Preservation has no such condition.

```lean
example : HasType [.bool] (.var 0) .bool := .var .here
```

*An abstraction is a value even if its body can still step.* The abstraction $`\lambda x.\,m` has the body $`m`, which has a step. Under call by value the abstraction is a value with no step of its own, since no rule runs a body that has not been applied:

```lean
example : Value (.lam m) ∧ ∃ u, Step m u :=
  ⟨.lam, _, .iteFalse⟩
```

So an execution may end at a value that still contains a redex; the body is exposed only when the abstraction is applied.

*The theorem is about this fragment.* Safety was proved for the types, terms and step rules of Part 1 only. In Part 2 the type of a term can mention other terms and a step can change a type, so preservation there needs facts about conversion that this chapter did not use; Chapter 5, Section 5.10, says what is missing.

# 3.8 Going Further (optional): Normalization by a Logical Relation
%%%
tag := "ch03-v2-s8"
number := false
%%%

Safety leaves one possibility open: a closed typed term could take steps forever, never stuck and never finished. In the untyped syntax this happens: $`\Omega=(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)` steps by β to itself, and it has no type, since a derivation would need a type $`A` with $`A=A\to B`. This section proves that every closed typed term reaches a value, which is *weak normalization*, a different theorem from type safety. Mimram's _Program = Proof_, [§4.2.5 “Weak normalization”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193), p. 193, proves it for call by value after TAPL Chapter 12. The relation below adapts his to $`\mathsf{Bool}` and value arguments: typing is a hypothesis of the fundamental theorem, not part of the relation.

*Definition 3.5 (Halting).* A term $`t` *halts* if $`t\to_v^{*}v` for some value $`v`.

The natural attempt is an induction on the typing derivation with the property “if the context is empty, $`t` halts”. The empty context is needed: $`\#0` has type $`\mathsf{Bool}` in the context $`[\mathsf{Bool}]` and does not halt. The induction goes through for literals, abstractions (values halt by the empty path) and conditionals (the condition halts, the type of the value it reaches comes from preservation along the path, its shape from Lemma 3.1, and then a branch follows). It fails at App. The induction hypotheses say that $`f` reaches a value $`\lambda x.\,b` and $`a` reaches a value $`v`. Then $`f\,a\to_v^{*}(\lambda x.\,b)\,v\to_v b[v/x]`, and nothing is known about $`b[v/x]`: it is not a subterm of $`f\,a`, and “halts” says that a function value exists, not that applying it halts. The remedy is a property whose definition carries the missing information. It is defined by recursion on the *type*, and for an arrow type it says what happens when the function is applied. Such a family is a *logical relation*.

*Definition 3.6 (Good terms).* The predicate $`\mathrm{Good}_A` on terms is defined by recursion on the type $`A`:

$$`\begin{aligned}\mathrm{Good}_{\mathsf{Bool}}(t)&\iff t\to_v^{*}b\ \text{for some literal}\ b\\\mathrm{Good}_{A\to B}(t)&\iff t\ \text{halts, and}\ \mathrm{Good}_B(t\,a)\ \text{for every value}\ a\ \text{with}\ \mathrm{Good}_A(a).\end{aligned}`

The recursion is on the type, not on the term: the term $`t\,a` of the second clause is larger than $`t`, but its predicate is $`\mathrm{Good}_B`, and $`B` is smaller than $`A\to B`. The arrow clause quantifies over good *values* only, since under call by value an argument is used after it has reached a value. The companion file defines `Halts` and `Good`, and Lean checks that the clauses above are definitional equalities:

:::annotatedFormula
Anatomy of the Call-by-Value Logical Relation $`\mathrm{Good}_{A \to B}(t)`

$$`\mathrm{Good}_{A \to B}(t) \;\iff\; \underbrace{\mathrm{Halts}\ t}_{\text{1. operator halts}} \;\land\; \forall a,\; \underbrace{\mathrm{Value}\ a \land \mathrm{Good}_A(a)}_{\text{2. hereditary value input}} \;\longrightarrow\; \underbrace{\mathrm{Good}_B(t\,a)}_{\text{3. smaller return type } B}`

* *1. Halting base:* ensures $`t` itself evaluates to a value (needed immediately by Lemma 3.7 at arrow types).
* *2. Hereditary value input:* restricts test inputs to values $`a` already satisfying $`\mathrm{Good}_A(a)`, matching call-by-value $`\beta`.
* *3. Well-founded type recursion:* although $`t\,a` is syntactically larger than $`t`, $`B` is structurally smaller than $`A \to B`, making the definition well-founded in Lean without fuel.
:::

```lean
example : Halts t ↔ ∃ v, Steps t v ∧ Value v := Iff.rfl

example : Good .bool t ↔ ∃ b, Steps t (.lit b) := Iff.rfl

example : Good (.arr A B) t ↔ Halts t ∧
    ∀ a, Value a → Good A a → Good B (.app t a) :=
  Iff.rfl
```

*Lemma 3.7 (Good terms halt).* If $`\mathrm{Good}_A(t)`, then $`t` halts. *Proof.* By cases on $`A`. For $`\mathsf{Bool}` a literal is a value; for an arrow type, halting is the first component. $`\square`

*Lemma 3.8 (Closure along paths).* (1) If $`t\to_v^{*}u` and $`\mathrm{Good}_A(u)`, then $`\mathrm{Good}_A(t)`. (2) If $`\mathrm{Good}_A(t)` and $`t\to_v^{*}u`, then $`\mathrm{Good}_A(u)`.

*Proof.* (1) By induction on $`A`. For $`\mathsf{Bool}` prepend the path to the path of $`u`. For an arrow type prepend it again to show that $`t` halts; for a good value $`a`, App-Fun lifts the path to $`t\,a\to_v^{*}u\,a`, and the induction hypothesis for $`B` carries $`\mathrm{Good}_B(u\,a)` back. (2) Take one step $`t\to_v u` and induct on the path. If $`t\to_v^{*}v` for a value $`v`, then $`t` is not a value, since it takes a step, so the path has a first step, and by Theorem 2.4 (determinism) it goes to $`u`; hence $`u\to_v^{*}v`. The rest is as in (1). $`\square`

Direction (2) is where Theorem 2.4 is used. The companion file proves determinism again, privately, because the demo files of Part 1 import only the shared language.

*Theorem 3.9 (Fundamental theorem).* If $`\Gamma\vdash t:A` and the substitution $`\sigma` satisfies $`\mathrm{Good}_B(\sigma(i))` for every assumption $`(\#i:B)\in\Gamma`, then $`\mathrm{Good}_A(t[\sigma])`.

*Proof strategy.* Even though our end goal (Corollary 3.10) concerns closed terms $`\vdash t : A`, the `Lam` rule introduces an open body in $`A :: \Gamma` that will later receive an arbitrary good value $`a`. We therefore prove the open statement simultaneously for all closing substitutions $`\sigma` mapping every variable of $`\Gamma` to a `Good` value, closing the loop via backward/forward path closure (Lemma 3.8).

*Proof.* By induction on the derivation, for all $`\sigma`, since the case Lam changes the substitution.

*Case Var.* $`t[\sigma]=\sigma(i)` is good by the assumption on $`\sigma`.

*Case Lit.* A literal reaches itself.

*Case If.* The condition $`c[\sigma]` reaches a literal $`b`, If-Cond lifts the path to the conditional, and If-True or If-False steps to the branch that $`b` selects. That branch is good by its induction hypothesis, and Lemma 3.8 (1) carries goodness back.

*Case Lam.* $`(\lambda x.\,b)[\sigma]=\lambda x.\,b[\sigma^{\uparrow}]` is a value, so it halts. For a good value $`a`, β gives $`(\lambda x.\,b[\sigma^{\uparrow}])\,a\to_v b[\sigma^{\uparrow}][a/x]=b[a\cdot\sigma]`, where $`a\cdot\sigma` sends $`\#0` to $`a` and $`\#(i+1)` to $`\sigma(i)`: at index $`0` both sides give $`a`, and at index $`i+1` the left side raises $`\sigma(i)` and the single substitution lowers it again. The substitution $`a\cdot\sigma` satisfies the assumption for the context $`A,\Gamma`, so the hypothesis for the body gives $`\mathrm{Good}_B(b[a\cdot\sigma])`, and Lemma 3.8 (1) gives it for the application.

*Case App.* By the induction hypotheses $`f[\sigma]` is good at $`A\to B` and $`a[\sigma]` is good at $`A`. The function reaches a value $`g` and the argument a value $`v`, by Lemma 3.7, and both are good by Lemma 3.8 (2). The arrow clause applied to $`g` and $`v` gives $`\mathrm{Good}_B(g\,v)`, and the path $`f[\sigma]\,a[\sigma]\to_v^{*}g\,a[\sigma]\to_v^{*}g\,v` with Lemma 3.8 (1) gives $`\mathrm{Good}_B(f[\sigma]\,a[\sigma])`. $`\square`

The case App is where the stronger property pays off: the hypothesis for the function now includes what happens when its value is applied to a good argument.

*Corollary 3.10 (Weak normalization).* If $`\vdash t:A`, then $`t` halts.

*Proof.* In the empty context the condition on $`\sigma` is vacuous. Take the identity substitution, which sends $`\#i` to $`\#i`; then $`t[\sigma]=t`, Theorem 3.9 gives $`\mathrm{Good}_A(t)`, and Lemma 3.7 concludes. $`\square`

The Lean proofs are in `DTBook/Demo/Ch03.lean`, with the composition laws of renamings and substitutions that the case Lam uses; the lemmas are `good_halts`, `good_backward` and `good_forward`. The two theorems, as Lean checks them:

```lean
example (h : HasType Γ t A) (σ : Nat → Tm)
    (hσ : ∀ {i B}, Lookup Γ i B → Good B (σ i)) :
    Good A (sub σ t) :=
  fundamental h σ hσ

example (h : HasType [] t A) : Halts t := normalize h

example : Halts flipLet := normalize flipLet_typed

end Simple
```

:::disclosure
Lean 4 formalization · `Simple.normalize`

The companion module `DTBook.Demo.Ch03` formalizes the logical relation `Good`, the fundamental theorem `fundamental`, and normalization `normalize`. [View full proof](lean/Ch03.html#normalize).
:::

The last example is Example 3.2 once more: we ran $`\mathsf{flipLet}` by hand, and the theorem says that it halts without running it. The theorem gives no bound on the number of steps, and the value reached may be an abstraction. The definition of $`\mathrm{Good}` rests on the two fixed constructors of the simple types and on a domain and a codomain that are smaller than the arrow. In Part 2 the codomain of a function type is fixed by conversion and by substituting the argument, so normalization there needs a separate argument, which this book does not give (Chapter 5, Section 5.10).

*Table 3.1 · Comparing Progress, Preservation, Type Safety, and Weak Normalization.*

:::table +header
*
  * Property
  * Context & hypotheses
  * Induction principle used
  * Exact runtime guarantee
*
  * Progress (Thm 3.2)
  * Empty context $`[\,] \vdash t : A`
  * Typing derivation + Canonical Forms (Lem 3.1)
  * Current term $`t` is either a `Value` or has a next step $`t \to_v u`
*
  * Preservation (Thm 3.3)
  * Arbitrary context $`\Gamma \vdash t : A` and $`t \to_v u`
  * Step derivation + `HasType.inst` (Thm 2.3)
  * One step keeps the exact same type $`\Gamma \vdash u : A`
*
  * Type Safety (Cor 3.4)
  * $`[\,] \vdash t : A` and finite path $`t \to_v^* u`
  * Path induction combining Progress & Preservation
  * `¬ Stuck u` (never crashes, though infinite paths are not ruled out alone)
*
  * Weak Normalization (Cor 3.10)
  * Empty context $`[\,] \vdash t : A`
  * Logical relation $`\mathrm{Good}_A` over closing substitutions (Thm 3.9)
  * `Halts t`: execution reaches a `Value` in finitely many steps
:::

::::proofExercise
*Board Exercise 3.1 (The Simple-Type Expressiveness Wall).* Show by inversion on `Simple.HasType` that there is *no* simple type $`A \in \mathsf{Ty}` such that

$$`\vdash \lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip} : A`

in `Simple.HasType`. Pinpoint which typing rule forces an impossible equation on `Simple.Ty`, motivating computing types in Chapter 4.

:::disclosure
Proof outline

Suppose $`[\,] \vdash \lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip} : A`.

1. By inversion on `Lam`, $`A = D \to C` and $`[D] \vdash \mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip} : C`.
2. By inversion on `If`, both branches must share the *same* static type $`C`: $`[D] \vdash \mathsf{true} : C` and $`[D] \vdash \mathsf{flip} : C`.
3. Inverting `Lit` on $`\mathsf{true}` forces $`C = \mathsf{Bool}`, whereas inverting `Lam` on $`\mathsf{flip}` forces $`C = B_1 \to B_2`. Since `Ty.bool ≠ Ty.arr B₁ B₂`, no derivation exists. Chapter 4 resolves this by allowing the return type $`T(b)` itself to compute with $`b`.
:::
::::

# 3.9 New Lean Constructs in This Chapter
%%%
tag := "ch03-v2-s9"
number := false
%%%

Later chapters use these constructs without further explanation.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `.c a₁ … aₙ`
  * Dot-constructor notation: the constructor or function `c` in the namespace of the expected type.
  * 3.1
*
  * `rcases h with p | q`
  * Splits `h : P ∨ Q` into two goals, one with `p : P` and one with `q : Q`; the pattern `⟨u, s⟩` splits an existential or a conjunction, and patterns nest.
  * 3.6
*
  * `obtain ⟨b, rfl⟩ := e`
  * `rcases` on a proof term; the pattern `rfl` substitutes an equation that the proof carries.
  * 3.6
*
  * `Or.inl h`, `Or.inr h`
  * Evidence for the left or the right side of a disjunction, also written `.inl h` and `.inr h`.
  * 3.6
*
  * `inductive Steps … where | refl | head`
  * A reflexive–transitive closure defined directly: the empty path, and a step in front of a path.
  * 3.6
*
  * `rename_i x y z`
  * Gives names to the last inaccessible hypotheses of the context, in order of appearance.
  * 3.6
*
  * `subst_vars`
  * Replaces each variable that a hypothesis `x = e` or `e = x` equates with an expression, and removes the hypothesis.
  * 3.6
*
  * `simp [d] at h`
  * Rewrites the hypothesis `h` instead of the goal, unfolding the definition `d`.
  * 3.6
*
  * `simp_all [d]`
  * Simplifies all hypotheses and the goal together, each with the others, and unfolds `d`.
  * 3.6
*
  * `refine ⟨e, ?_⟩`
  * Supplies a term with holes `?_` and turns each hole into a new goal.
  * 3.6
*
  * `tac₁ <;> tac₂`
  * Runs `tac₂` on every goal that `tac₁` leaves.
  * 3.6
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.

The proofs follow Benjamin Pierce's _Types and Programming Languages_ (TAPL): [§8.3 “Safety = Progress + Preservation”](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf), p. 95, names the method, §9.3 “Properties of Typing”, p. 104, carries it to the simply typed λ-calculus under call by value, and Chapter 12, p. 149, is the source of Section 3.8. Section 3.6 teaches the Lean that the proofs need; _The Hitchhiker's Guide to Logical Verification_ treats related material in Sections 6.7 and 9.6.
