import VersoManual
import DTBook.Lang.SimpleMeta
import DTBook.Demo.Ch24
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Type Safety" =>
%%%
tag := "ch24"
file := "chapter-24"
number := false
%%%

Chapters 1 and 2 built an executor for a small language, with rules that say how one step of a term is taken, and Chapter 2 gave the typing judgment $`\Gamma\vdash t:A`. The two judgments have lived side by side, and nothing has said what one promises about the other. If the rules of Chapters 1 and 2 are an idealized executor, the theorems of this chapter are its warranty: the executor does not stop dead on a program that the type checker accepted. We state the warranty as two theorems, progress and preservation, prove each by cases on a derivation, and combine them into type safety. The proofs follow Benjamin Pierce's _Types and Programming Languages_ (TAPL): [§8.3 “Safety = Progress + Preservation”](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf), p. 95, names the method, and §9.3 “Properties of Typing”, p. 104, carries it to the simply typed λ-calculus under call by value. Section 3.8 follows TAPL Chapter 12, p. 149. Section 3.6 teaches the Lean that the proofs need; _The Hitchhiker's Guide to Logical Verification_ treats the same material in Section 6.7 (induction on predicates) and Section 9.6 (properties of a small-step semantics).

# 3.1 Stuck Terms
%%%
tag := "ch24-s1"
number := false
%%%

The terms of Part 1 are Boolean literals, conditionals, variables, abstractions and applications. A variable is a de Bruijn index $`\#i`, and an abstraction $`\lambda x.\,b` carries no type annotation. The types are $`\mathsf{Bool}` and the arrows $`A\to B`. The values are the literals and the abstractions, whatever an abstraction's body contains. Execution is call by value: the rules of Chapters 1 and 2 run a condition before a branch is chosen, a function before its argument, and apply β only to a value.

$$`\dfrac{c\to_v c'}{\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ \mathsf{if}\,c'\,\mathsf{then}\,t\,\mathsf{else}\,e}\;\textsf{If-Cond}\qquad\dfrac{}{\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,t\,\mathsf{else}\,e\ \to_v\ e}\;\textsf{If-False}`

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

*Example 3.1.* The term $`\mathsf{true}\,\mathsf{true}` is stuck. It is an application whose function is a literal: App-Fun and App-Arg need a step of $`\mathsf{true}`, which has none, and β needs an abstraction. Nothing in the rules tells an executor what to do next. The variable $`\#0` is stuck as well, since no rule mentions a variable.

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

`apply And.intro` splits the conjunction into its two goals. In the second goal of the first proof, the step `h` can only be `appFun` or `appArg`, each with a premise `Step (.lit true) _`, and `cases` finds that no constructor of `Step` has a literal on the left. β needs an abstraction on the left and is excluded without a case.

Chapter 1 said that a term to which no rule applies has nothing left to compute. For the literals and conditionals of that chapter this is true, since every term without a step is a literal. With applications it is false: $`\mathsf{true}\,\mathsf{true}` has no step and is not a result but an error. An execution that ends in a value is finished, and one that ends in a stuck term has gone wrong. The theorems of this chapter say that typing excludes the second ending.

A type checker looks at a program before it runs. An execution is a path $`t_0\to_v t_1\to_v\cdots`, and the check looked at $`t_0` only. The later terms were checked by nobody, and they are not pieces of $`t_0`: β puts an argument in place of a variable, so $`t_1` can contain a term that never occurred in $`t_0`. Two questions follow. Does a checked term that is not finished always have a next step? Does the next term pass the check again? The first is *progress* and the second is *preservation*. Progress (Theorem 3.2) reads: if a closed term has a type, then it is a value or it takes a step. Preservation (Theorem 3.3) reads: if a term has type $`A` and takes a step, the result has type $`A`. Together they give Corollary 3.4, *type safety*: no term reached in finitely many steps from a closed typed term is stuck. By preservation every term on the path has the type of the first one, and by progress a term with a type is not stuck. Progress asks for the empty context; preservation holds in every context.

# 3.2 Local Names
%%%
tag := "ch24-s2"
number := false
%%%

To follow types along an execution we want a program in which one computation feeds another. Chapter 2 ran $`\mathsf{flip}\,m`, where the input line $`m=\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}` sits inside the application. A programmer would rather name the result of $`m` and use the name: compute $`m`, call the answer $`s`, and flip $`s`. Such a local name needs no new construct.

*Abbreviation (let).* $`\mathsf{let}\ x=a\ \mathsf{in}\ t` stands for $`(\lambda x.\,t)\,a`. It is not a constructor of the term type. In Lean it is a function, `letIn a t = .app (.lam t) a`, and the bound variable $`x` is the index $`\#0` of $`t`.

An abbreviation brings its rules with it, and we derive them. For typing, Lam turns a derivation of $`\Gamma,x{:}A\vdash t:B` into one of $`\Gamma\vdash\lambda x.\,t:A\to B`, and App applies that to a derivation of $`\Gamma\vdash a:A`:

$$`\dfrac{\Gamma\vdash a:A\qquad\Gamma,x{:}A\vdash t:B}{\Gamma\vdash\mathsf{let}\ x=a\ \mathsf{in}\ t:B}\;\textsf{Let}`

Read Let as: if (1) $`a` has type $`A` and (2) the body $`t` has type $`B` under the assumption that $`x` is some element of $`A`, then the whole has type $`B`. The body is checked once, for an arbitrary $`x`, not once for the particular $`a`. That is why a typed `let` can be executed: whatever $`a` computes to, the derivation of the body already covers it.

For execution, $`\lambda x.\,t` is a value, so App-Fun never applies and the argument runs first. App-Arg and β give two derived rules:

$$`\dfrac{a\to_v a'}{\mathsf{let}\ x=a\ \mathsf{in}\ t\ \to_v\ \mathsf{let}\ x=a'\ \mathsf{in}\ t}\;\textsf{Let-Arg}\qquad\dfrac{v\ \text{value}}{\mathsf{let}\ x=v\ \mathsf{in}\ t\ \to_v\ t[v/x]}\;\textsf{Let-}\beta`

A `let` computes the bound expression to a value, then substitutes it into the body, as the notation suggests. Each derived rule is one line in Lean, the derivation written as constructors:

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

In `letIn_typed`, `.lam ht` is Lam and the outer `.app … ha` is App. In `Step.letArg`, the argument `.lam` of `.appArg` proves `Value (.lam t)`, the premise that the function is a value.

*Example 3.2.* Let $`\mathsf{flipLet}=\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s`, whose body is $`\mathsf{flip}\,\#0`. We run it and record beside each term not the value but the type.

$$`\begin{aligned}\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s\ &\to_v\ \mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s&&\text{(Let-Arg, If-False inside }m\text{)}\\&\to_v\ \mathsf{flip}\,\mathsf{true}&&(\textsf{Let-}\beta)\\&\to_v\ \mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}&&(\beta)\\&\to_v\ \mathsf{false}&&(\textsf{If-True})\end{aligned}`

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

The body of the first two terms is typed under an assumption, so it is an open term inside a closed one. The function $`\mathsf{flip}` has an arrow type in the first three terms and is gone after β. The type of the whole stays the same while the shape of its derivation changes at every step. Preservation says that this is no accident, and its proof, in Section 3.5, says how each new derivation is built from the old one.

# 3.3 Shapes of Values
%%%
tag := "ch24-s3"
number := false
%%%

The proof of progress has to decide what to do with a value. The condition of a conditional is a value of type $`\mathsf{Bool}`, and the function of an application is a value of an arrow type; in each case we need to know which values can have such a type. Lemma 1.2 said that a literal has no step. The new lemma gives the shape of a value from its type.

*Lemma 3.1 (Canonical forms).* Let $`v` be a closed value. (1) If $`\vdash v:\mathsf{Bool}`, then $`v` is $`\mathsf{true}` or $`\mathsf{false}`. (2) If $`\vdash v:A\to B`, then $`v=\lambda x.\,b` for some $`b`.

*Proof.* A value is a literal or an abstraction. The only rule that types a literal is Lit, and its type is $`\mathsf{Bool}`; the only rule that types an abstraction is Lam, and its type is an arrow. For (1): a literal is a literal, and an abstraction cannot have the type $`\mathsf{Bool}`. For (2): a literal cannot have an arrow type, and an abstraction is an abstraction. $`\square`

The proof uses that each form of term has exactly one typing rule, which is easy to lose: Part 2 adds a conversion rule that can end any derivation, and its canonical forms need an inversion lemma first (Chapter 5, Section 5.8). The proof does not use that the context is empty, and the Lean statement in Section 3.6 holds in every context. Closedness matters in progress, where a variable has a type but is not a value.

# 3.4 Progress
%%%
tag := "ch24-s4"
number := false
%%%

Before proving the theorems, we look at what they guard. A tempting simplification of the rule If asks nothing of the false branch except that it have some type, on the grounds that only one branch runs and the true branch already names the type of the result:

$$`\dfrac{\Gamma\vdash c:\mathsf{Bool}\quad\Gamma\vdash t:A\quad\Gamma\vdash e:B}{\Gamma\vdash\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e:A}\;\textsf{If-Then}`

The new rule agrees with If whenever both branches have the same type, so every derivation of Part 1 is still a derivation. The companion file `DTBook/Demo/Ch24.lean` defines `HasThen`, a copy of `HasType` with this one rule changed, and proves `ofHasType`, which sends each derivation of `HasType` to one of `HasThen`. The new rule is a constructor of `HasThen`:

```lean
namespace Mistaken

example (hc : HasThen Γ c .bool) (ht : HasThen Γ t A)
    (he : HasThen Γ e B) :
    HasThen Γ (.ite c t e) A :=
  HasThen.ite hc ht he
```

*Example 3.3.* Let $`g=(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}`. By If-Then the conditional has type $`\mathsf{Bool}\to\mathsf{Bool}`, the type of its true branch $`\mathsf{flip}`, and $`\mathsf{true}:\mathsf{Bool}`, so App gives $`g:\mathsf{Bool}`. Running $`g` selects the false branch inside the function position:

$$`(\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{flip}\,\mathsf{else}\,\mathsf{true})\,\mathsf{true}\ \to_v\ \mathsf{true}\,\mathsf{true}`

The result is stuck by Example 3.1. The first step already changed the type: the conditional had type $`\mathsf{Bool}\to\mathsf{Bool}`, but its result $`\mathsf{true}` has type $`\mathsf{Bool}`. The mistaken rule thus breaks preservation first, and the stuck term at the end of the path is the damage. Lean checks the typing, the path and the lost type:

```lean
def g : Tm :=
  .app (.ite (.lit false) flipBit (.lit true)) (.lit true)

theorem g_typed : HasThen [] g .bool :=
  .app (.ite .lit (ofHasType flipBit_typed) .lit) .lit

theorem g_runs :
    Steps g (.app (.lit true) (.lit true)) :=
  .head (.appFun .iteFalse) .refl

theorem g_loses_its_type :
    HasThen [] (.ite (.lit false) flipBit (.lit true))
        (.arr .bool .bool) ∧
      Step (.ite (.lit false) flipBit (.lit true))
        (.lit true) ∧
      ¬ HasThen [] (.lit true) (.arr .bool .bool) :=
  ⟨.ite .lit (ofHasType flipBit_typed) .lit, .iteFalse,
    fun h => nomatch h⟩

end Mistaken
```

`Steps g u` is a finite execution from `g` to `u`, defined in Section 3.6, and `g_runs` is a path of one step. The mistaken rule keeps every correct derivation and adds new ones, and the new ones go wrong only on programs whose branches have different types. The rule If rules them out: whichever branch runs, the result has the type that the derivation promised.

*Theorem 3.2 (Progress).* If $`\vdash t:A`, then $`t` is a value, or $`t\to_v u` for some $`u`.

*Proof.* By induction on the derivation of $`\vdash t:A`. Every rule except Lam has its premises in the same context as its conclusion, so the induction hypotheses speak about the empty context again. Lam needs none, since an abstraction is a value.

*Case Var.* The premise $`(\#i:A)\in[\,]` claims an assumption in the empty context, which is false. The case cannot occur.

*Cases Lit and Lam.* A literal and an abstraction are values.

*Case If.* The term is $`\mathsf{if}\,c\,\mathsf{then}\,t\,\mathsf{else}\,e` with $`\vdash c:\mathsf{Bool}`. By the induction hypothesis for $`c`, either $`c\to_v c'` and If-Cond steps the conditional, or $`c` is a value. In the second case $`c` has type $`\mathsf{Bool}`, so by Lemma 3.1 it is $`\mathsf{true}` or $`\mathsf{false}`, and If-True or If-False steps the conditional. Without If-False the case $`c=\mathsf{false}` would fail: $`\mathsf{if}\,\mathsf{false}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{false}` would be typed, not a value, and without a step.

*Case App.* The term is $`f\,a` with $`\vdash f:A\to B` and $`\vdash a:A`. By the induction hypothesis for $`f`, either $`f\to_v f'` and App-Fun steps the application, or $`f` is a value. Then use the hypothesis for $`a`: either $`a\to_v a'` and App-Arg steps the application (its premise that $`f` is a value holds), or $`a` is a value too. Now $`f` is a closed value of an arrow type, so by Lemma 3.1 it is an abstraction $`\lambda x.\,b`, and β steps the application. $`\square`

The order of the rules is the order of the case analysis. In the last two cases the induction hypothesis offers a choice, “value or step”: a step names a congruence rule, and a value names a computation rule once Lemma 3.1 has fixed its shape.

# 3.5 Preservation
%%%
tag := "ch24-s5"
number := false
%%%

*Theorem 3.3 (Preservation).* If $`\Gamma\vdash t:A` and $`t\to_v u`, then $`\Gamma\vdash u:A`.

*Proof.* By induction on the derivation of $`t\to_v u`, for all $`\Gamma` and $`A`. In each case we invert the typing derivation of $`t`: since each form of term has one typing rule, the form of $`t` fixes the last rule of the derivation.

*Cases If-True and If-False.* The derivation of $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,t\,\mathsf{else}\,e:A` ends in If, so it contains $`\Gamma\vdash t:A`, and $`t` is the result. For If-False the premise on $`e` is the one we need.

*Case If-Cond.* The derivation has $`\Gamma\vdash c:\mathsf{Bool}`. The induction hypothesis for $`c\to_v c'` gives $`\Gamma\vdash c':\mathsf{Bool}`, and If with the unchanged branches rebuilds a derivation.

*Cases App-Fun and App-Arg.* The same: the derivation ends in App, the induction hypothesis keeps the type of the part that stepped, and App rebuilds the derivation.

*Case β.* The term is $`(\lambda x.\,b)\,v` and the result is $`b[v/x]`. The derivation ends in App, with $`\Gamma\vdash\lambda x.\,b:A'\to A` and $`\Gamma\vdash v:A'`. The first ends in Lam, so $`\Gamma,x{:}A'\vdash b:A`. Theorem 2.3, in its single-variable form `HasType.inst`, gives $`\Gamma\vdash b[v/x]:A`. $`\square`

The case β is the only one that needs more than the induction hypothesis. The derivation of the body is about a variable $`x` of type $`A'`, the result has an argument in its place, and a theorem about substitutions is exactly what is missing. The proof never used that $`v` is a value: that condition belongs to execution, not to typing. We induct on the step, where TAPL inducts on the typing derivation; the step fixes which inversion is needed.

*Example 3.4.* Preservation promises a derivation of $`\mathsf{Bool}` for each term of Example 3.2 and says how to build it from the previous one. Let $`D_\mathsf{flip}` be Chapter 2's derivation of $`\Gamma\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}`; it uses no assumption of $`\Gamma`, so it is valid in every context. The derivation for the first term is

$$`\dfrac{\dfrac{\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash m:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

The first step, Let-Arg, is the case App-Arg of the proof: the induction hypothesis replaces the derivation for $`m` by one for $`\mathsf{true}`, which is Lit.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{D_\mathsf{flip}\qquad\dfrac{}{s{:}\mathsf{Bool}\vdash s:\mathsf{Bool}}\;\textsf{Var}}{s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{App}}{\vdash\mathsf{let}\ s=\mathsf{true}\ \mathsf{in}\ \mathsf{flip}\,s:\mathsf{Bool}}\;\textsf{Let}`

The second step, Let-β, is the case β, and here the new derivation is not a subtree of the old one. Theorem 2.3 takes the derivation of $`s{:}\mathsf{Bool}\vdash\mathsf{flip}\,s:\mathsf{Bool}` and that of $`\vdash\mathsf{true}:\mathsf{Bool}`, and replaces the leaf Var by the second:

$$`\dfrac{D_\mathsf{flip}\qquad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}}{\vdash\mathsf{flip}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{App}`

The third step is β again. Inverting the last derivation exposes the body of $`\mathsf{flip}`, a derivation of $`x{:}\mathsf{Bool}\vdash\mathsf{if}\,x\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}`, and Theorem 2.3 with $`x\mapsto\mathsf{true}` turns the leaf for $`x` into a Lit. The last step, If-True, takes the premise for the true branch.

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\textsf{Lit}\quad\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\textsf{Lit}}{\vdash\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{false}\,\mathsf{else}\,\mathsf{true}:\mathsf{Bool}}\;\textsf{If}\qquad\dfrac{}{\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}`

Five derivations, one type. Each came from the previous one by one case of the proof.

# 3.6 Lean: Disjunctions, Existentials and Execution Paths
%%%
tag := "ch24-s6"
number := false
%%%

Progress concludes that $`t` is a value *or* it has a step, and the step is witnessed by a term that exists: the connectives are `∨` and `∃`. Chapter 2 built evidence for `∧` and `∃` with the anonymous constructor `⟨_, _⟩`. This section takes such evidence apart, builds evidence for `∨`, and proves the theorems of Sections 3.3–3.5, after the one definition they still need, the finite executions $`t\to_v^{*}u`.

The shared module defines them as an inductive predicate, a reflexive–transitive closure of `Step` written out by hand. The declaration reads

```
inductive Steps : Tm → Tm → Prop where
  | refl : Steps a a
  | head : Step a b → Steps b c → Steps a c
```

and two examples restate its constructors. The first is the path of no step, and the second puts one step in front of a path:

```lean
example : Steps a a := .refl

example (s : Step a b) (rest : Steps b c) :
    Steps a c :=
  .head s rest
```

Every term reaches itself in zero steps, and if $`a` steps to $`b` and $`b` reaches $`c`, then $`a` reaches $`c`. We define the closure directly for two reasons. A proof about paths is then an induction with one case per constructor, and with the step first in `head`, induction peels off the first step, in the order in which preservation uses its hypotheses. And Lean's core library has no reflexive–transitive closure: Mathlib's `Relation.ReflTransGen` is the same idea, but this book imports no Mathlib. Appending two paths is `Steps.trans` in the companion file.

Evidence for a disjunction is `Or.inl h`, with `h` proving the left side, or `Or.inr h` for the right. It is *eliminated* by cases: `rcases h with p | q` splits `h : P ∨ Q` into two goals, one with `p : P` and one with `q : Q`. The pattern `⟨u, s⟩` splits `h : ∃ u, Step t u` into a witness `u` and the evidence `s : Step t u`. Patterns nest, so `rcases ih with v | ⟨u, s⟩` splits “value or step” into the case with a value `v` and the case with a witness and a step. The tactic `obtain pattern := proof` is `rcases` for a proof term. In `obtain ⟨b, rfl⟩ := canonical_bool v hc`, the proof is `∃ b, v = .lit b`, the pattern names `b`, and `rfl` *substitutes* the equation `v = .lit b` everywhere, so that `v` disappears in favour of `.lit b`. The pattern `rfl` needs a variable on one side of the equation, and `rcases` reports an error if neither side is one.

Canonical forms need no induction. A value is a literal or an abstraction, and in the impossible combination the typing derivation has no constructor that fits, which `cases h` finds:

```lean
theorem canonical_bool (hv : Value v)
    (h : HasType Γ v .bool) : ∃ b, v = .lit b := by
  cases hv with
  | lit => exact ⟨_, rfl⟩
  | lam => cases h

theorem canonical_arr (hv : Value v)
    (h : HasType Γ v (.arr A B)) : ∃ b, v = .lam b := by
  cases hv with
  | lit => cases h
  | lam => exact ⟨_, rfl⟩
```

Progress needs a trick from Section 6.7 of the Hitchhiker's Guide. `induction h` for `h : HasType [] t A` fails, since `[]` is an argument of `HasType` and not a variable. We prove the statement for an arbitrary context `Γ` with a hypothesis `hΓ : Γ = []`, and the theorem for `[]` follows by `rfl`. Because `hΓ` mentions `Γ`, induction carries it into every case, and each induction hypothesis reads `Γ = [] → …`. The pattern `@ite Γ c t A e hc _ _ ihc _ _` names every argument of the constructor, the implicit ones first, as `@` asks for them. The proof is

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

where ✝ marks a name that Lean generated and the proof cannot mention. `subst_vars` finds every hypothesis `x = e` or `e = x` with a variable on one side and replaces the variable everywhere, here `Γ✝` by `[]`, and removes the hypothesis. It cannot substitute an equation between two non-variables, such as `[] = A :: Γ`, which `cases` or `simp at` closes instead. The state afterwards is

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

`cases b` splits it into the literal `true`, which uses `iteTrue`, and `false`, which uses `iteFalse`. In `⟨_, .iteFalse⟩` the underscore is the witness, which Lean reads off the step.

Preservation is an induction on the step. The type `A` must be generalized, because the induction hypothesis is used at the type of a part (`Bool` for a condition, an arrow for a function), not at the type of the whole. Each case inverts the typing derivation with `cases h with | ite hc ht he => …`, which names its premises:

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
a✝ : Value v✝
h : HasType Γ (b✝.lam.app v✝) A
⊢ HasType Γ (inst b✝ v✝) A
```

and `rename_i v b hv` names the last three inaccessible hypotheses of the context, in the order in which they appear, `v✝`, `b✝` and `a✝`:

```
hv : Value v
h : HasType Γ (b.lam.app v) A
⊢ HasType Γ (inst b v) A
```

Counting matters: `rename_i b v` would name the last two, `b✝` and the evidence `a✝`, and leave `v✝` anonymous. Inversion then gives `ha : HasType Γ v A'` and, inside the abstraction, `hb : HasType (A' :: Γ) b A`. The proof `ha.inst hb` is Theorem 2.3, `HasType.inst (ha : HasType Γ a A) (h : HasType (A :: Γ) b B) : HasType Γ (inst b a) B`, proved in the shared module `Lang/SimpleMeta.lean`.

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

Each `.head` is one line of the hand computation, and Lean computes `inst (.app flipBit (.var 0)) (.lit true)` to `.app flipBit (.lit true)` by itself. The first `example` gives the type of the end of the path from the type of the start, without examining `false`. The second does the same for one step.

Safety needs two more tools. `simp [Stuck] at hstuck` rewrites the hypothesis `hstuck` instead of the goal, and unfolds `Stuck` while doing so. If the rewritten hypothesis is `False`, `simp at` closes the goal; if it changes nothing, it reports an error:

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

The hypothesis becomes `hstuck : ¬Value u ∧ ∀ (u_1 : Tm), ¬Step u u_1`, and `hnv` refutes a value while `hns` refutes a step. A shorter proof lets `simp_all` do the bookkeeping: `simp_all [Stuck]` simplifies every hypothesis and the goal, each with the help of the others, and unfolds the definition it is given. In the first goal `hv : Value u` turns the `Value u` of `Stuck u` into `True`, which makes the hypothesis false; in the second the step `st` contradicts `hns`.

```lean -keep
example (hs : Steps t u) (h : HasType [] t A) :
    ¬ Stuck u := by
  intro hstuck
  rcases progress (reachableType hs h) with
    hv | ⟨w, st⟩ <;> simp_all [Stuck]
```

Lean checks this example and then discards it. When `simp_all` fails, its message does not say which hypothesis was at fault, so the long form is the theorem.

# 3.7 Safety and Its Limits
%%%
tag := "ch24-s7"
number := false
%%%

*Corollary 3.4 (Type safety).* If $`\vdash t:A` and $`t\to_v^{*}u`, then $`u` is not stuck: it is a value or it takes a step.

*Proof.* By induction on the path, with the empty path keeping the derivation and a path that begins with a step applying Theorem 3.3 first, we get $`\vdash u:A`. Theorem 3.2 applies to $`u`. $`\square`

The Lean version is `safety` of Section 3.6, with `¬ Stuck u` for “a value or a step”. Section 9.6 of the Hitchhiker's Guide checks for WHILE that a configuration is final exactly when the statement is `skip`, so that no rule was forgotten. Here the case analysis of progress gives the same assurance: each case found a rule.

The corollary says that a term reached by finitely many steps is not stuck, and no more. It does not say that the path ends: a path without end has a successor at every term and no stuck term, and the corollary holds for each of its finite prefixes. For the fragment of this chapter the path does end, by Section 3.8, but that is a separate theorem. For a language with general recursion (TAPL §11.11), type safety survives and termination does not. Nor does the corollary say that every program that runs well has a type: $`\mathsf{if}\,\mathsf{true}\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}` runs to $`\mathsf{true}` without trouble and has no type, because If asks for one type for both branches.

That requirement has a price, which opens Part 2. The device of this book answers a request in one of two modes. In immediate mode it returns the Boolean $`\mathsf{true}`, and in query mode it returns the function $`\mathsf{flip}`, into which the caller feeds a further signal. A function that picks the answer by a mode $`b` would be $`\lambda b.\,\mathsf{if}\,b\,\mathsf{then}\,\mathsf{true}\,\mathsf{else}\,\mathsf{flip}`, and Part 1 cannot give it any type:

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

After `cases` for Lam and for If, the premises are `ht : HasType _ (.lit true) B` and `he : HasType _ flipBit B`. The first forces `B` to be `.bool`, and then `he` says that the abstraction `flipBit` has type `.bool`, for which `cases he` finds no constructor. Section 3.4 showed that we cannot just drop the requirement: the mistaken rule types the program and lets the same program get stuck. What is needed is a type of the answer that depends on $`b`, so that the true branch is checked against $`\mathsf{Bool}` and the false branch against $`\mathsf{Bool}\to\mathsf{Bool}`. Part 2 builds this type.

The boundary cases show what each assumption is for.

*A variable is stuck, and the context decides.* In the context $`[\mathsf{Bool}]`, the variable $`\#0` has type $`\mathsf{Bool}`, and by `var_stuck` of Example 3.1 it is not a value and has no step. This is why Theorem 3.2 asks for the empty context. Preservation has no such condition: it is proved for every context.

```lean
example : HasType [.bool] (.var 0) .bool := .var .here
```

*An abstraction is a value even if its body can still step.* The abstraction $`\lambda x.\,m` has the body $`m`, which has a step. Under call by value the abstraction is a value with no step of its own, since no rule runs a body that has not been applied:

```lean
example : Value (.lam m) ∧ ∃ u, Step m u :=
  ⟨.lam, _, .iteFalse⟩

example : ¬ Step (.lam m) u := fun h => nomatch h
```

So an execution may end at a value that still contains a redex. The body is exposed only when the abstraction is applied.

*A stuck closed term has no type.* If a stuck closed term had a type, the empty path from it to itself would contradict Corollary 3.4. For $`\mathsf{true}\,\mathsf{true}` this is visible directly, since Lit gives $`\mathsf{true}` only the type $`\mathsf{Bool}`, which is not an arrow:

```lean
theorem true_true_untyped : ¬ ∃ A,
    HasType [] (.app (.lit true) (.lit true)) A := by
  intro hex
  obtain ⟨A, h⟩ := hex
  cases h with
  | app hf _ => cases hf
```

*The theorem is about this fragment.* Safety was proved for the types, terms and step rules of Part 1 only. It does not carry over to Part 2, where the type of a term can mention other terms and a step can change a type. The proof of preservation there needs facts about conversion that this chapter did not use; Chapter 5, Section 5.10, says what is missing.

# 3.8 Deepening: Does a Typed Term Reach a Value?
%%%
tag := "ch24-s8"
number := false
%%%

Safety leaves one possibility open: a closed typed term could take steps forever, never stuck and never finished. In the untyped syntax this happens. The term $`\Omega=(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)` steps by β to itself. It has no type: a derivation would need a type $`A` with $`A=A\to B`. This section proves that every closed typed term reaches a value, which is *weak normalization*, a different theorem from type safety. Mimram's _Program = Proof_, [§4.2.5 “Weak normalization”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193), p. 193, proves it for call by value after TAPL Chapter 12.

*Definition 3.5 (Halting).* A term $`t` *halts* if $`t\to_v^{*}v` for some value $`v`.

The natural attempt is an induction on the typing derivation with the property “$`t` halts”. It works for literals, abstractions (values halt by the empty path) and conditionals (the condition halts, then a branch). It fails at App. The induction hypotheses say that $`f` reaches a value $`\lambda x.\,b` and $`a` reaches a value $`v`. Then $`f\,a\to_v^{*}(\lambda x.\,b)\,v\to_v b[v/x]`, and nothing is known about $`b[v/x]`: it is not a subterm of $`f\,a`, and “halts” says that a function value exists, not that applying it halts. The remedy is a property whose definition carries the missing information. It is defined by recursion on the *type*, and for an arrow type it says what happens when the function is applied. Such a family is a *logical relation*.

*Definition 3.6 (Good terms).* The predicate $`\mathrm{Good}_A` on terms is defined by recursion on the type $`A`:

$$`\begin{aligned}\mathrm{Good}_{\mathsf{Bool}}(t)&\iff t\to_v^{*}b\ \text{for some literal}\ b\\\mathrm{Good}_{A\to B}(t)&\iff t\ \text{halts, and}\ \mathrm{Good}_B(t\,a)\ \text{for every value}\ a\ \text{with}\ \mathrm{Good}_A(a).\end{aligned}`

The recursion is on the type, not on the term. The term $`t\,a` of the second clause is larger than $`t`, but its predicate is $`\mathrm{Good}_B`, and $`B` is smaller than $`A\to B`. The arrow clause quantifies over good *values* only: under call by value a function receives its argument after the argument has reached a value. The companion file defines `Halts` and `Good`, and Lean checks that the clauses above are its definitional equalities:

```lean
example : Halts t ↔ ∃ v, Steps t v ∧ Value v := Iff.rfl

example : Good .bool t ↔ ∃ b, Steps t (.lit b) := Iff.rfl

example : Good (.arr A B) t ↔ Halts t ∧
    ∀ a, Value a → Good A a → Good B (.app t a) :=
  Iff.rfl
```

*Lemma 3.7 (Good terms halt).* If $`\mathrm{Good}_A(t)`, then $`t` halts. *Proof.* By cases on $`A`. For $`\mathsf{Bool}` a literal is a value; for an arrow type, halting is the first component. $`\square`

*Lemma 3.8 (Closure along paths).* (1) If $`t\to_v^{*}u` and $`\mathrm{Good}_A(u)`, then $`\mathrm{Good}_A(t)`. (2) If $`\mathrm{Good}_A(t)` and $`t\to_v^{*}u`, then $`\mathrm{Good}_A(u)`.

*Proof.* (1) By induction on $`A`. For $`\mathsf{Bool}` prepend the path to the path of $`u`. For an arrow type prepend it to show that $`t` halts; for a good value $`a`, App-Fun lifts the path to $`t\,a\to_v^{*}u\,a`, and the induction hypothesis for $`B` carries $`\mathrm{Good}_B(u\,a)` back to $`t\,a`. (2) Take one step $`t\to_v u`, then induct on the path. If $`t\to_v^{*}v` for a value $`v`, then $`t` is not a value, since it takes a step, so the path has a first step, and by Theorem 2.4 (determinism) that step goes to $`u`; hence $`u\to_v^{*}v`. The rest is as in (1), with the step $`t\,a\to_v u\,a` from App-Fun. $`\square`

Direction (2) is where Theorem 2.4 is used: without determinism a good $`t` could reach its value through a step other than the one to $`u`. The companion file proves determinism again, privately, because the demo files of Part 1 import only the shared language.

*Theorem 3.9 (Fundamental theorem).* If $`\Gamma\vdash t:A` and the substitution $`\sigma` satisfies $`\mathrm{Good}_B(\sigma(i))` for every assumption $`(\#i:B)\in\Gamma`, then $`\mathrm{Good}_A(t[\sigma])`.

*Proof.* By induction on the derivation, for all $`\sigma`: the case Lam uses the hypothesis for the body with another substitution.

*Case Var.* $`t[\sigma]=\sigma(i)` is good by the assumption on $`\sigma`.

*Case Lit.* A literal reaches itself.

*Case If.* The condition $`c[\sigma]` reaches a literal $`b`. If-Cond lifts this path to the conditional, and If-True or If-False takes one more step to the branch that $`b` selects. That branch is good by its induction hypothesis, and Lemma 3.8 (1) carries goodness back along the path.

*Case Lam.* $`(\lambda x.\,b)[\sigma]=\lambda x.\,b[\sigma^{\uparrow}]` is a value, so it halts. Let $`a` be a good value. By β, $`(\lambda x.\,b[\sigma^{\uparrow}])\,a\to_v b[\sigma^{\uparrow}][a/x]`, and composing the substitutions gives $`b[\sigma^{\uparrow}][a/x]=b[a\cdot\sigma]`, where $`a\cdot\sigma` sends $`\#0` to $`a` and $`\#(i+1)` to $`\sigma(i)`. At index $`0` both sides give $`a`; at index $`i+1` the left side raises $`\sigma(i)` and the single substitution lowers it again. The substitution $`a\cdot\sigma` satisfies the assumption for the context $`A,\Gamma`, so the hypothesis for the body gives $`\mathrm{Good}_B(b[a\cdot\sigma])`, and Lemma 3.8 (1) gives it for the application.

*Case App.* By the induction hypotheses $`f[\sigma]` is good at $`A\to B` and $`a[\sigma]` is good at $`A`. The function reaches a value $`g` and the argument a value $`v`, by Lemma 3.7, and both are good by Lemma 3.8 (2). The arrow clause applied to $`g` and $`v` gives $`\mathrm{Good}_B(g\,v)`, and the path $`f[\sigma]\,a[\sigma]\to_v^{*}g\,a[\sigma]\to_v^{*}g\,v` with Lemma 3.8 (1) gives $`\mathrm{Good}_B(f[\sigma]\,a[\sigma])`. $`\square`

The case App is where the stronger property pays off: the hypothesis for the function is no longer “it reaches some value” but includes what happens when that value is applied to a good argument.

*Corollary 3.10 (Weak normalization).* If $`\vdash t:A`, then $`t` halts.

*Proof.* In the empty context the condition on $`\sigma` is vacuous. Take the identity substitution, which sends $`\#i` to $`\#i`; then $`t[\sigma]=t`, Theorem 3.9 gives $`\mathrm{Good}_A(t)`, and Lemma 3.7 concludes. $`\square`

The Lean proofs are in `DTBook/Demo/Ch24.lean`, with the composition laws of renamings and substitutions that the case Lam uses. Their statements, as Lean checks them:

```lean
example (h : Good A t) : Halts t := good_halts h

example (h : Steps t u) (g : Good A u) : Good A t :=
  good_backward h g

example (g : Good A t) (s : Steps t u) : Good A u :=
  good_forward g s

example (h : HasType Γ t A) (σ : Nat → Tm)
    (hσ : ∀ {i B}, Lookup Γ i B → Good B (σ i)) :
    Good A (sub σ t) :=
  fundamental h σ hσ

example (h : HasType [] t A) : Halts t := normalize h

example : Halts flipLet := normalize flipLet_typed

end Simple
```

The last example is Example 3.2 once more: we ran $`\mathsf{flipLet}` by hand, and the theorem says that it halts without running it. The theorem gives no bound on the number of steps, and the value reached may be an abstraction, as for $`\lambda x.\,m`. The definition of $`\mathrm{Good}` is a recursion on the type, which works because the types of Part 1 are finite trees of $`\mathsf{Bool}` and arrows that mention no terms. In Part 2 a type contains terms, and this recursion has no base; normalization there is a much harder theorem, which this book does not prove (Chapter 5, Section 5.10).

# 3.9 New Lean Constructs in This Chapter
%%%
tag := "ch24-s9"
number := false
%%%

Later chapters use these constructs without further explanation.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `rcases h with p | q`
  * Splits a disjunction `h : P ∨ Q` into two goals, one with `p : P` and one with `q : Q`; the pattern `⟨u, s⟩` splits an existential or a conjunction, and patterns nest.
  * 3.6
*
  * `obtain ⟨b, rfl⟩ := e`
  * `rcases` on a proof term; the pattern `rfl` substitutes an equation that the proof carries, eliminating one of its sides.
  * 3.6
*
  * `Or.inl h`, `Or.inr h`
  * Evidence for the left or the right side of a disjunction, also written `.inl h` and `.inr h`.
  * 3.6
*
  * `inductive Steps … where | refl | head`
  * A reflexive–transitive closure defined directly: one constructor for the empty path and one that puts a step in front of a path.
  * 3.6
*
  * `rename_i x y z`
  * Gives names to the last inaccessible hypotheses of the context, in order of appearance.
  * 3.6
*
  * `subst_vars`
  * Replaces every variable that a hypothesis `x = e` or `e = x` equates with an expression, and removes the hypothesis.
  * 3.6
*
  * `simp [d] at h`
  * Rewrites the hypothesis `h` instead of the goal, unfolding the definition `d`.
  * 3.6
*
  * `simp_all [d]`
  * Simplifies all hypotheses and the goal together, each with the others, and unfolds `d`; closes goals that follow from the context.
  * 3.6
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.
