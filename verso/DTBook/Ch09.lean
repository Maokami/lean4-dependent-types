import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch09
import DTBook.Ch08
import DTBook.Ch06
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Soundness of the Checker" =>
%%%
tag := "ch09"
file := "chapter-09"
number := false
%%%

:::chapterGuide
*In this chapter.* Prove that every successful run of synthesis or checking produces a well-formed context and a typing derivation, recover derivations for the reader, and discuss completeness.

*Prerequisites.* Chapter 8 (the bidirectional checker, comparison certificates, and fuel budgets).

*Next.* Part 4 extends the language and checker with natural numbers and induction ([Chapter 10](chapter-10/index.html)), then proves confluence and end-to-end execution safety ([Chapter 11](chapter-11/index.html)).
:::

*Lean 4* · [DTBook.Demo.Ch09](lean/Ch09.html) (`core_sound`, `infer_sound`, `check_sound`) · [DTBook.Demo.Ch08](lean/Ch08.html) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [soundness](glossary/index.html#term-soundness)
  * `infer_sound`, `check_sound`
  * Guarantee that every `.ok` checker response recovers a valid declarative `Has` derivation
  * [§9.1](chapter-09/index.html#ch09-v2-s1)
*
  * [completeness (type inference)](glossary/index.html#term-completeness-type-inference)
  * $`\Gamma \vdash t : A \implies \text{ok}`
  * Converse property asking whether every derivable term is accepted (refuted for bare lambdas)
  * [§9.1](chapter-09/index.html#ch09-v2-s1)
*
  * [conversion certificate](glossary/index.html#term-conversion-certificate)
  * `Certificate A B`
  * Middle `Conv` premise extracted from `whnf` or `compare` when assembling `Has.conv`
  * [§9.1](chapter-09/index.html#ch09-v2-s1)
*
  * [well-formed context](glossary/index.html#term-well-formed-context)
  * `WF Γ`
  * Context validity established from `context n Γ = .ok ()` before core checking runs
  * [§9.2](chapter-09/index.html#ch09-v2-s2)
:::

What evidence does a successful check leave behind? A successful run on the annotated signal reader contains the information needed to rebuild its typing derivation. We follow the run to prove soundness, then examine why a rejected run alone does not settle whether a derivation exists.

In [Chapter 10](chapter-10/index.html) we use the extended checker on reply sequences and induction proofs.

# 9.1 What Soundness Promises
%%%
tag := "ch09-v2-s1"
number := false
%%%

Theorems 9.1 and 9.2 recover the derivations from successful synthesis and checking.

Read soundness as “if the checker says yes, a typing derivation exists.” Its converse, *completeness*, reads “if a typing derivation exists, the checker says yes.” The two run in opposite directions between a function and a relation. Soundness starts from an answer of the function `Dep.Check.infer` and produces a derivation of the relation `Has`. Completeness would start from a derivation and predict an answer. This book proves soundness. Section 9.7 reads rejections, and Section 9.8 gives a counterexample to completeness on unannotated inputs.

The promised derivation has the very type the checker returned, or the very expected type the caller wrote, not merely a convertible one. It lives in the context that the caller supplied, and the theorem also certifies that this context is well formed.

Here is the idea in miniature. Recall that $`T(b)` is Chapter 4's conditional type, $`\mathsf{Bool}` when $`b` is true and $`\mathsf{Bool}\to\mathsf{Bool}` otherwise, and that to classify an expression is to synthesize a universe $`\mathsf{U}_i` for it (Section 8.2). Ask the checker whether $`\mathsf{true}` fits $`T(\mathsf{true})` in the empty context. It first classifies the expected type by If in synthesis: it checks the condition at $`\mathsf{Bool}`, synthesizes $`\mathsf{U}_0` for the first branch, and checks that the second branch is also in $`\mathsf{U}_0`. Next, the literal synthesizes $`\mathsf{Bool}` by Lit. Finally comparison reduces $`T(\mathsf{true})` to $`\mathsf{Bool}` by If-True in conversion, finds two identical trees and returns a certificate of $`\mathsf{Bool}\equiv T(\mathsf{true})`. These three results are exactly the three premises of Conv:

$$`\dfrac{\vdash\mathsf{true}:\mathsf{Bool}\qquad\mathsf{Bool}\equiv T(\mathsf{true})\qquad\vdash T(\mathsf{true}):\mathsf{U}_0}{\vdash\mathsf{true}:T(\mathsf{true})}\ \textsf{Conv}`

Each premise came from one step of the run. The whole chapter generalizes this reading: every premise that the checker establishes becomes a premise of a declarative rule, and the shape of the run decides which rule.

# 9.2 Stating Soundness
%%%
tag := "ch09-v2-s2"
number := false
%%%

The public functions of Chapter 8 first validate the context with `context`, oldest assumption first, and then run the core functions `inferCore`, `checkCore` and `classify`. A success of `infer` therefore says something about the context too, and the theorems put the well-formedness of the context into their conclusions instead of their premises.

*Theorem 9.1 (Soundness of synthesis).* For every budget $`n`, context $`\Gamma`, term $`t` and expression $`A`, if `infer n Γ t = ok A`, then $`\vdash\Gamma` and $`\Gamma\vdash t:A`.

*Theorem 9.2 (Soundness of checking).* For every budget $`n`, context $`\Gamma` and expressions $`t` and $`A`, if `check n Γ t A = ok ()`, then $`\vdash\Gamma`, $`\Gamma\vdash A:\mathsf{U}_i` for some level $`i`, and $`\Gamma\vdash t:A`.

Both theorems hold for every budget: a successful run did all its work within its limit, so the proof never needs the size of the limit. The premises name only a success, and the theorems are silent about `mismatch` and `exhausted`. Theorem 9.2 has one conclusion more, that the expected type is a type. In checking, $`A` is an input that the checker does not trust. Every checking run of Chapter 8 starts by classifying it, and that classification is the source of the extra conclusion.

In Lean the two theorems are `Dep.Check.infer_sound` and `Dep.Check.check_sound` in the companion file `DTBook/Demo/Ch09.lean`:

```lean
namespace Dep.Check

example {n : Nat} {Γ : List E} {t A : E}
    (h : infer n Γ t = .ok A) : WF Γ ∧ Has Γ t A :=
  infer_sound h

example {n : Nat} {Γ : List E} {t A : E}
    (h : check n Γ t A = .ok ()) :
    WF Γ ∧ (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A :=
  check_sound h

end Dep.Check
```

:::disclosure
Lean 4 formalization · `Dep.Check.core_sound`

The companion module `DTBook.Demo.Ch09` proves the mutual soundness theorem `core_sound` and derives `infer_sound` and `check_sound` from it. [View full proof](lean/Ch09.html#core_sound).
:::

:::annotatedFormula
Anatomy of the Public Synthesis and Checking Soundness Theorems

$$`\underbrace{\mathtt{infer}\ n\ \Gamma\ t = \mathtt{ok}\ A}_{\text{1. fueled synthesis run}} \;\Longrightarrow\; \vdash \Gamma \;\land\; \Gamma \vdash t : A, \qquad \underbrace{\mathtt{check}\ n\ \Gamma\ t\ A = \mathtt{ok}\ ()}_{\text{2. fueled checking run}} \;\Longrightarrow\; \vdash \Gamma \;\land\; \underbrace{(\exists i,\ \Gamma \vdash A : \mathsf{U}_i)}_{\text{3. target universe proof}} \;\land\; \Gamma \vdash t : A`

* *1. Fuel-independent synthesis guarantee:* Whatever positive budget $`n` sufficed for `infer`, the run recovers `WF Γ` and `Has Γ t A` at the *exact* returned tree $`A`.
* *2 & 3. Untrusted target classification:* Because `checkCore` classifies its input $`A` up front, `check_sound` additionally produces `Has Γ A (.univ i)`, supplying premise (3) for every recovered `Has.conv` step.
:::

:::figureDiagram "ch09-soundness-bridge"
Soundness bridge from algorithmic `infer`/`check` runs (`Result E` / `Result Unit`) and `Conv` certificates back to declarative `WF Γ` and `Has Γ t A` derivations.
:::

Why classify the expected type at all? A checker that only synthesizes a type for the term and compares it with the expected type looks reasonable, and by Lemma 8.4 every yes would come with a conversion. The following function is that direction switch on its own, built from the real synthesis and comparison of Chapter 8 with the classification left out. It is not a whole checker: it validates no context and has none of the dedicated checking cases for λ-abstractions, pairs, reflexivity and conditionals.

```lean
namespace Dep.Check

def checkSkippingTarget (fuel : Nat) (Γ : List E)
    (t A : E) : Result Unit := do
  let B ← inferCore fuel Γ t
  let _ ← compare fuel B A
  pure ()

example : checkSkippingTarget 8 [] (.lit true)
    (.ite (.lit true) .bool (.lit true)) = .ok () := rfl

example : check 8 [] (.lit true)
    (.ite (.lit true) .bool (.lit true)) = .mismatch := rfl

end Dep.Check
```

The expected type is $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`. The literal synthesizes $`\mathsf{Bool}`, comparison reduces the conditional by If-True in conversion to $`\mathsf{Bool}`, and the shortcut answers yes. The real checker first classifies the expected type. Synthesis for the conditional gets $`\mathsf{U}_0` from the first branch and checks the second branch, the literal $`\mathsf{true}`, at $`\mathsf{U}_0`. That check compares $`\mathsf{Bool}` with $`\mathsf{U}_0`, two different trees without a step, and the answer is `mismatch`.

Does a derivation stand behind the shortcut's yes? Suppose there is one for $`\vdash\mathsf{true}:\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`. It can only end in Lit or Conv, since those are the only rules whose conclusion types a literal. Lit gives $`\mathsf{Bool}`, which is a different tree, so the derivation ends in Conv, and its third premise classifies the conditional. One branch of the conditional is the literal $`\mathsf{true}`, so that classification needs $`\mathsf{true}` and $`\mathsf{Bool}` to have one common type, and then $`\mathsf{Bool}` would have to be convertible to $`\mathsf{U}_0`. The companion file proves this implication by induction on derivations:

```lean
namespace Dep.Check

example (h : Has [] (.lit true)
    (.ite (.lit true) .bool (.lit true))) :
    Conv .bool (.univ 0) :=
  unclassified_target_conv h

end Dep.Check
```

[Chapter 11](chapter-11/index.html#ch11-v2-s5) separates $`\mathsf{Bool}` from $`\mathsf{U}_0`: they are distinct normal forms and so cannot reduce to a common one. By that separation, no derivation corresponds to the shortcut's success, and a soundness theorem in the form of Theorem 9.2 would be false for it. Each application of Conv requires a derivation for the term at its original type, a conversion between the two types, and evidence that the target has a universe type. Classifying the outer expected type once would leave the classifications of intermediate targets to be justified. The soundness proof must supply that evidence for each use of Conv. This implementation obtains it during the run: `checkCore` first classifies its expected type. Another design could obtain the evidence from a metatheorem instead, as Section 9.3 discusses.

# 9.3 Assembling the Application Case
%%%
tag := "ch09-v2-s3"
number := false
%%%

The proof of the two theorems goes through the core functions one case at a time. The application case shows every ingredient, so we assemble it first. The checker's rule from Section 8.2 has four premises and returns the codomain with the argument substituted:

$$`\dfrac{\Gamma\vdash f\Rightarrow F\quad F\Downarrow_h\Pi x{:}A.\,B\quad\Gamma\vdash(\Pi x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma\vdash a\Leftarrow A}{\Gamma\vdash f\,a\Rightarrow B[a/x]}\ \textsf{Π-Elim}`

Suppose this run succeeded and returned $`B[a/x]`. The proof may assume soundness for the four premises, because each premise ran with a smaller budget. Synthesis for $`f` gives a derivation $`\Gamma\vdash f:F`. Head reduction is not a typing premise, but its success carries the certificate $`F\equiv\Pi x{:}A.\,B` (Definition 8.2). Classification of the exposed product gives $`\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i`. Checking the argument gives $`\Gamma\vdash a:A`. Two declarative rules assemble these four facts into the conclusion:

$$`\dfrac{\dfrac{\Gamma\vdash f:F\qquad F\equiv\Pi x{:}A.\,B\qquad\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i}{\Gamma\vdash f:\Pi x{:}A.\,B}\ \textsf{Conv}\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B[a/x]}\ \Pi\textsf{-Elim}`

Π-Elim needs the function at a product, and the synthesized $`F` need not be one: in the reader call it is the conditional $`T(\mathsf{false})`. Conv moves $`f` from $`F` to the exposed product, and Conv has three premises. The certificate of head reduction supplies the middle one. The third premise asks for the formation of the *target* product, and this is why Chapter 8 classifies the exposed head even when it is written exactly like the input type.

Could we do without that classification? Even if we knew $`\Gamma\vdash F:\mathsf{U}_k`, passing to $`\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_k` would need computation to preserve typing. For the dependent language that is part of the preservation theorem which Section 5.10 left outside the book. The explicit classification replaces a missing theorem by a test that the checker performs on every run.

The budget makes the induction work. With budget $`n+1`, `inferCore` runs every premise with budget $`n`, so soundness of the three core functions at $`n` covers each typing premise. Head reduction needs no hypothesis, because its certificate is part of its answer.

The conclusion is $`\Gamma\vdash f\,a:B[a/x]`. Is $`B[a/x]` itself a type? Theorem 9.1 does not claim it, but the run contains the evidence. The classification of $`\Pi x{:}A.\,B` synthesized a universe for the product, and synthesis for a product is the Π-Form case. That case classified $`A` in $`\Gamma` and $`B` in $`\Gamma,x{:}A`, with smaller budgets. So the run contains a classification of the codomain, and soundness at that smaller budget gives $`\Gamma,x{:}A\vdash B:\mathsf{U}_j`. With $`\Gamma\vdash a:A` from the argument check, the second half of Lemma 5.4 gives $`\Gamma\vdash B[a/x]:\mathsf{U}_j`. The companion's `Dep.Check.infer_typed` states this for every successful synthesis: in a well-formed context, the type that synthesis returns is a type. Second projection and transport reuse this reasoning. The variable case is the one place that needs a well-formed context, because only such a context guarantees that its entries are types.

Run this on the reader call of Section 8.2, with $`F_r=\Pi b{:}\mathsf{Bool}.\,T(b)`. In the inner application, head reduction of $`F_r` stops at once with Refl, $`F_r` is classified at level $`0`, and $`\mathsf{false}` is checked at $`\mathsf{Bool}`, giving $`T(\mathsf{false})`. In the outer application, head reduction takes the If-False step in conversion to $`\mathsf{Bool}\to\mathsf{Bool}`, the arrow is classified at level $`0`, and $`\mathsf{true}` is checked at $`\mathsf{Bool}`. The assembly for the outer application is

$$`\dfrac{\dfrac{\vdash(\mathsf{read}:F_r)\ \mathsf{false}:T(\mathsf{false})\qquad T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}\qquad\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0}{\vdash(\mathsf{read}:F_r)\ \mathsf{false}:\mathsf{Bool}\to\mathsf{Bool}}\ \textsf{Conv}\qquad\vdash\mathsf{true}:\mathsf{Bool}}{\vdash(\mathsf{read}:F_r)\ \mathsf{false}\ \mathsf{true}:\mathsf{Bool}}\ \Pi\textsf{-Elim}`

The instance of the constant codomain $`\mathsf{Bool}` is $`\mathsf{Bool}`. This is the derivation that Section 5.4 described for the unannotated call, with the annotation rule Ann above the inner application and the conversion $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}` of Theorem 4.3 as the middle premise of Conv.

Homework 8.4 adds a send form at the checker’s entry point. It delegates ordinary terms to `infer`, but sends the pair with an annotated reader directly to `check` at `Packet`. Its equations fix the returned answer for every context and budget. To turn a successful extension run into a derivation, one would then apply checking soundness to the pair. The function version used in Section 9.7 instead writes sending as an annotated lambda applied to a mode. The ordinary synthesis rule exposes and classifies the product, then checks the argument at its domain. Its soundness proof uses these results to assemble the application derivation. In both cases, the typing conclusion depends on the corresponding run succeeding.

# 9.4 The Remaining Cases
%%%
tag := "ch09-v2-s4"
number := false
%%%

The core lemma states three things at once for a budget $`n`. If `inferCore n Γ t = ok A`, then $`\Gamma\vdash t:A`. If `checkCore n Γ t A = ok ()`, then $`\Gamma\vdash A:\mathsf{U}_i` for some $`i` and $`\Gamma\vdash t:A`. If `classify n Γ A = ok i`, then $`\Gamma\vdash A:\mathsf{U}_i`. None of the three mentions well-formedness of $`\Gamma`. Var looks up its entry in the context, but no rule of `Has` requires the whole context to be well formed (Chapter 4). The proof is by induction on $`n`. With budget zero all three functions answer `exhausted`, and there is nothing to prove. For budget $`n+1` we go through the cases of each function, assuming the three statements for budget $`n`.

*Proof strategy.* Induct on the fuel budget `n : Nat` using the combined three-conjunct invariant `CoreSound n` (`inferCore`, `checkCore`, and `classify` simultaneously), universally quantifying over `Γ`, `t`, and `A` *inside* each conjunct so recursive calls under binders (`A :: Γ`) and across direction switches at budget `n` match the induction hypothesis directly.

_Case Var._ Lookup returns the stored entry with its indices raised once for each binder that it passes, including the binder of the entry itself. A successful lookup gives a `Lookup` derivation by induction on the list, and Var concludes. _Cases Univ, Bool-Form and Lit_ return the type that the rule of the same name gives.

_Cases Π-Form, Σ-Form and Id-Form._ For Id-Form, the carrier is classified and both endpoints are checked at it, which are the rule's premises. For the other two, the run classified $`A` in $`\Gamma` and $`B` in $`\Gamma,x{:}A`. The induction hypothesis turns both into derivations into $`\mathsf{U}_i` and $`\mathsf{U}_j`, and the formation rule concludes at $`\mathsf{U}_{\max(i,j)}`, which is the type the run returned.

_Case Ann._ The run checked $`t` at the written type $`A` and returned $`A`. The hypothesis for checking gives both premises of Ann at once, $`\Gamma\vdash A:\mathsf{U}_i` and $`\Gamma\vdash t:A`, because every checking run classifies its target.

_Case If (synthesis)._ The condition checked at $`\mathsf{Bool}`, the first branch synthesized $`A` and the second checked at $`A`. The If rule takes exactly these three derivations.

_Case Bool-Elim._ The run checked the condition $`q` at $`\mathsf{Bool}`, classified the family $`P` in $`\Gamma,z{:}\mathsf{Bool}`, and checked the branches at $`P[\mathsf{true}/z]` and $`P[\mathsf{false}/z]`. These are the four premises of Bool-Elim in Definition 5.2. The run returned $`P[q/z]`, the rule's conclusion. Neither the checker nor the proof computes the condition.

_Cases Σ-Fst and Σ-Snd._ These repeat the application case with a Σ-type. Synthesis for $`p` gives $`\Gamma\vdash p:S`, head reduction certifies $`S\equiv\Sigma x{:}A.\,B`, and classification of the exposed Σ-type supplies the third premise of Conv. Then Σ-Fst concludes $`\mathsf{fst}\ p:A`, and Σ-Snd concludes $`\mathsf{snd}\ p:B[\mathsf{fst}\ p/x]`, the type that the run built from the same projection.

_Case Transport._ Synthesis for the evidence $`h` gives $`\Gamma\vdash h:I`. Head reduction certifies $`I\equiv\mathrm{Id}_A(a,b)`, and classification of the exposed identity type completes Conv, so $`\Gamma\vdash h:\mathrm{Id}_A(a,b)`. The run classified the family $`P` in $`\Gamma,x{:}A`, using the carrier it had just read off, and checked $`r` at $`P[a/x]`. Transport from Definition 7.2 takes these three derivations and concludes $`P[b/x]`, the type the run returned.

A λ-abstraction, a pair and a reflexivity proof make synthesis answer `mismatch` and need no argument there. Every checking run starts with a classification of its target. The induction hypothesis turns it into $`\Gamma\vdash A:\mathsf{U}_k`, which gives the second conclusion of the checking statement at once and serves as the third premise of every Conv back to $`A`.

_Case Π-Intro._ The run exposed $`A\Downarrow_h\Pi x{:}D.\,C`, classified the product and checked the body at $`C` in $`\Gamma,x{:}D`. Π-Intro gives $`\Gamma\vdash\lambda x.\,b:\Pi x{:}D.\,C`. Reverse the certificate by Sym to get $`\Pi x{:}D.\,C\equiv A`, and apply Conv with the classification of $`A`. The case uses both classifications: the product's for Π-Intro, and that of $`A` for Conv.

_Case Σ-Intro._ The run exposed $`\Sigma x{:}D.\,C`, classified it, checked $`a` at $`D` and $`b` at $`C[a/x]`. Σ-Intro concludes $`\langle a,b\rangle:\Sigma x{:}D.\,C`, and Conv with the reversed certificate returns to $`A`.

_Case Id-Refl._ The run exposed $`\mathrm{Id}_T(l,r)`, classified it, checked $`a` at $`T`, and compared $`a` with $`l` and with $`r`. Id-Refl gives $`\mathsf{refl}\ a:\mathrm{Id}_T(a,a)`. Lemma 8.4 gives $`a\equiv l` and $`a\equiv r`, and the congruence for identity types turns them, with Refl on the carrier, into $`\mathrm{Id}_T(a,a)\equiv\mathrm{Id}_T(l,r)`. A first Conv uses the classification of $`\mathrm{Id}_T(l,r)`, and a second returns to $`A`. Id-Refl's demand that both endpoints share one origin is met by the checker's two comparisons.

_Case If (checking)._ The If rule applies directly at $`A`.

_Case Conv._ Every other term reaches the direction switch. The run synthesized $`B`, and comparison certified $`B\equiv A` by Lemma 8.4. Conv takes the synthesized derivation, the certificate and the classification of $`A`. This is the case of Section 9.1, and the one the shortcut checker of Section 9.2 left without its third premise.

_Classification._ The run synthesized some $`U` for $`A` and head reduction certified $`U\equiv\mathsf{U}_i`. Conv with $`\Gamma\vdash\mathsf{U}_i:\mathsf{U}_{i+1}` from Univ gives $`\Gamma\vdash A:\mathsf{U}_i`.

The context lemma is a shorter induction on the budget: if `context n Γ = ok ()`, then $`\vdash\Gamma`. The empty context is WF-Empty. For $`\Gamma,x{:}A`, the run validated $`\Gamma` with a smaller budget and classified $`A` in $`\Gamma`, so the hypothesis, the core lemma and WF-Ext conclude. Theorems 9.1 and 9.2 combine the context lemma with the first and second statements of the core lemma.

# 9.5 Lean: A Proof That Follows the Functions
%%%
tag := "ch09-v2-s5"
number := false
%%%

The Lean proof follows the definitions in the same order as the cases of Section 9.4. Its first tool takes apart a successful `do` block. A block `let x ← r; rest` means `r >>= fun x => rest`, so a success of the whole block is a success of `r` followed by a success of the rest. The companion file states this as a lemma for `simp`:

```lean
namespace Dep.Check

example {α β : Type} {r : Result α} {f : α → Result β}
    {b : β} :
    r.bind f = .ok b ↔ ∃ a, r = .ok a ∧ f a = .ok b := by
  unfold Result.bind
  split
  · simp
  · simp
  · simp

end Dep.Check
```

After `unfold Result.bind`, the left side of the goal is a `match r with …`. The tactic `split` finds the first `match` or `if` in the goal and makes one goal per branch. In each goal the `match` is replaced by that branch, and a hypothesis records which pattern the matched expression has; for a variable such as `r`, Lean substitutes the pattern instead. Here the three goals are `ok a`, `mismatch` and `exhausted`, and `simp` closes each. The variant `split at h` does the same for a `match` inside a hypothesis `h`. A wildcard branch also receives hypotheses saying that the earlier patterns did not match. The danger is that `split` gives no names: the generated variables must be named with `rename_i` from Chapter 3 or by a later `obtain`.

The companion's lemma `bind_eq_ok` states the same fact for `>>=`, the form that `do` produces. With it, `simp only [inferCore, bind_eq_ok] at h` unfolds one equation of `inferCore` and turns a successful run into a chain of existential statements, one per premise. A second simple fact concerns constructors. If `h : Result.ok a = Result.ok b`, then `injection h with h'` gives `h' : a = b`, because two applications of the same constructor are equal only when their arguments are. Applied to two different constructors, as in `.mismatch = .ok b`, `injection` closes the goal. Lean computes the two sides before it compares their constructors, so `injection` also applies when one side is a function call that computes to a constructor:

```lean
namespace Dep.Check

example {n l : Nat} {Γ : List E} {A : E}
    (h : inferCore (n+1) Γ (.univ l) = .ok A) :
    Has Γ (.univ l) A := by
  injection h with h
  subst h
  exact .univ

end Dep.Check
```

The call `inferCore (n+1) Γ (.univ l)` computes to `.ok (.univ (l+1))`, so `injection` gives `.univ (l+1) = A`. The tactic `subst` then replaces `A` (Chapter 7). If a call computes to `mismatch` instead, as synthesis does for a λ-abstraction, `cases h` closes the goal, because no constructor of `Eq` relates different constructors.

The core lemma is one statement about a budget, so that induction on the budget has all three functions in its hypothesis:

```lean
namespace Dep.Check

example (n : Nat) : CoreSound n =
    ((∀ {Γ t A}, inferCore n Γ t = .ok A → Has Γ t A) ∧
     (∀ {Γ t A}, checkCore n Γ t A = .ok () →
        (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A) ∧
     (∀ {Γ A i}, classify n Γ A = .ok i →
        Has Γ A (.univ i))) :=
  rfl

end Dep.Check
```

The zero case needs no argument: each function answers `exhausted` at once, which cannot equal `ok`. The tactic `intros` introduces every binder that the goal shows, at once and under inaccessible names; it does not unfold definitions to find more. Then `rename_i h` names the last hypothesis, the failed equation:

```lean
namespace Dep.Check

example : CoreSound 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> rename_i h <;> cases h

end Dep.Check
```

The theorem `core_sound` proves `CoreSound n` by `induction n with`. This is induction that follows a function definition: the recursion of the three functions decreases the budget by one at every call between them, so the induction hypothesis is exactly what each recursive call needs. The statement quantifies over $`\Gamma`, $`t` and $`A` inside each conjunct, so the hypothesis applies to the extended contexts of a λ-body or a family. The successor case splits into three goals, one per function. In the synthesis goal, `cases t with` produces one goal per constructor, and each goal follows one branch of `inferCore`. The application case is the argument of Section 9.3 in Lean:

```lean
namespace Dep.Check

example {n : Nat} {Γ : List E} {f a A : E}
    (ihInfer : ∀ {Γ t A}, inferCore n Γ t = .ok A →
      Has Γ t A)
    (ihCheck : ∀ {Γ t A}, checkCore n Γ t A = .ok () →
      (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A)
    (ihClassify : ∀ {Γ A i}, classify n Γ A = .ok i →
      Has Γ A (.univ i))
    (h : inferCore (n+1) Γ (.app f a) = .ok A) :
    Has Γ (.app f a) A := by
  simp only [inferCore, bind_eq_ok] at h
  obtain ⟨F, hf, ⟨head, hF⟩, -, h⟩ := h
  simp only at h
  split at h
  · rename_i D C
    simp only [bind_eq_ok, pure_eq_ok] at h
    obtain ⟨i, hhead, ⟨⟩, ha, rfl⟩ := h
    have hf' : Has Γ f (.pi D C) :=
      .conv (ihInfer hf) hF (ihClassify hhead)
    exact .app hf' (ihCheck ha).2
  · cases h

end Dep.Check
```

After the first `simp only`, `h` says that synthesis for `f` returned some `F`, that head reduction returned an expression `head` with a certificate `hF : Conv F head`, and that the rest of the block succeeded. The pattern `-` drops the equation for head reduction, which the proof no longer needs, and the second `simp only` reduces the projection of the pair to `head`. Now `split at h` splits the checker's `match head with`. In the first goal `head` is a product, whose parts `rename_i` names `D` and `C`. In the second the checker answered `mismatch`, which cannot equal `ok A`. In the first goal the pattern `⟨⟩` matches the `()` of the argument check, and `rfl` substitutes `inst C a` for `A`. The two last lines are the derivation tree of Section 9.3.

The context lemma shows the other form of induction on a budget. Its recursive call validates the tail of the context, so the context must vary in the induction hypothesis:

```lean
namespace Dep.Check

example {n : Nat} {Γ : List E}
    (h : context n Γ = .ok ()) : WF Γ := by
  induction n generalizing Γ with
  | zero => cases h
  | succ n ih =>
    cases Γ with
    | nil => exact .nil
    | cons A Γ =>
      simp only [context, bind_eq_ok] at h
      obtain ⟨⟨⟩, hΓ, i, hA, -⟩ := h
      exact .cons (ih hΓ) ((core_sound n).2.2 hA)

end Dep.Check
```

Without `generalizing Γ`, the hypothesis `ih` would speak about the original `Γ` only, and the call `ih hΓ` on the tail would fail to typecheck. The same rule from Chapter 1 applies here: generalize everything that a recursive call changes.

*Common pitfall: why structural induction on syntax or a fixed context gets stuck on `core_sound`.* Learners proving soundness for a simply typed checker usually start with `induction t`, because every recursive call in a simply typed algorithm inspects a direct subterm of `t`. In `Dep.Check`, `induction t` hits a wall immediately in both `Π-Elim` and `Σ-Intro`! In `inferCore (n+1) Γ (.app f a)`, after synthesizing `F` for `f`, `whnf n F` computes `.pi D C` and `inferCore` calls `classify n Γ (.pi D C)`. Because `whnf` performs arbitrary β-contractions, conditionals, and projections inside `F`, the resulting expression `.pi D C` is *not* a subterm of `f`, `a`, or `.app f a`—and can easily contain more constructors than `.app f a` itself; similarly, `Σ-Intro` calls `checkCore` against `inst C a`, which is not a subterm of `t` or of the input type. Inducting on the fuel budget `n : Nat` unsticks every case at once because `classify n Γ (.pi D C)` and `checkCore n Γ b (inst C a)` run at predecessor budget `n` regardless of expression size. A second trap is fixing `Γ` outside the invariant (`∀ n, CoreSoundAt Γ n` without `generalizing Γ`): whenever `Π-Form`, `Π-Intro`, `Bool-Elim`, or `Transport` recurses in an extended context `D :: Γ`, a fixed-context induction hypothesis applies only to `Γ` and cannot discharge the call on `D :: Γ`. Quantifying `∀ {Γ t A}` *inside* each conjunct of `CoreSound n` makes the budget-`n` hypothesis apply to every extended context simultaneously.

A few habits keep these proofs short and keep them working when the checker changes. Unfold one equation at a time with `simp only [inferCore, bind_eq_ok] at h`; a bare `simp [inferCore] at h` may keep unfolding calls whose budget is a numeral. Destructure the premises with `obtain` in the order of the `do` block, so that a reordering breaks exactly the case it changed. Write `cases t with` with one named alternative per constructor, so that a new constructor is reported as a missing alternative. Prefer `split at h` to a manual `cases` on the matched expression, because `split` follows whatever patterns the current definition uses. Finally, `#print axioms` lists every axiom that a declaration depends on, through every lemma it uses:

```lean
#print axioms Dep.Check.infer_sound
#print axioms Dep.Check.check_sound
```

Both answers are `[propext, Quot.sound]`, standard axioms that the rewriting tactics use. Neither theorem depends on `Classical.choice` or on `sorryAx`, the axiom behind an unfinished `sorry`. The command answers a question that elaboration does not: a proof that elaborates can still use a lemma whose proof was left as `sorry`.

# 9.6 Recovering the Reader's Derivations
%%%
tag := "ch09-v2-s6"
number := false
%%%

Chapter 8 ended with a successful check of the reader at $`F_r=\Pi b{:}\mathsf{Bool}.\,T(b)`. Read that run backwards, from its innermost answers out, and the proof of Section 9.4 builds a derivation at each step.

Start with the classification of $`F_r`. Synthesis for the product classified $`\mathsf{Bool}` at level $`0` and $`T(b)` in the context $`b{:}\mathsf{Bool}`, where the conditional's If case checked $`b` at $`\mathsf{Bool}` and found both branches in $`\mathsf{U}_0`. The core lemma turns this into Π-Form, with a derivation of $`T(b):\mathsf{U}_0` in the place of Theorem 4.3's, followed by a Conv by Refl. Next comes the λ-case. Head reduction of $`F_r` stopped at once, the product was classified again, and the body was checked at $`T(b)` in the context $`b{:}\mathsf{Bool}`. The body is a case expression, which has no checking rule of its own, so it went through the direction switch. Its synthesis is the Bool-Elim case. The condition $`b` checks at $`\mathsf{Bool}` by Var and a comparison of identical trees. The family $`T(z)` is classified in the context with $`z` added. The true branch is checked at $`T(\mathsf{true})` as in the miniature of Section 9.1. The false branch $`\mathsf{flip}` is a λ. Head reduction of $`T(\mathsf{false})` exposes $`\mathsf{Bool}\to\mathsf{Bool}` by If-False, so the λ-case of Section 9.4 checks the body of $`\mathsf{flip}`, a plain conditional, at $`\mathsf{Bool}`. The result type is $`T(z)[b/z]=T(b)`, and comparison with the expected $`T(b)` succeeds on identical trees.

The result proves the judgment of `read_typed` in Section 5.6 with the same rules in the same places: Π-Intro over Bool-Elim, a family in $`\mathsf{U}_0`, and a Conv for each branch. It has three kinds of extra steps. A checking judgment that passed through the direction switch ends in a Conv whose certificate may be Refl. A λ ends in a Conv from the exposed product back to the expected type, here by Refl for the reader and by the reversed If-False step for $`\mathsf{flip}`. A classification ends in a Conv from the synthesized universe to the reported one. None of these changes the conclusion, and a person writing by hand would leave them out.

*Worked trace: the certificate-reversal `Has.conv` sandwich on the query branch.* Trace the exact declarative tree that `core_sound` assembles when `checkCore` checks the unannotated query reply $`\mathsf{flip}=\lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` against $`T(\mathsf{false})` in $`\Gamma_b = (b{:}\mathsf{Bool})`. First, `checkCore` classifies the untrusted input target $`T(\mathsf{false})`, yielding $`\Gamma_b \vdash T(\mathsf{false}) : \mathsf{U}_0`. Second, `whnf` reduces $`T(\mathsf{false}) \Downarrow_h (\mathsf{Bool}\to\mathsf{Bool})` and returns the *forward* certificate $`c : T(\mathsf{false}) \equiv (\mathsf{Bool}\to\mathsf{Bool})` (`Conv.iteFalse`). Third, `checkCore` classifies the exposed arrow $`\Gamma_b \vdash (\mathsf{Bool}\to\mathsf{Bool}) : \mathsf{U}_0` and checks the conditional body in $`\Gamma_b, x{:}\mathsf{Bool}`, so `Π-Intro` builds $`\Gamma_b \vdash \mathsf{flip} : \mathsf{Bool}\to\mathsf{Bool}`. Finally, to return $`\mathsf{flip}` at the caller's written target $`T(\mathsf{false})` rather than at the reduced arrow, `core_sound` reverses $`c` with `Conv.symm` and plugs the up-front target classification into the third premise of `Conv`:

$$`\dfrac{\dfrac{\Gamma_b\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0 \quad \Gamma_b,x{:}\mathsf{Bool}\vdash\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}:\mathsf{Bool}}{\Gamma_b\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}}\ \Pi\textsf{-Intro} \qquad (\mathsf{Bool}\to\mathsf{Bool})\equiv T(\mathsf{false}) \qquad \Gamma_b\vdash T(\mathsf{false}):\mathsf{U}_0}{\Gamma_b\vdash\mathsf{flip}:T(\mathsf{false})}\ \textsf{Conv}`

Notice why both universe classifications were used: `Π-Intro` demanded formation of the *reduced* arrow $`\mathsf{Bool}\to\mathsf{Bool}`, whereas the outer `Conv` demanded formation of the *unreduced* target $`T(\mathsf{false})` after reversing the `whnf` certificate.

*Corollary 9.3 (The reader's derivations from the checker).* $`\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)` and $`\vdash(\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b))\ \mathsf{false}\ \mathsf{true}:\mathsf{Bool}`. Both follow from successful runs of the checker: the first from `check` on the reader, by Theorem 9.2, and the second from `infer` on the annotated call, by Theorem 9.1.

In Lean the two runs are equalities that Lean decides by computing, and soundness converts them into derivations. The block depends on Chapter 5's `read`:

```lean -keep
namespace Dep.Check

theorem read_checked :
    Has [] read (.pi .bool (T (.var 0))) ∧
    Has [] (.app (.app (.ann read (.pi .bool (T (.var 0))))
      (.lit false)) (.lit true)) .bool := by
  have reader : check 32 [] read
      (.pi .bool (T (.var 0))) = .ok () := rfl
  have call : infer 32 []
      (.app (.app (.ann read (.pi .bool (T (.var 0))))
        (.lit false)) (.lit true)) = .ok .bool := by decide
  exact ⟨(check_sound reader).2.2, (infer_sound call).2⟩

end Dep.Check
```

In Section 5.6 we chose every rule, family and conversion. Here we wrote two expressions and a budget, Lean ran the checker, and the soundness theorems built the derivations. With the first conjunct, Π-Elim gives Theorem 5.3 for every closed Boolean $`q`. The smallest budgets that work are $`10` for the first run and $`13` for the second.

The same recovery works for the open examples of Chapters 6 and 7. The checker accepts the consumer of Theorem 6.3 at $`\mathsf{Packet}\to\mathsf{Bool}` and the moved reply of Theorem 7.3 at $`\mathsf{Packet}` in the context $`b,c{:}\mathsf{Bool},\ h{:}\mathrm{Id}_{\mathsf{Bool}}(b,c),\ r{:}T(b)`, which the Lean list writes newest first:

```lean -keep
namespace Dep.Check

example : Has [] consume (arr Packet .bool) := by
  have run : check 32 [] consume (arr Packet .bool) =
      .ok () := rfl
  exact (check_sound run).2.2

example :
    let Γ : List E := [T (.var 2),
      .id .bool (.var 1) (.var 0), .bool, .bool]
    WF Γ ∧ Has Γ (moveReply (.var 2) (.var 1) (.var 0))
      Packet := by
  intro Γ
  have run : check 32 Γ
      (moveReply (.var 2) (.var 1) (.var 0)) Packet =
      .ok () := rfl
  exact ⟨(check_sound run).1, (check_sound run).2.2⟩

end Dep.Check
```

The second example also recovers the well-formedness of the context: the oldest assumptions $`b` and $`c` are Booleans, the evidence type $`\mathrm{Id}_{\mathsf{Bool}}(b,c)` is classified in their context, and $`T(b)` is classified in the context that includes $`h`. Chapter 7 assumed that this context made sense, and here a single run of `context` establishes it.

*Which inputs does the checker accept?* A checker that always returns `mismatch` satisfies the implications about successful runs in Theorems 9.1 and 9.2 vacuously. The following equalities show that our checker does return successes. They cover the reader at its signature, the consumer applied to a concrete packet, and the transported reply packaged at its destination. The consumer needs a type annotation to synthesize in function position. The reflexivity witness in the transport also needs an annotation so that its identity type can be synthesized.

```lean -keep
namespace Dep.Check

theorem checker_accepts_part2_examples :
    check 32 [] read readerSignature = .ok () ∧
    infer 32 [] (.app (.ann consume (arr Packet .bool))
      (.pair (.lit false) flipBit)) = .ok .bool ∧
    check 32 [] (moveReply (.lit true)
      (.ann (.refl (.lit true))
        (.id .bool (.lit true) (.lit true)))
      (.lit true)) Packet = .ok () :=
  ⟨rfl, rfl, rfl⟩

end Dep.Check
```

# 9.7 What a Rejection Tells Us
%%%
tag := "ch09-v2-s7"
number := false
%%%

Soundness goes one way. It turns a yes into a derivation and says nothing about a `mismatch` or an `exhausted`. A rejection reports that one test in one run failed, or that the run did not finish. The following four rejections show what that report is worth.

```lean -keep
namespace Dep.Check

example : infer 32 [] read = .mismatch := rfl

example : check 9 [] read (.pi .bool (T (.var 0))) =
    .exhausted := rfl

example : infer 32 []
    (.app (.ann (.lam (.pair (.var 0) (.app read (.var 0))))
      (.pi .bool Packet)) flipBit) = .mismatch := rfl

example : check 32 [] (.univ 0) (.univ 0) = .mismatch := rfl

end Dep.Check
```

The first rejection concerns a derivable judgment. Synthesis for the bare reader fails at its λ, because a λ has no synthesis rule. Corollary 9.3 nevertheless gives $`\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)`. The `mismatch` says that synthesis was the wrong question, not that the reader has no type. The second rejection is the same check as in Corollary 9.3 with the budget $`9`, one less than the smallest that works. An `exhausted` answer says only that the run needed more steps, and Theorem 9.2 makes no claim about it.

The third rejection uses the function version of sending from Section 9.3. The program $`\mathsf{send}=\lambda b.\,\langle b,\mathsf{read}\ b\rangle` is annotated with $`\Pi b{:}\mathsf{Bool}.\,\mathsf{Packet}` and applied to $`\mathsf{flip}`. The checker exposes the annotation's product and checks the argument at the domain $`\mathsf{Bool}`. The argument is a λ, and checking a λ needs a product at the head of the expected type, but $`\mathsf{Bool}` has no step and is no product. This is the failed test. The corresponding declarative claim is that $`\mathsf{send}\ \mathsf{flip}` has no type at all. The test does not prove that claim. Suppose a derivation types the application. Inverting the annotation rule and using injectivity of products under conversion, which says that convertible products have convertible domains, we would need a type for $`\mathsf{flip}` convertible to $`\mathsf{Bool}`. A derivation for a λ ends in Π-Intro followed by conversions, so that type would also be convertible to some product, and excluding $`\mathsf{Bool}` there needs confluence again, as does injectivity itself. The execution shows why we want the rejection: the annotation is erased, the outer β step gives $`\langle\mathsf{flip},\mathsf{read}\ \mathsf{flip}\rangle`, Pair-R takes the β step of $`\mathsf{read}` to a case expression on $`\mathsf{flip}`, and Case-Cond cannot step on a λ. The pair is stuck before it becomes a value. The exercise sheet checks the last two states in Lean.

The fourth rejection is $`\mathsf{U}_0:\mathsf{U}_0`. Checking synthesizes $`\mathsf{U}_1` by Univ and compares it with $`\mathsf{U}_0`. Neither tree has a step and the levels differ. The declarative claim that no derivation of $`\vdash\mathsf{U}_0:\mathsf{U}_0` exists is stronger. Any derivation would end in Univ followed by conversions, so it would make $`\mathsf{U}_1` and $`\mathsf{U}_0` convertible, and the homework sheet proves that much in Lean. The last step, that distinct universes are not convertible, is once more a statement about all chains of conversions. The claim matters: Löh, McBride and Swierstra point out that their system, in which the kind of $`*` is $`*`, is unsound because Girard's paradox gives an inhabitant of any type, and that the standard fix is a hierarchy of universes ([§5, p. 1029](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=29)). Chapter 4 built that hierarchy into Univ. The constructor separation and universe injectivity of [Section 11.5](chapter-11/index.html#ch11-v2-s5) give the missing argument.

These cases separate three questions. Did the checker accept the term? That is a computation, decided by `rfl`. Is there a derivation? A yes settles it by Theorems 9.1 and 9.2, and the first example shows that a no does not. Is there no derivation? That needs an argument about all derivations, which for this language passes through conversion as a whole. Section 8.6 warned against reading `exhausted` as `mismatch`; soundness adds that neither answer proves that a derivation does not exist.

Compare the calls in this section with a failed comparison of the Boolean type and the lowest universe. Here `compare` finishes its traversals and sees different trees, so it returns `mismatch`. [Chapter 11](chapter-11/index.html#ch11-v2-s9) proves that a completed comparison with this answer rules out conversion. By contrast, `infer` on the bare reader returns `mismatch` at the λ without comparing types. An exhausted run reached its budget limit.

*Table 9.1 (Interpreting the checker's three responses).*

:::table +header
*
  * Procedure & response
  * Operational meaning
  * Declarative guarantee proved
  * What remains unsettled
*
  * `infer n Γ t = .ok A`
  * Context and synthesis completed within budget $`n`
  * `WF Γ ∧ Has Γ t A` (Theorem 9.1)
  * Whether $`t` terminates at runtime
*
  * `check n Γ t A = .ok ()`
  * Context, target classification, and check completed
  * `WF Γ ∧ (∃ i, Has Γ A (.univ i)) ∧ Has Γ t A` (Theorem 9.2)
  * Whether $`t` terminates at runtime
*
  * `compare n A B = .mismatch`
  * Both deep reductions finished at distinct normal trees
  * `¬ Conv A B` (Theorem 11.6, via confluence)
  * — (definitive non-convertibility)
*
  * `infer` / `check` `= .mismatch`
  * A head check, comparison, or missing synthesis rule failed
  * None from Theorems 9.1–9.2 alone
  * Derivable unannotated terms like `(λx. x) true` also trigger `.mismatch`
*
  * Any call `= .exhausted`
  * Fuel budget $`n` ran out before completion
  * None
  * Increasing $`n` may yield `.ok`, `.mismatch`, or `.exhausted`
:::

*What the book guarantees.* The results connect the small language’s execution rules to the dependent language’s typing rules and checker. Each row points to the argument you can check.

:::table +header
*
  * What we checked
  * Where to check it
*
  * In the simple language, a closed typed term is a value or takes a step. Each step preserves its type in the same context. After any finite run from a closed typed term the result is still a value or can step.
  * [Progress (3.2)](chapter-03/index.html#ch03-v2-s4), [preservation (3.3)](chapter-03/index.html#ch03-v2-s5), [type safety (3.4)](chapter-03/index.html#ch03-v2-s7).
*
  * In the simple language, a closed typed term has a finite execution to a value (weak normalization).
  * [Corollary 3.10](chapter-03/index.html#ch03-v2-s8).
*
  * In the dependent language, adding a fresh assumption preserves typing with indices shifted. A well-typed substitution preserves typing, substituting in both the term and its type.
  * [Section 5.7](chapter-05/index.html#ch05-v2-s7): `Has.weaken`, `Has.subst` and the single-substitution Lemma 5.4.
*
  * A successful comparison supplies a proof of conversion. Successful synthesis supplies a well-formed context and a typing derivation at the returned type. Successful checking also classifies the expected type in a universe.
  * [Comparison (Definition 8.3)](chapter-08/index.html#ch08-v2-s5) and [Theorems 9.1 and 9.2](chapter-09/index.html#ch09-v2-s2).
*
  * The checker accepts particular closed inputs for the reader, packet consumer and transported reply.
  * [Section 9.6](chapter-09/index.html#ch09-v2-s6): `checker_accepts_part2_examples`.
*
  * The dependent language has confluent parallel paths and execution safety for closed typed terms. Successful synthesis or checking of a closed term guarantees execution safety.
  * [Confluence](chapter-11/index.html#ch11-v2-s5) and [safety after checking](chapter-11/index.html#ch11-v2-s8).
*
  * A comparison that returns mismatch establishes non-convertibility. The unannotated application $`(\lambda x.\,x)\ \mathsf{true}` has type $`\mathsf{Bool}`, yet synthesis and checking reject it once the budget reaches the bare lambda. This refutes completeness on unannotated inputs. The book does not prove completeness with suitable annotations and sufficient fuel, normalization of the dependent language, decidability of conversion or consistency.
  * [Comparison and limits](chapter-11/index.html#ch11-v2-s9).
:::

# 9.8 Beyond This Book: Completeness
%%%
tag := "ch09-v2-s8"
number := false
%%%

A completeness theorem would run the other way: every derivable judgment is accepted by the checker. As stated, this is false for our checker, for a reason that has nothing to do with conversion. The term $`(\lambda x.\,x)\ \mathsf{true}` has the type $`\mathsf{Bool}` by Π-Intro and Π-Elim, but synthesis fails at the λ, just as it did for the bare reader. Checking against $`\mathsf{Bool}` fails too, at any budget large enough to reach the function, because the function position must still synthesize. A different completeness statement allows additional annotations and sufficient fuel. We do not prove such a statement for our checker. Dunfield and Krishnaswami call the right statement *annotatability*: every derivable judgment holds for some more annotated version of the term ([§3.2, p. 5](https://arxiv.org/pdf/1908.05839v2#page=5)), and for systems built by their recipe they prove it by induction on the declarative derivation ([§4.5.3, p. 12](https://arxiv.org/pdf/1908.05839v2#page=12)).

With dependent types and conversion, suppose $`\Gamma\vdash f:F` and $`F\equiv\Pi x{:}A.\,B`. Head reduction must expose the product within the budget. [Chapter 11](chapter-11/index.html#ch11-v2-s5) proves confluence and the separations $`\mathsf{Bool}\not\equiv\mathsf{U}_0` and $`\mathsf{U}_1\not\equiv\mathsf{U}_0`. This still leaves normalization for well-typed expressions and a completeness argument for annotated inputs. In the raw syntax, self-application $`(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)` reduces to itself.

In a simply typed calculus without conversion, consider abstractions that carry their parameter type. To infer an abstraction’s type, extend the context by the annotation, infer the body’s type, and form an arrow. For an application, infer the function’s arrow type and compare its domain with the inferred argument type by structural equality. These are the abstraction and application cases of a completeness proof by induction on the typing derivation: the induction hypotheses supply the types of the immediate subterms. This explains why completeness is within reach for that annotated calculus. Here synthesis has no parameter type to read from a bare λ, type comparison can require computation, and the available budget may run out.

The final argument connects successful checks with safety for closed programs. Continue with [the conclusion of Chapter 11](chapter-11/index.html#ch11-v2-s9).

::::proofExercise
*Board Exercise 9.1 (Why `checkSkippingTarget` violates Theorem 9.2).* Prove by induction on `Has` derivations (`unclassified_target_conv`) that if $`\vdash \mathsf{true} : \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}` were derivable in `Dep.Has`, then `Conv .bool (.univ 0)` would hold. Explain how Chapter 11's head separation turns this into a refutation of soundness for `checkSkippingTarget`.

:::disclosure
Proof outline

1. Generalize the term and type in `Has [] (.lit true) C` with `Conv C (.ite (.lit true) .bool (.lit true))` or inspect the final rules that can type `.lit true`: only `Has.lit` and `Has.conv` apply.
2. `Has.lit` yields target `.bool`, which is not syntactically equal to `.ite (.lit true) .bool (.lit true)`, so any derivation must end in `Has.conv` whose third premise classifies `.ite (.lit true) .bool (.lit true) : .univ i`.
3. Inverting `Has.ite` (modulo trailing `Has.conv` steps) requires both branches `.bool` and `.lit true` to share a type convertible to `.univ i`. Since `.bool` has types convertible to `.univ (j + 1)` and `.lit true` has types convertible to `.bool`, transitivity forces `Conv .bool (.univ 0)`, which Corollary 11.2 refutes. Hence `checkSkippingTarget 8 [] (.lit true) (.ite (.lit true) .bool (.lit true)) = .ok ()` has *no* declarative `Has` derivation.
:::
::::

# 9.9 New Lean Constructs in This Chapter
%%%
tag := "ch09-v2-s9"
number := false
%%%

The following constructs take apart the answers of a function and check what a proof depends on.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `split`, `split at h`
  * Make one goal for each branch of the first `match` or `if` in the goal or in `h`, recording which pattern applies.
  * 9.5
*
  * `injection h with h'`
  * From an equation between two applications of one constructor, obtain the equations of their arguments. Close the goal when the constructors differ.
  * 9.5
*
  * `induction n generalizing x with`
  * Induction that follows a function defined by recursion on `n`. Every variable that a recursive call changes must vary in the hypothesis.
  * 9.5
*
  * `intros`
  * Introduce every binder that the goal shows, under inaccessible names, without unfolding definitions.
  * 9.5
*
  * `#print axioms`
  * List the axioms that a declaration depends on, including `sorryAx` from an unfinished proof.
  * 9.5
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.

The method has a precedent in _The Hitchhiker's Guide to Logical Verification_. In §10.3, p. 144, it explains what soundness of a Hoare logic with respect to the big-step semantics means: whenever a triple is derivable, every execution satisfies it. In §11.7, p. 158, it validates a denotational semantics against the big-step one. A second description of a language is trusted once it is proved to agree with the first. Löh, McBride and Swierstra, whose checker Chapter 8 followed, present their implementation “as a vehicle for explanation” and leave proofs that an implementation is correct to other work ([§6, p. 1030](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=30)). This chapter supplies that proof for our checker.
