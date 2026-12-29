import VersoManual
import DTBook.Disclosure
import DTBook.Lang.Simple
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "One-Step Semantics" =>
%%%
tag := "ch01"
file := "chapter-01"
number := false
%%%

:::chapterGuide
*In this chapter.* Define one-step evaluation for Boolean circuits as an inductive relation, read derivation trees by hand, and prove determinism in Lean.

*Prerequisites.* Ability to read a short typed functional program; Lean is introduced from scratch here.

*Next.* Chapter 2 adds λ-abstractions, de Bruijn substitution, and simple typing rules.
:::

*Lean 4* · [DTBook.Lang.Simple](lean/Simple.html) (syntax and one-step rules) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [judgment](glossary/index.html#term-judgment)
  * $`t \to_v u`
  * Derivability claim connecting two circuit expressions
  * [§1.2](chapter-01/index.html#ch01-v2-s2)
*
  * [inference rule](glossary/index.html#term-inference-rule)
  * $`\dfrac{P}{C}`
  * Rule building a conclusion below the line from premises above
  * [§1.2](chapter-01/index.html#ch01-v2-s2)
*
  * [derivation](glossary/index.html#term-derivation)
  * —
  * Finite tree of rule instances proving a root judgment
  * [§1.3](chapter-01/index.html#ch01-v2-s3)
*
  * [constructor](glossary/index.html#term-constructor)
  * `| iteCond`
  * Lean operation building either syntax trees or rule evidence
  * [§1.5](chapter-01/index.html#ch01-v2-s4)
*
  * [inversion](glossary/index.html#term-inversion)
  * `cases h`
  * Reading a derivation backward from its conclusion shape
  * [§1.6](chapter-01/index.html#ch01-v2-s5)
*
  * [structural induction](glossary/index.html#term-structural-induction)
  * `induction hu`
  * Case proof assuming the claim on immediate premise derivations
  * [§1.7](chapter-01/index.html#ch01-v2-s6)
:::

What determines the next step of a signal reader? When two Boolean switches are wired together, the outer switch waits for the inner one to choose a branch. We will run the circuit by hand, read our first Lean goal, and prove that two derivations from the same circuit give the same next term.

# 1.1 Boolean Circuits: Literals and Conditionals
%%%
tag := "ch01-v2-s1"
number := false
%%%

We model the first signal reader as an expression with an input line and two Boolean branches.

The device has an input line and a circuit. The input line carries a signal, and the circuit decides what the device outputs. A signal written as it is, $`\mathsf{true}` or $`\mathsf{false}`, is a *literal*. A circuit is a two-way switch $`\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e`: when the control wire $`c` carries $`\mathsf{true}` the output is wired to $`t`, and when it carries $`\mathsf{false}` the output is wired to $`e`. The control wire may itself be a switch that has not settled. The input line of this book is $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`, and the first circuit we study connects it to an inverter, $`\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`.

Two switches are nested in this circuit, and the inner one must settle first, because the outer one cannot choose a branch while its control wire is still a switch. Why is the next expression determined? Definition 1.1 gives three rules, derivation trees make a step readable, and Theorem 1.3 proves in Lean, which this chapter teaches along the way, that the next expression is unique.

Two languages are at work. The *object language* is the language of circuits, the one we study. The *metalanguage* is the language in which we study it: English and mathematics in the text, Lean in the code blocks. A circuit is a value of a Lean type that stores a tree, and a statement about circuits is a Lean proposition. Lean does not run circuits: the rules we write decide which switch fires.

We assume that you can read a short typed functional program in the style of Haskell or OCaml. Lean is taught as it is needed, and §1.9 collects what has been introduced.

# 1.2 Syntax and One Step
%%%
tag := "ch01-v2-s2"
number := false
%%%

The terms of Part 1 are built from literals, conditionals, variables, abstractions and applications. The module `DTBook.Lang.Simple` declares them once for Chapters 1–3, and §1.5 shows the declaration. This chapter uses only the first two forms:

$$`t\ ::=\ \mathsf{true}\ \mid\ \mathsf{false}\ \mid\ \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`

Read `::=` as “is” and `|` as “or”: a term is a literal or a conditional. The term $`t_1` is the *condition*, $`t_2` the *then-branch* and $`t_3` the *else-branch*. A *value* is a term with no work left. In this fragment the two literals are the values. In the full grammar, Chapter 2 (§2.4) adds the λ-abstractions, which are also values even when their bodies still contain computation, and a term that takes no step need not be a value.

The judgment of this chapter is $`t\to_v u`, read “$`t` takes one step of computation and becomes $`u`”. It is a statement about two circuits and not a computation we carry out: it is true or false of a given pair. The subscript $`v` stands for call by value, which Chapter 2 explains; for conditionals it means that the condition is computed first and a branch is selected afterwards. Chapter 2 extends the relation with rules for functions. Its part for conditionals is $`\to_v` too, and in Lean it is called `IfStep`, to keep it apart from the full relation `Step` of the shared module.

*Definition 1.1 (One step of a conditional).* The relation $`t\to_v u` is the least relation closed under the three rules

$$`\dfrac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ e}\;\textsf{If-False}`

$$`\dfrac{c\to_v c'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ \mathsf{if}\ c'\ \mathsf{then}\ t\ \mathsf{else}\ e}\;\textsf{If-Cond}`

“Least relation closed under the rules” means that $`t\to_v u` holds exactly when there is a finite tree of rule applications whose bottom line is $`t\to_v u`. Such a tree is a *derivation*. A rule is read from the premises above the line to the conclusion below it, and a rule without premises is an axiom.

:::annotatedFormula
Anatomy of the Congruence Rule `If-Cond`

$$`\dfrac{\overbrace{c \to_v c'}^{\text{1. focus step}}}{\mathsf{if}\ \underbrace{c}_{\text{2. non-literal guard}}\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ \mathsf{if}\ c'\ \mathsf{then}\ \underbrace{t\ \mathsf{else}\ e}_{\text{3. frozen branches}}}`

* *1. Premise on the active focus:* computation recurses into the control wire $`c` to obtain its unique next circuit $`c'`.
* *2. Guard exclusion:* when $`c` is already a literal, Lemma 1.2 rules out $`c \to_v c'`, preventing `If-Cond` from overlapping `If-True` or `If-False`.
* *3. Frozen branches:* neither $`t` nor $`e` is evaluated while $`c` is still settling; dropping this discipline (`If-Then` in §1.7) destroys determinism.
:::

If-True and If-False are the computation rules. The control wire carries a literal, so the switch connects the output to the chosen branch and drops the other one. The letters $`t` and $`e` stand for arbitrary terms, and nothing is required of the dropped branch. If-Cond is the rule to read slowly: if (1) the condition $`c` takes one step to $`c'`, then (2) the whole conditional takes one step to the conditional with $`c'` in the condition position, and both branches stay exactly as they were. The rule lifts a step of the condition to the conditional.

There is another way to see If-Cond. A circuit has many places where something could happen, and the rules point at the one place where the next computation takes place. While the condition is not a literal but can take a step, If-Cond points into it, and its premise says what happens there. When the condition is a literal, the pointer has arrived at the switch, and If-True or If-False fires. No rule points into a branch. So in this fragment the next step is determined: at most one place is pointed at, and at most one rule applies there.

What the rules leave out matters as much as what they say. There is no rule for a literal, and none that enters a branch, so a branch that is not chosen is never computed. And $`\to_v` is a relation, not a function: §1.7 shows that its determinism must be proved, and §1.8 what happens when no rule applies.

# 1.3 Two Steps by Hand
%%%
tag := "ch01-v2-s3"
number := false
%%%

We compute with the first circuit. Write $`t_0=\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` for the circuit and $`t_1=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` for the circuit after the input line has settled.

*Example 1.1.* The circuit takes two steps and ends in the literal $`\mathsf{false}`:

$$`\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{false}`

In the first step the input line settles: $`m` becomes $`\mathsf{true}`, and the inverter around it is untouched. In the second step the switch whose control wire carries $`\mathsf{true}` fires, and the output is wired to its then-branch, $`\mathsf{false}`.

Which rule makes each step? At $`t_0` the control wire is $`m`, a conditional and not a literal, so neither If-True nor If-False fits, and only If-Cond can end a derivation. At $`t_1` the control wire is the literal $`\mathsf{true}`. If-True applies, and If-Cond would need a step $`\mathsf{true}\to_v c'`, which no rule provides. At each of the two circuits exactly one rule fits. Theorem 1.3 shows that this is no accident.

The first step has the following derivation. Its premise is a step of the input line, which is an instance of the axiom If-False, because the condition of $`m` is $`\mathsf{false}` and its else-branch is $`\mathsf{true}`:

$$`\dfrac{\dfrac{}{m\ \to_v\ \mathsf{true}}\;\textsf{If-False}}{\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}}\;\textsf{If-Cond}`

Read the tree from the leaf. The leaf is the only place where something is computed: the inner switch $`m` has the condition $`\mathsf{false}` and chooses its else-branch $`\mathsf{true}`. The rule If-Cond below it computes nothing; it moves the result into the condition position of the outer switch and keeps the branches. The second step needs no premise at all:

$$`\dfrac{}{t_1\ \to_v\ \mathsf{false}}\;\textsf{If-True}`

A derivation is evidence: its tree proves the judgment, and anyone who knows the three rules can check it line by line. Next we build such proofs in Lean.

:::figureDiagram "ch01-circuit-step"
Deterministic two-step evaluation of `if m then false else true` (`If-Cond` followed by `If-True`), contrasted with the non-deterministic fork caused by adding the faulty `If-Then` shortcut rule.
:::

# 1.4 First Proofs: Propositions as Types
%%%
tag := "ch01-v2-s10"
number := false
%%%

An implication `A → B` is a function type: given a proof of `A`, it returns a proof of `B`. A proposition in `Prop` serves as the type of its proofs, and a proof is a value of that type. If `a : A`, `f : A → B`, and `g : B → C`, first form `f a : B`, then apply `g`.

```lean
example {A B C : Prop}
    (g : B → C) (f : A → B) (a : A) : C :=
  g (f a)

example {A B C : Prop} : (B → C) → (A → B) → A → C := by
  intro g f a
  apply g
  apply f
  exact a
```

In a tactic proof, `by` opens the goal view. The lines above `⊢` are the local context. After `intro g f a` they list the three assumptions, and `⊢ C` is the goal. Applying `g` leaves `⊢ B`, and applying `f` leaves `⊢ A`. The term `a` has type `A`, so `exact a` closes the last goal. In the first exercise, a `sorry` marks a proof you still need to supply.

Try `g a`. Lean points to the argument `a`: its type is `A`, but `g` expects `B`. Replace it with `f a`.

```lean -keep +error
example {A B C : Prop}
    (g : B → C) (f : A → B) (a : A) : C :=
  g a
```

# 1.5 Rules as an Inductive Predicate
%%%
tag := "ch01-v2-s4"
number := false
%%%

The module `DTBook.Lang.Simple` declares the terms of Part 1. The declaration below is taken from it, without its `deriving` clause and its comments. We place the copy in a scratch namespace so that Lean checks the declaration without clashing with the imported `Simple.Tm`.

```lean -keep
namespace OneStepExcerpt

inductive Tm where
  | lit (b : Bool)
  | ite (c t e : Tm)
  | var (i : Nat)
  | lam (body : Tm)
  | app (f a : Tm)

end OneStepExcerpt
```

An `inductive` declaration introduces a type by listing its constructors, each with the arguments it takes: `Tm.lit` takes a Lean `Bool`, and `Tm.ite` takes three terms. The type has exactly the values that can be built with its constructors, and two facts follow, on which `cases` and `induction` below rest. Values built by different constructors are different: `Tm.lit true` is not a `Tm.ite`. Values built by the same constructor are equal only if their arguments are: `Tm.lit true` and `Tm.lit false` differ because `true` and `false` differ. Note that `Tm.lit false` is a tree of the object language that stores the Lean value `false : Bool`, and that `Tm.ite c t e` builds a tree and computes nothing. The constructors `Tm.var`, `Tm.lam` and `Tm.app` are for Chapter 2 and are first used in §1.8. In the first block below, `namespace Simple` opens the namespace of the shared module, so that `Tm` and `m` can be written by their short names, and `example` asks Lean to check a statement without naming it. The block checks the name `m`, the input line of the module, against its tree and names the two circuits of Example 1.1:

```lean
namespace Simple

example :
    m = Tm.ite (Tm.lit false) (Tm.lit false)
      (Tm.lit true) :=
  rfl

def nestedIf : Tm := Tm.ite m (Tm.lit false) (Tm.lit true)

def reducedIf : Tm :=
  Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true)
```

The keyword `def` gives a name to a term. The proof of the `example` is `rfl`, which proves an equation `a = b` whose two sides Lean can see to be the same after unfolding definitions. Here it unfolds `m`.

The three rules of Definition 1.1 become one inductive predicate. A *predicate* is a function into `Prop`, the type of propositions, and `IfStep : Tm → Tm → Prop` takes two circuits and returns the proposition “the first takes one step to the second”. The two `Tm` after the colon are the *indices* of the predicate: the source and the target of the step. Each constructor is one rule. Its conclusion is the result, after the final arrow, and a rule without premises is an axiom. The premise of a rule is an argument before the final arrow. A proof of `IfStep t u` is a value built from constructors, which is a derivation: the tree of §1.3 is a nested application of constructors.

```lean
inductive IfStep : Tm → Tm → Prop where
  | iteTrue : IfStep (Tm.ite (Tm.lit true) t e) t
  | iteFalse : IfStep (Tm.ite (Tm.lit false) t e) e
  | iteCond : IfStep c c' →
      IfStep (Tm.ite c t e) (Tm.ite c' t e)
```

The correspondence with Definition 1.1 is one to one: `iteTrue` is If-True, `iteFalse` is If-False and `iteCond` is If-Cond. The terms `t`, `e`, `c` and `c'` are not declared, and they are not premises: Lean turns an unbound lower-case name in a signature into an implicit argument, so `iteTrue` says “for all terms `t` and `e`”, like the schematic letters of the paper rule. The only premise of `iteCond` is its explicit argument of type `IfStep c c'`. Because `IfStep` is declared by `inductive`, it is the least predicate closed under its constructors: a proof of `IfStep t u` exists exactly when finitely many constructors build it. This justifies the case analysis and the induction of the next sections.

Why a relation and not a function `step : Tm → Option Tm`? For these three rules a function would work, but a function has already decided that there is at most one result. A relation lets us state that as a theorem, prove it, and see where a faulty rule would break it. It also keeps overlapping rules visible as separate constructors, and it can say both that a term has no rule and that it has two.

Before proving a statement, it helps to write it down. Lean accepts a theorem whose proof is the placeholder `sorry` and reports a warning, so a file of statements ending in `sorry` is a to-do list that Lean has already checked for well-formedness. The language Pie of _The Little Typer_ separates the two steps in the same way: a `claim` states the type and a `define` supplies the term. The first step of Example 1.1 is the statement below. The keyword `theorem` names a statement with its proof.

```lean -keep
theorem stepNested : IfStep nestedIf reducedIf := sorry
```

Every problem of the sheets of this book has this shape: a statement ending in `sorry`, which you replace by a proof.

# 1.6 Proving Backward
%%%
tag := "ch01-v2-s5"
number := false
%%%

To prove `IfStep nestedIf reducedIf` we must build a derivation, and there are two ways to do it. We can write the term, a nested application of constructors that reads the tree of §1.3 from the leaf to the root. Or we can work backward: ask which rule can end the derivation, apply it, and prove the premises that are left. The second way is a *tactic proof*, introduced by `by`. At each point Lean shows a *goal*: the proposition still to be proved, with the hypotheses available. The first tactics are `apply r`, which replaces the goal by the premises of the rule `r` when its conclusion matches the goal, and `exact e`, which closes the goal with a term `e` of the goal's type.

```lean
theorem stepNested : IfStep nestedIf reducedIf := by
  apply IfStep.iteCond
  exact IfStep.iteFalse

theorem stepReduced : IfStep reducedIf (Tm.lit false) := by
  exact IfStep.iteTrue
```

At the start, the goal of `stepNested` is `IfStep nestedIf reducedIf`. To match it with the conclusion `IfStep (Tm.ite c t e) (Tm.ite c' t e)` of `iteCond`, Lean unfolds `nestedIf` and `reducedIf`, finds `c := m`, `t := Tm.lit false`, `e := Tm.lit true` and `c' := Tm.lit true`, and `apply` leaves the premise `IfStep m (Tm.lit true)` as the only goal. The conclusion of `exact IfStep.iteFalse`, `IfStep (Tm.ite (Tm.lit false) t e) e`, is that goal once Lean unfolds `m`, with `t := Tm.lit false` and `e := Tm.lit true`. The second theorem is a derivation with no premise, so `exact` alone is enough.

The same derivation as one term is `IfStep.iteCond IfStep.iteFalse`: a rule is a function from derivations of its premises to a derivation of its conclusion. The script and the term build the same value, and Lean checks it by the same rules, so tactics add no trust: a tactic proof constructs a term while we look at the goal.

Working backward also proves that something is impossible. A step from a literal would have to end with one of the three rules, and each rule has a conditional as its source.

*Lemma 1.2 (Literals do not step).* For every Boolean $`b` and every term $`u`, there is no derivation of $`b\to_v u`, where $`b` is the literal.

*Proof.* The source of the conclusion of each of the three rules is a conditional, and a literal is not a conditional. So no rule can end a derivation of $`b\to_v u`. $`\square`

```lean
theorem IfStep.lit_no_step : ¬ IfStep (Tm.lit b) u := by
  intro h
  cases h
```

A negation `¬ P` means `P → False`, so `intro h` assumes a derivation `h : IfStep (Tm.lit b) u` and leaves the goal `False`. The tactic `cases h` is *inversion*: it considers each constructor of `IfStep` that could have built `h`, unifies its conclusion with the indices of `h`, and keeps a case for each one that fits. The three conclusions begin with `Tm.ite`, the source of `h` begins with `Tm.lit`, and different constructors give different terms, so no case fits and `cases` closes the goal. Inversion is the content of “least relation closed under the rules”: every derivation ends with one of the rules.

The proof of `lit_no_step` can also be written as `intro h` followed by `exact nomatch h`, where `nomatch h` is a case analysis with no cases. The two facts of §1.5 also close a goal from a false equation, which is the job of `contradiction`: two trees differ when they begin with different constructors, and also when they begin with the same constructor with different arguments:

```lean
example : Tm.lit true ≠ Tm.lit false := by
  intro h
  contradiction

example : Tm.lit true ≠ Tm.ite m m m := by
  intro h
  contradiction
```

In both examples `intro h` assumes the equation, since `a ≠ b` means `a = b → False`, and `contradiction` finds a hypothesis that cannot hold. In the first, the trees begin with the same constructor `Tm.lit`, and comparing its arguments gives `true = false`. In the second, they begin with different constructors. The tactic also closes a goal from hypotheses `P` and `¬ P`.

# 1.7 Determinism
%%%
tag := "ch01-v2-s6"
number := false
%%%

The rules of Definition 1.1 come with no promise that the next circuit is unique. Determinism depends on which rules we have, and one more rule that looks harmless can destroy it. A designer who thinks of a circuit as computing everywhere might add a rule that also works inside the then-branch:

$$`\dfrac{t\to_v t'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\ \to_v\ \mathsf{if}\ c\ \mathsf{then}\ t'\ \mathsf{else}\ e}\;\textsf{If-Then}`

Let $`s=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` and take the circuit $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ s\ \mathsf{else}\ \mathsf{false}`. By If-True it takes one step to $`s`. By If-Then, with the step $`s\to_v\mathsf{true}` of If-False, it also takes one step to $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}`. These are different circuits, so the next circuit is no longer determined. We check the computation in Lean, in a copy of the relation with the extra rule, kept in its own namespace.

```lean
namespace Faulty

inductive BranchStep : Tm → Tm → Prop where
  | iteTrue : BranchStep (Tm.ite (Tm.lit true) t e) t
  | iteFalse : BranchStep (Tm.ite (Tm.lit false) t e) e
  | iteCond : BranchStep c c' →
      BranchStep (Tm.ite c t e) (Tm.ite c' t e)
  | iteThen : BranchStep t t' →
      BranchStep (Tm.ite c t e) (Tm.ite c t' e)

def branchy : Tm :=
  Tm.ite (Tm.lit true)
    (Tm.ite (Tm.lit false) (Tm.lit false) (Tm.lit true))
    (Tm.lit false)

theorem branch_left : BranchStep branchy
    (Tm.ite (Tm.lit false) (Tm.lit false) (Tm.lit true)) :=
  BranchStep.iteTrue

theorem branch_right : BranchStep branchy
    (Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)) :=
  BranchStep.iteThen BranchStep.iteFalse

theorem branch_not_deterministic :
    ¬ (∀ t u v,
        BranchStep t u → BranchStep t v → u = v) := by
  intro h
  cases h branchy _ _ branch_left branch_right

end Faulty
```

The statement of `branch_not_deterministic` reads “it is not true that for all `t`, `u` and `v`, two steps from `t` to `u` and to `v` imply `u = v`”. Its proof supposes this, applies it to the two steps above (each underscore asks Lean to infer the target from the step that follows), and refutes the resulting equation between two different trees with `cases`. The first three constructors of `BranchStep` correspond to those of `IfStep`, so every derivation of `IfStep` is one of `BranchStep`: map each constructor to the one of the same name, using the induction hypothesis in the case of `iteCond`, as `IfStep.toStep` does in §1.8. The mistake adds derivations and removes none, so a few examples can never settle determinism, and a proof about all derivations is needed.

*Theorem 1.3 (Determinism of one step).* For all terms $`t`, $`u` and $`v`, if $`t\to_v u` and $`t\to_v v`, then $`u=v`.

The theorem says that the next circuit, when there is one, is unique; it does not say that there is one. Its proof is by induction on the first derivation, with the target of the second generalized.

*Proof strategy.* We induct on the first derivation $`t \to_v u` while universally quantifying (“generalizing”) the second target $`v` inside the induction claim. Fixing $`v` beforehand fails in the `If-Cond` case because the inner premise steps to a subterm $`c''`, not to the whole conditional $`v`; generalizing $`v` lets the induction hypothesis apply to any target of $`c` and pairs cleanly with inversion (`cases hv`) on the second derivation.

*Proof.* We prove, by induction on the derivation of $`t\to_v u`, that for every $`v`, if $`t\to_v v` then $`u=v`. Induction on a derivation, also called rule induction, is induction on the construction of the tree: for each rule we prove the claim for derivations ending with that rule, and we may use the claim for the derivations of its premises, the *induction hypotheses*. The quantifier over $`v` belongs inside the claim: in the case of If-Cond the second derivation supplies a step of the condition with a target of its own, and if $`v` were fixed before the induction, the induction hypothesis would speak only about that $`v`. In every case we invert the second derivation, as in Lemma 1.2.

*Case If-True.* The term is $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ a\ \mathsf{else}\ b` and $`u=a`. The second derivation cannot end with If-False, whose condition is $`\mathsf{false}`. If it ends with If-True, then $`v=a=u`. If it ends with If-Cond, its premise is a step $`\mathsf{true}\to_v c'`, which Lemma 1.2 excludes.

*Case If-False.* The term is $`\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ a\ \mathsf{else}\ b` and $`u=b`. This is symmetric to the previous case.

*Case If-Cond.* The term is $`\mathsf{if}\ c\ \mathsf{then}\ a\ \mathsf{else}\ b`, the target is $`u=\mathsf{if}\ c'\ \mathsf{then}\ a\ \mathsf{else}\ b`, and the premise is a step $`c\to_v c'` with the induction hypothesis “every step from $`c` ends at $`c'`”. If the second derivation ends with If-True or If-False, then $`c` is a literal, and the premise $`c\to_v c'` is a step from a literal, which Lemma 1.2 excludes. If it ends with If-Cond, its premise is a step $`c\to_v c''` and $`v=\mathsf{if}\ c''\ \mathsf{then}\ a\ \mathsf{else}\ b`. The induction hypothesis gives $`c'=c''`. Both rules keep the branches $`a` and $`b`, so $`u=v`. $`\square`

Two derivations can end with different rules in six ordered ways. If-True against If-False, in either order, is impossible, because the conditions $`\mathsf{true}` and $`\mathsf{false}` differ. In the other four ways one derivation ends with If-Cond and the other with a computation rule, and Lemma 1.2 excludes all of them. With the faulty rule the same proof meets new overlaps, in the example above If-True against If-Then: the premise of If-Then is a step $`a\to_v a'` of the then-branch $`a`, which is any term, and Lemma 1.2 says nothing about it.

The proof is short, so its Lean version is in the text, case by case.

```lean
theorem ifStep_deterministic {t u v : Tm}
    (hu : IfStep t u) (hv : IfStep t v) : u = v := by
  induction hu generalizing v with
  | iteTrue =>
    cases hv with
    | iteTrue => rfl
    | iteCond h => exact absurd h IfStep.lit_no_step
  | iteFalse =>
    cases hv with
    | iteFalse => rfl
    | iteCond h => exact absurd h IfStep.lit_no_step
  | iteCond h ih =>
    cases hv with
    | iteTrue => exact absurd h IfStep.lit_no_step
    | iteFalse => exact absurd h IfStep.lit_no_step
    | iteCond k =>
      cases ih k
      rfl
```

In the header, the braces `{t u v : Tm}` declare implicit arguments, and `(hu : …)` and `(hv : …)` are the two derivations, named so that the proof can refer to them. The tactic `induction hu generalizing v with` starts an induction on `hu`. The clause `generalizing v` first moves `v` and every hypothesis that mentions it, here `hv`, back into the goal, so that the induction hypothesis `ih` says “for every `v`, every step from `c` to `v` ends at `c'`”. After `with` there is one alternative per constructor, followed by the names of the arguments it binds: in `iteCond h ih`, `h` is the premise and `ih` its induction hypothesis. In each alternative `cases hv with` inverts the second derivation, and impossible alternatives are not listed. The term `absurd h IfStep.lit_no_step` turns a derivation `h` and a proof that it cannot exist into a proof of any goal; it is Lemma 1.2 in use. In the closing case the goal is `Tm.ite c' t e = Tm.ite c'' t e` and `ih k : c' = c''`; the tactic `cases ih k` uses the equation to replace one side by the other, and `rfl` proves what remains.

Without `generalizing v`, the If-Cond branch gets the following hypotheses after inversion of the second derivation. The names here are shortened from the displayed goal:

```
h  : IfStep c c₁
k  : IfStep c c₂
ih : IfStep c (Tm.ite c₂ t e) → c₁ = Tm.ite c₂ t e
⊢ Tm.ite c₁ t e = Tm.ite c₂ t e
```

Lean rejects `ih k`: the type of `k` reduces the condition alone, but the fixed target in `ih` is the entire conditional. With `generalizing v`, we may instantiate the hypothesis at `c₂`.

# 1.8 Stuck Terms and the Next Chapter
%%%
tag := "ch01-v2-s8"
number := false
%%%

The circuit of this chapter has its input line soldered on: $`m` is part of the term. A device whose input arrives later is a function, $`\lambda x.\,t`, applied to an input, $`(\lambda x.\,t)\ a`. Chapter 2 introduces both, and the grammar of `Tm` already has them: `Tm.lam` takes the body of the function, in which the argument is the variable `Tm.var 0`, and `Tm.app` applies a function to an argument. The identity function applied to $`\mathsf{true}` is `Tm.app (Tm.lam (Tm.var 0)) (Tm.lit true)`, and Lean confirms that no `IfStep` derivation starts at it:

```lean
example : ¬ IfStep
    (Tm.app (Tm.lam (Tm.var 0)) (Tm.lit true)) u := by
  intro h
  exact nomatch h
```

This term is not a literal, and yet no rule applies to it. Here is the simplification of §1.2: “no rule applies” seemed to mean “finished”, which is true for a literal (Lemma 1.2) and false for this application, because $`(\lambda x.\,x)\ \mathsf{true}` still has work to do. Chapter 2 adds the rules that do it, and §3.1 names the difference: a *stuck term* is a term that is not a value and cannot take a step. The shared module already has the full relation `Step`, whose rules include ours, and the next theorem checks that every derivation of `IfStep` is a derivation of `Step`. The converse fails: $`\mathsf{if}\ ((\lambda x.\,x)\ \mathsf{true})\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` takes no step by these rules, but in `Step` its condition takes a β step. So the absence of steps and the uniqueness of the next circuit are not inherited by `Step`: they concern all of its rules, and Chapter 2 proves them again (Theorem 2.4).

```lean
theorem IfStep.toStep (h : IfStep t u) : Step t u := by
  induction h with
  | iteTrue => exact Step.iteTrue
  | iteFalse => exact Step.iteFalse
  | iteCond _ ih => exact Step.iteCond ih
```

This is an induction without `generalizing`, because there is no second derivation to account for.

We test the definitions at their edges, as in §1.3.

*One step is one step.* Does $`t_0\to_v\mathsf{false}` hold? A derivation would end with a rule whose source is $`t_0`. If-True and If-False need a literal condition, and the condition of $`t_0` is $`m`. If-Cond has a conditional as its target, and $`\mathsf{false}` is not one. So no rule can be last, and the two steps of Example 1.1 cannot be merged. Inversion finds this without being told:

```lean
example : ¬ IfStep nestedIf (Tm.lit false) := by
  intro h
  cases h
```

*A literal is the end.* By Lemma 1.2 no step leaves $`\mathsf{false}`, so the run of Example 1.1 stops there.

*An unselected branch is never computed.* No rule enters a branch, so a branch may contain anything, even a term that nothing can compute. The circuit steps without looking at it:

```lean
example : IfStep
    (Tm.ite (Tm.lit true) (Tm.lit false)
      (Tm.app (Tm.lit true) (Tm.lit true)))
    (Tm.lit false) :=
  IfStep.iteTrue
```

The else-branch applies a literal to a literal, which makes no sense, and it is dropped unseen: whether a term makes sense is a question for types (Chapters 2 and 3), not for steps.

*A control wire that is not a Boolean.* The circuit $`\mathsf{if}\ (\lambda x.\,x)\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` has no step: its condition is not a literal, and it does not step either. The rules do not complain; they stop. Keeping such control wires out is the job of the type system of Chapter 2.

```lean
example : ¬ IfStep
    (Tm.ite (Tm.lam (Tm.var 0)) (Tm.lit false)
      (Tm.lit true)) u := by
  intro h
  cases h with
  | iteCond h' => cases h'

end Simple
```

More is true in this chapter than we proved: every circuit built from literals and conditionals either is a literal or takes a step, and every sequence of steps from it is finite, because each step makes the circuit strictly smaller. Each claim needs only an induction on the structure of the circuit, and the first is the part of the progress theorem of Chapter 3 that has no functions. With functions the second claim stops being true: under the rules of Chapter 2 the term $`(\lambda x.\,x\ x)\ (\lambda x.\,x\ x)` takes a step to itself, again and again. A type checker rules such a term out, but to prove that every closed well-typed term reaches a value takes more than structural induction. The deeper reading of §3.8 does this with a logical relation, which strengthens the induction hypothesis by recursion on the type. The next chapter adds functions, and with them the question of how to substitute an argument for a variable without capturing the wrong one.

*Table 1.1 · Inductive Step Relation Versus Recursive Step Function.* Throughout the book we pair declarative judgments (`Prop`) with executable algorithms (`Option` or `Result`), keeping the object language distinct from the Lean metalanguage.

:::table +header
*
  * Aspect
  * Inductive relation (`IfStep t u : Prop`)
  * Recursive evaluator (`step? : Tm → Option Tm`)
*
  * What it defines
  * A mathematical specification of all valid step derivations
  * A deterministic computation returning `some u` or `none`
*
  * Uniqueness of output
  * Not automatic; requires a theorem (`ifStep_deterministic`)
  * Built in by function values (`some u₁ = some u₂ ⇒ u₁ = u₂`)
*
  * Non-terminating rules
  * Always definable as an inductive predicate without fuel
  * Requires structural decrease or an explicit `fuel : Nat` budget (Ch 8)
*
  * Proof ergonomics
  * Supports rule induction and backward inversion (`cases h`)
  * Runs directly by computation (`rfl` / `#eval`) on closed circuits
:::

::::proofExercise
*Board Exercise 1.1 (Progress on Pure Switch Circuits).* Call a term $`t` *purely conditional* if it is built solely from `Tm.lit` and `Tm.ite` (no variables, abstractions, or applications). Prove on paper by structural induction on $`t` that every purely conditional term $`t` either is a literal $`\mathsf{true}` / $`\mathsf{false}` or steps to some $`u` with $`t \to_v u`. Where does the proof fail if `Tm.var 0` is allowed?

:::disclosure
Proof outline

Induct on the syntax of the purely conditional term $`t`.

* *Case* `Tm.lit b`: $`t` is already a literal, satisfying the left disjunct.
* *Case* `Tm.ite c t₁ t₂`: By the induction hypothesis on the immediate subterm $`c` (which is also purely conditional), either $`c` is a literal or $`c \to_v c'`. If $`c = \mathsf{true}`, `If-True` steps the whole conditional to $`t₁`; if $`c = \mathsf{false}`, `If-False` steps it to $`t₂`; if $`c \to_v c'`, `If-Cond` steps it to $`\mathsf{if}\ c'\ \mathsf{then}\ t₁\ \mathsf{else}\ t₂`. If `Tm.var 0` were allowed, $`c = \#0` is neither a literal nor able to step, breaking the base case until typing contexts restrict open variables in Chapters 2–3.
:::
::::

# 1.9 New Lean Constructs in This Chapter
%%%
tag := "ch01-v2-s9"
number := false
%%%

Later chapters use these constructs without further explanation.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `inductive T where | c …`
  * Declares a type by its constructors; its values are the trees they build.
  * 1.5
*
  * `inductive P : A → B → Prop where`
  * Declares a predicate by rules: constructors are rules, arguments are premises, proofs are derivations.
  * 1.5
*
  * `def`, `theorem`, `example`
  * Name a term; state and prove a statement; the same without a name.
  * 1.5
*
  * `sorry`
  * A placeholder proof; Lean reports a warning. The sheet statements end in it.
  * 1.4
*
  * `rfl`
  * Proves an equation whose sides are the same after unfolding definitions.
  * 1.5
*
  * `by`
  * Starts a tactic proof; Lean shows the goal after each tactic.
  * 1.4
*
  * `intro`, `apply`, `exact`
  * Move a hypothesis into the context; replace the goal by the premises of a rule; close it with a term.
  * 1.4
*
  * `cases h`, `cases h with | c x => …`
  * Inversion: one case per constructor that can have built `h`. Also works on an equation.
  * 1.6
*
  * `contradiction`, `nomatch h`
  * Close a goal from a false equation or from `P` and `¬ P`; a case analysis with no cases.
  * 1.6
*
  * `induction h generalizing v with`
  * Rule induction on a derivation, generalizing `v` and the hypotheses that mention it first.
  * 1.7
*
  * `{x : A}` and `(h : P)` in a header
  * Implicit and explicit arguments; unbound lower-case names become implicit.
  * 1.7
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.

The presentation follows Benjamin Pierce's _Types and Programming Languages_, Chapter 3, where [§3.5 “Evaluation”, Figure 3-1](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) gives the three rules and Theorem 3.5.4 their determinacy, and _The Hitchhiker's Guide to Logical Verification_, §6.3 and §§9.5–9.6.
