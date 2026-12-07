import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "One-Step Reduction of Boolean Conditionals" =>
%%%
tag := "ch07"
file := "chapter-07"
%%%

In Chapter 6 the checker for an index received from outside was a Lean function of type `Nat → Option (Fin n)`. We ran it by asking Lean to compute, and we proved facts about the value it returned. The thing under study and the language in which we studied it were the same: Lean. Every program so far has been a Lean function, and Lean itself decided how a call is evaluated.

From this chapter on we study a programming language that is not Lean. Its programs are trees, and Lean only stores and inspects them. The smallest interesting such language has the two boolean literals $`\mathsf{true}` and $`\mathsf{false}` and the conditional $`\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`. To say how a program of this language runs, we cannot simply call it. We must state, by rules, which term a term turns into after one step of computation. The rules are given as an inductive relation, so a fact such as "this term steps to that term" has a proof, called a derivation, built from the rules.

A Lean function returns exactly one result for each input, and that fact needs no proof. A relation given by rules promises nothing of the kind. A conditional whose condition is itself a conditional could, for all the definition says, admit two different next terms: one obtained by working on the condition and one obtained by choosing a branch. Whether this happens depends on the rules, and only a proof about all derivations can settle it. Such proofs proceed by induction on a derivation, not on a list or a number as in Chapter 4.

By the end of this chapter we will have defined the terms and the one-step reduction relation of boolean conditionals in Lean, followed one term through two steps, and proved two facts about every derivation: a literal does not step, and two steps from the same term end at the same term. The second fact, the determinism of one-step reduction, is proved by induction on the derivation of one of the two steps.

# Terms and one-step reduction
%%%
tag := "ch07-s1"
%%%

We keep two languages apart. The *object language* is the language we study: here, boolean conditionals. The *metalanguage* is the language in which we define and reason about it: mathematics on paper, and Lean in the code blocks. A term of the object language is a value of a Lean inductive type, and a statement about it is a Lean proposition.

*Definition 7.1 (Terms).* The terms of the object language are given by the grammar

$$`t ::= \mathsf{true} \mid \mathsf{false} \mid \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3.`

The term $`t_1` is the *condition*, $`t_2` the *then-branch* and $`t_3` the *else-branch*. In Lean the two literals share one constructor `Term.lit`, which stores a Lean boolean, and the conditional is `Term.ite`, which stores three subterms.

The Lean boolean `false : Bool` belongs to the metalanguage. The tree `Term.lit false` is a term of the object language that carries this boolean as data. Building `Term.ite c t e` only builds a tree with three children. Nothing is computed, and which branch is taken is decided by the rules below, not by Lean.

```lean
namespace Booleans

inductive Term where
  | lit (b : Bool)
  | ite (c t e : Term)
  deriving DecidableEq, Repr
```

*Definition 7.2 (One-step reduction).* The relation $`t\longrightarrow t'`, read "$`t` reduces in one step to $`t'`", is the least relation closed under the following three rules.

$$`\frac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\longrightarrow t_2}\ \textsf{E-IfTrue}\qquad\frac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\longrightarrow t_3}\ \textsf{E-IfFalse}`

$$`\frac{t_1\longrightarrow t_1'}{\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3\longrightarrow\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3}\ \textsf{E-If}`

The first two rules have no premises. They are *computation rules*: they perform the choice of a branch once the condition is a literal. The third rule has one premise, a step of the condition. It is a *congruence rule*: it lets a step take place inside the condition position and keeps both branches unchanged. No rule reduces inside a branch, and no rule applies to a literal.

In Lean the relation is an inductive family `Step : Term → Term → Prop` with one constructor per rule. A proof of `Step t u` is a *derivation*: a finite tree of rule applications whose root is the judgment $`t\longrightarrow u`. The constructor names follow the rule names: `ifTrue`, `ifFalse` and `ifCond`.

```lean
inductive Step : Term → Term → Prop where
  | ifTrue : Step (.ite (.lit true) t e) t
  | ifFalse : Step (.ite (.lit false) t e) e
  | ifCond : Step c c' → Step (.ite c t e) (.ite c' t e)
```

Because `Step` is the least relation closed under the rules, every derivation ends with one of the three constructors, and we can reason backwards from a derivation to its last rule. This is *inversion*. In Lean, `cases h` on `h : Step t u` produces one goal for each rule whose conclusion can match $`t` and $`u`, and discards the rules whose conclusion has the wrong shape.

# A path of two steps
%%%
tag := "ch07-s2"
%%%

Write $`\mathsf{T}` for $`\mathsf{true}` and $`\mathsf{F}` for $`\mathsf{false}`. Consider the nested conditional whose condition is itself a conditional:

$$`t_0=\mathsf{if}\ (\mathsf{if}\ \mathsf{F}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T})\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T},\qquad t_1=\mathsf{if}\ \mathsf{T}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T}.`

In Lean they are `nestedIf` and `reducedIf`.

```lean
def nestedIf :=
  Term.ite (.ite (.lit false) (.lit false) (.lit true))
    (.lit false) (.lit true)

def reducedIf :=
  Term.ite (.lit true) (.lit false) (.lit true)
```

*Example 7.1.* The term $`t_0` reduces to $`t_1`, and $`t_1` reduces to $`\mathsf{F}`. For the first step, the inner conditional reduces by E-IfFalse to its else-branch $`\mathsf{T}`. The rule E-If takes this step as its premise and puts the result back into the condition position of the outer conditional:

$$`\frac{\dfrac{}{\mathsf{if}\ \mathsf{F}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T}\longrightarrow\mathsf{T}}\ \textsf{E-IfFalse}}{t_0\longrightarrow t_1}\ \textsf{E-If}`

For the second step, the condition of $`t_1` is the literal $`\mathsf{T}`, and E-IfTrue selects the then-branch $`\mathsf{F}`. From $`\mathsf{F}` no rule applies, so the path ends there. A sequence $`t_0\longrightarrow t_1\longrightarrow\mathsf{F}` of this kind is a *reduction path* of length 2.

At each of the two terms only one rule can end a derivation. At $`t_0` the condition is a conditional, not a literal, so E-IfTrue and E-IfFalse do not match its shape, and only E-If remains. At $`t_1` the condition is a literal, and E-If would need a step from that literal. The next two statements make these observations precise.

*Lemma 7.1 (Literals do not reduce).* For every boolean $`b` and every term $`u`, there is no derivation of $`b\longrightarrow u`.

*Proof.* The conclusion of every rule is a conditional. A literal is not a conditional, so no rule can end a derivation of $`b\longrightarrow u`. $`\square`

A term from which no rule applies is a *normal form*. Lemma 7.1 says that the literals are normal forms.

*Lemma 7.2 (No shortcut).* There is no derivation of $`t_0\longrightarrow\mathsf{F}`.

*Proof.* Suppose a derivation exists and invert its last rule. E-IfTrue and E-IfFalse need a literal in the condition position, but the condition of $`t_0` is a conditional. E-If has a conclusion of the form $`\mathsf{if}\ t_1'\ \mathsf{then}\ \dots`, which is a conditional and therefore not $`\mathsf{F}`. No case remains. $`\square`

So the two steps of Example 7.1 cannot be merged into one. Reaching $`\mathsf{F}` from $`t_0` takes a path of two steps.

# Determinism
%%%
tag := "ch07-s3"
%%%

Lemma 7.2 rules out one particular second result. The general statement is that a term has at most one next term.

*Theorem 7.3 (Determinism of one-step reduction).* For all terms $`t,u,v`, if $`t\longrightarrow u` and $`t\longrightarrow v`, then $`u=v`.

The theorem has two derivations as hypotheses and no hypothesis that a step exists. It says that a next term, when there is one, is unique. It does not say that every term other than a literal can step. In this language that also holds, but it is a different statement.

*Proof.* We prove, by induction on the derivation $`\mathcal D` of $`t\longrightarrow u`, the statement "for every $`v`, if $`t\longrightarrow v` then $`u=v`". The quantifier over $`v` is inside the induction property. The induction hypothesis for the premise of E-If must apply to a second step whose target is not the $`v` of the original statement, so $`v` may not be fixed before the induction. In each case we invert the second derivation $`\mathcal E` of $`t\longrightarrow v`.

*Case E-IfTrue.* Then $`t=\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3` and $`u=t_2`. The last rule of $`\mathcal E` cannot be E-IfFalse, whose condition is $`\mathsf{false}`. If it is E-IfTrue, then $`v=t_2=u`. If it is E-If, its premise is a step $`\mathsf{true}\longrightarrow t_1'`, which Lemma 7.1 excludes.

*Case E-IfFalse.* Symmetric, with $`\mathsf{false}` and $`t_3`.

*Case E-If.* Then $`t=\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3` and $`u=\mathsf{if}\ t_1'\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`, and $`\mathcal D` has a subderivation of $`t_1\longrightarrow t_1'`. The induction hypothesis for this subderivation says that every step from $`t_1` ends at $`t_1'`. If $`\mathcal E` ends with E-IfTrue or E-IfFalse, then $`t_1` is a literal, and the subderivation of $`\mathcal D` is a step from a literal, which Lemma 7.1 excludes. If $`\mathcal E` ends with E-If, it has a subderivation of $`t_1\longrightarrow t_1''` and $`v=\mathsf{if}\ t_1''\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3`. The induction hypothesis gives $`t_1''=t_1'`. Both rules keep the same branches $`t_2` and $`t_3`, so $`v=u`. $`\square`

The two lemmas of §7.2 and this theorem are exercises below, and the Lean proofs follow the paper proofs case by case. In the proof of Theorem 7.3 the cases where the two derivations end with different rules are the overlaps between a computation rule and the congruence rule. They are all impossible because of Lemma 7.1. Determinism therefore depends on the design of the rules: the congruence rule E-If opens only the condition position, and only a non-literal condition can step. In the pure lambda calculus of Mimram §3.2.4 a term may contain several redexes, and β-reduction is not deterministic.

# Exercises
%%%
tag := "ch07-s4"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a proof and keep the declaration header as it is.

*7.1.* Give a derivation of $`t_0\longrightarrow t_1`, the first step of Example 7.1.

```lean -keep
theorem stepNested : Step nestedIf reducedIf := by
  sorry
```

:::disclosure
Hint

The outer condition of `nestedIf` is a conditional. Start with `apply Step.ifCond` and read the remaining goal.
:::

*7.2.* Give a derivation of $`t_1\longrightarrow\mathsf{F}`, the second step of Example 7.1.

```lean -keep
theorem stepReduced : Step reducedIf (.lit false) := by
  sorry
```

:::disclosure
Hint

In `stepReduced` the condition is already a literal, so one of the computation rules `Step.ifTrue` and `Step.ifFalse` applies directly.
:::

*7.3.* Prove Lemma 7.1 in Lean.

```lean -keep
theorem lit_no_step {b u} : ¬ Step (.lit b) u := by
  sorry
```

:::disclosure
Hint

To prove a negation, assume one derivation with `intro h`. Then `cases h` removes every rule whose source or target index does not match the goal.
:::

*7.4.* Prove Lemma 7.2 in Lean. Compare the shape of the target as well as the shape of the source.

```lean -keep
theorem noDirectStep : ¬ Step nestedIf (.lit false) := by
  sorry
```

*7.5.* Prove Theorem 7.3 in Lean. When both derivations end with E-If, which equation do you need? If the second target were fixed before the induction, could you still apply the induction hypothesis to the inner derivation?

```lean -keep
theorem deterministic {t u v}
    (left : Step t u) (right : Step t v) : u = v := by
  sorry
```

:::disclosure
Hint

Start with `induction left generalizing v` and decompose `right` with `cases` in each case. When a hypothesis of a step from a literal remains, use `lit_no_step`.
:::

*7.6.* Let $`u` be any term with $`t_0\longrightarrow u`. How is $`u` related to $`t_1`? Prove your answer.

```lean -keep
theorem onlyStep (h : Step nestedIf u) : u = reducedIf := by
  sorry
```

*7.7.* Swap the two branches of $`t_1` to obtain $`\mathsf{if}\ \mathsf{T}\ \mathsf{then}\ \mathsf{T}\ \mathsf{else}\ \mathsf{F}`. What is its next term, and which rule ends the derivation?

# Solutions and Further Reading
%%%
tag := "ch07-s5"
number := false
%%%

*7.1.* The derivation is E-If applied to E-IfFalse: the constructor `Step.ifCond` keeps the outer conditional, and `Step.ifFalse` reduces the inner one to its else-branch.

```lean
theorem stepNested : Step nestedIf reducedIf := by
  exact .ifCond .ifFalse
```

*7.2.* The condition is the literal $`\mathsf{T}`, so E-IfTrue selects the then-branch $`\mathsf{F}`.

```lean
theorem stepReduced : Step reducedIf (.lit false) := by
  exact .ifTrue
```

*7.3.* Inversion finds no rule whose conclusion starts with a literal, so `cases` closes the goal.

```lean
theorem lit_no_step {b u} : ¬ Step (.lit b) u := by
  intro h
  cases h
```

*7.4.* A direct step from $`t_0` to $`\mathsf{F}` would need E-IfTrue or E-IfFalse, but the condition of $`t_0` is a conditional. E-If preserves the outer conditional, so its target is not the literal $`\mathsf{F}`. Inversion leaves no case.

```lean
theorem noDirectStep : ¬ Step nestedIf (.lit false) := by
  intro h
  cases h
```

*7.5.* The proof compares the last rules of the two derivations. An overlap of E-IfTrue and E-If would need a step of the condition $`\mathsf{true}`, which contradicts `lit_no_step`. The same argument applies to E-IfFalse and $`\mathsf{false}`. If both derivations end with E-If, the induction hypothesis makes the two targets of the condition equal. Both derivations keep the same then-branch and the same else-branch, so the targets of the whole conditional are equal.

```lean
theorem deterministic {t u v}
    (left : Step t u) (right : Step t v) : u = v := by
  induction left generalizing v with
  | ifTrue =>
    cases right with
    | ifTrue => rfl
    | ifCond h => exact (lit_no_step h).elim
  | ifFalse =>
    cases right with
    | ifFalse => rfl
    | ifCond h => exact (lit_no_step h).elim
  | ifCond h ih =>
    cases right with
    | ifTrue => exact (lit_no_step h).elim
    | ifFalse => exact (lit_no_step h).elim
    | ifCond k => rw [ih k]
```

*7.6.* Every such $`u` equals $`t_1`. Both derivations start from the same term $`t_0`, so determinism applies to `h` and to the derivation of Exercise 7.1. The derivation of Exercise 7.2 cannot be used here, because it starts from $`t_1`.

```lean
theorem onlyStep (h : Step nestedIf u) : u = reducedIf :=
  deterministic h stepNested
```

The same statement also follows by applying `deterministic h` to the goal and closing the remaining goal with Exercise 7.1.

```lean
example (h : Step nestedIf u) : u = reducedIf := by
  apply deterministic h; exact stepNested
```

*7.7.* The next term is $`\mathsf{T}`, and the derivation consists of E-IfTrue alone. The condition is still the literal $`\mathsf{T}`, so the rule selects the then-branch, which is now $`\mathsf{T}`.

```lean
example :
    Step (.ite (.lit true) (.lit true) (.lit false))
      (.lit true) :=
  .ifTrue

end Booleans
```

*Further reading · Reduction strategies.* Mimram's small language in §1.4.3 has integers, addition and comparison besides conditionals. Its congruence rules allow a step in either operand of an addition, so that relation is not deterministic: $`(3+2)+(5+4)` reduces both to $`5+(5+4)` and to $`(3+2)+9`. The OCaml function that implements it chooses one of the possible steps, and Mimram calls such a choice a reduction strategy. The rules of this chapter leave no choice, so the relation is already a strategy. Chapter 11 adds functions and applications and keeps this property by a value-first order: the function position steps first, then the argument, and β-reduction applies only to a value argument.

*Further reading · Paths.* Mimram §3.2.5 defines a reduction path as a finite sequence of terms, each of which reduces in one step to the next, and its length as the number of steps. Example 7.1 is a path of length 2, and Lemma 7.2 shows that there is no path of length 1 from $`t_0` to $`\mathsf{F}`. Chapter 11 defines paths in Lean as the reflexive and transitive closure of one-step reduction.

# Sources and Formalization
%%%
tag := "ch07-s6"
number := false
%%%

The terms and rules are the boolean fragment of Mimram, *Program = Proof* (edition of 2026-12-03), §1.4.3, Figure 1.1, and of Pierce, *Types and Programming Languages* (TAPL), §3.5, whose rules are named E-IfTrue, E-IfFalse and E-If. [Mimram, Figure 1.1, p. 35](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=35) · [Mimram, §3.2.5, p. 123](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=123) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definitions 7.1 and 7.2.* Mimram §1.4.3, restricted to booleans and conditionals; TAPL §3.5. Checked in Lean.
* *Example 7.1.* Formulated in this book. Checked in Lean (Exercises 7.1 and 7.2).
* *Lemma 7.1.* TAPL §3.5 notes that values are normal forms. Checked in Lean (Exercise 7.3).
* *Lemma 7.2.* Formulated in this book. Checked in Lean (Exercise 7.4).
* *Theorem 7.3.* TAPL §3.5, determinacy of one-step evaluation. Checked in Lean (Exercises 7.5 and 7.6).
* *Further reading.* Mimram §1.4.3, p. 36, for non-determinism and reduction strategies; Mimram §3.2.4, p. 122, for non-deterministic β-reduction. [Mimram, §3.2.4, p. 122](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=122)
