import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Computation and Equality" =>
%%%
tag := "ch03"
file := "chapter-03"
%%%

In [Chapter 1](chapter-01/index.html#ch01) and [Chapter 2](chapter-02/index.html#ch02) the smallest propositions were arbitrary: `A`, `B` and `C` could stand for anything, and we never looked inside them. Our proofs only moved evidence around. From now on the propositions also talk about data. The simplest such proposition is an equation, such as `addOne 2 = 3` for the function `addOne n = n + 1`.

Why is `addOne 2 = 3` true? Unfold the definition to get `2 + 1`, compute, and obtain `3`. Lean can carry out this computation itself, and the proof is the single term `rfl`. Now take two variables `m` and `n` and ask whether `addOne m = addOne n`. Computation unfolds both sides to `m + 1` and `n + 1` and then stops. Nothing in these terms says that `m` and `n` are the same number. In general they are not, and the equation is false.

The equation becomes provable once we are _given_ `h : m = n`. But `h` is a piece of evidence, not a computation rule, and Lean does not consult hypotheses when it computes. To use `h` we must say where to use it: rewrite `m` to `n` in the goal, after which both sides are the same term.

So an equation can hold for two different reasons. It may hold by computation, because both sides reduce to the same term, or it may hold because of evidence that has to be used explicitly. This chapter separates the two. By the end you will be able to predict whether `rfl` closes an equation, rewrite a goal with a hypothesis in either direction, and prove that `addOne` sends equal inputs to equal outputs.

# Equality and computation
%%%
tag := "ch03-s1"
%%%

*Definition 3.1 (Equality).* For a type `α` and terms `a b : α`, `a = b` is a proposition. Its introduction rule says that every term is equal to itself:

$$`\frac{}{\Gamma \vdash \mathsf{rfl} : a = a}`

*Definition 3.2 (Definitional equality).* Two terms are *definitionally equal* when they become the same term after unfolding definitions and carrying out computation. Lean's checker does not distinguish definitionally equal types. In particular, `rfl` is accepted as a proof of `a = b` whenever `a` and `b` are definitionally equal, because then `a = b` and `a = a` are the same type up to computation.

*Example 3.1.* The function `addOne` adds one to its argument. Unfolding `addOne 2` gives `2 + 1`, and computing gives `3`, so `rfl` proves the equation.

```lean
namespace Ch03

def addOne (n : Nat) := n + 1

example : addOne 2 = 3 := rfl
```

*Example 3.2.* Computation also works on variables, as long as it does not need to know their values. Unfolding `addOne m` gives `m + 1`, which is exactly the right-hand side.

```lean
example (m : Nat) : addOne m = m + 1 := rfl
```

# When computation stops
%%%
tag := "ch03-s2"
%%%

Addition of natural numbers is defined by recursion on its second argument: `k + 0` computes to `k`, and `k + (j + 1)` computes to `(k + j) + 1`. When the second argument is a variable, neither equation applies, and computation stops. When the first argument is a variable, computation proceeds but the variable remains.

A hypothesis `h : m = n` does not change this. It is a term in the context, of type `m = n`, and the checker never looks at the context when it compares two terms. Two terms that reduce to `m` and `n` are therefore different terms, even when `h` is in scope.

*Example 3.3.* The left side `m + 0` computes to `m`, but `m` and `n` are distinct variables, so `rfl` is rejected.

```lean -keep +error
example (m n : Nat) (h : m = n) : m + 0 = n := rfl
```

Lean reports a type mismatch between `rfl`, whose type has the form `?a = ?a`, and the goal `m + 0 = n`. No single term can play the role of `?a` on both sides.

# Rewriting with an equation
%%%
tag := "ch03-s3"
%%%

The elimination rule for equality lets us replace equals by equals. Mimram (§§6.6.1–6.6.2) defines equality as an inductive type whose only constructor is reflexivity, so eliminating a proof of `a = b` amounts to treating the case in which `b` is `a`.

*Theorem 3.1 (Transport).* If `h : a = b` and `P a` holds for a predicate `P`, then `P b` holds.

```lean
theorem transport {α : Type} (P : α → Prop) {a b : α}
    (h : a = b) (pa : P a) : P b := by
  cases h
  exact pa
```

*Proof.* The tactic `cases h` eliminates the equality. The only way to build a proof of `a = b` is `rfl`, which forces `b` to be `a`. After the elimination the goal is `P a`, which `pa` proves. $`\square`

*Definition 3.3 (Rewriting).* For `h : a = b`, the tactic `rw [h]` replaces every occurrence of `a` in the goal by `b`. Theorem 3.1 justifies the step. Afterwards `rw` tries to close the goal with `rfl`, but this check does not unfold ordinary definitions such as addition, so it succeeds only when the two sides are already the same term. The variant `rw [← h]` rewrites in the opposite direction, replacing `b` by `a`. In the editor, type `\l` for `←`.

*Example 3.4.* Rewriting with `h` turns the goal of Example 3.3 into `n + 0 = n`. The two sides are not the same term, so `rw` leaves the goal open. Computation now finishes the proof: `n + 0` reduces to `n`, and `rfl` succeeds.

```lean
example (m n : Nat) (h : m = n) : m + 0 = n := by
  rw [h]
  rfl
```

The two steps of this proof use the two kinds of equality. The rewriting step uses evidence, and the final `rfl` uses computation.

# Exercises
%%%
tag := "ch03-s4"
number := false
%%%

Work the exercises in the Lean editor below or in a local copy of the chapter's code.

*3.1.* First try `rfl` as the proof of the theorem below. Compare the failure with Example 3.1: which two terms does Lean fail to identify? Then prove the theorem using `h`.

```lean -keep
theorem addOne_congr (m n : Nat) (h : m = n) :
    addOne m = addOne n := by
  sorry
```

:::disclosure
Hint

Write the goal on paper and mark where `m` occurs. Replace the occurrence that matches the left side of `h` by the right side of `h`. How do the function name and its argument look on the two sides afterwards?
:::

*3.2.* Now the hypothesis points the other way. Prove the theorem with `rw [← h]`. Before running it, predict which of the two names remains in the goal after the rewrite.

```lean -keep
theorem addOne_congr_symm (m n : Nat) (h : n = m) :
    addOne m = addOne n := by
  sorry
```

*3.3.* Apply `addOne` twice to two variables. Does computation alone make the two results equal? Prove the equation using `addOne_congr`.

```lean -keep
theorem addOne_twice_congr (i j : Nat) (h : i = j) :
    addOne (addOne i) = addOne (addOne j) := by
  sorry
```

:::disclosure
Hint

First obtain the equation for the inner applications. That equation is exactly the hypothesis needed for the outer applications.
:::

# Solutions and Further Reading
%%%
tag := "ch03-s5"
number := false
%%%

*3.1.* For the number `2`, unfolding and computing turns `addOne 2` into `3`. For variables, the two sides compute to `m + 1` and `n + 1`, and computation stops there, even with `h` in the context.

```lean -keep +error
example (m n : Nat) (h : m = n) :
    addOne m = addOne n := rfl
```

After `rw [h]` both sides are `addOne n`, and `rw` closes the goal with `rfl`.

```lean
theorem addOne_congr (m n : Nat) (h : m = n) :
    addOne m = addOne n := by
  rw [h]
```

*3.2.* The hypothesis `h : n = m` has `m` on its right side, so `rw [← h]` replaces `m` by `n`. The name `n` remains, and the goal becomes `addOne n = addOne n`.

```lean
theorem addOne_congr_symm (m n : Nat) (h : n = m) :
    addOne m = addOne n := by
  rw [← h]
```

*3.3.* No. The two sides compute to `i + 1 + 1` and `j + 1 + 1`, and nothing relates `i` and `j` except `h`. The inner instance of `addOne_congr` proves `addOne i = addOne j`, and that proof is the hypothesis of the outer instance.

```lean
theorem addOne_twice_congr (i j : Nat) (h : i = j) :
    addOne (addOne i) = addOne (addOne j) :=
  addOne_congr _ _ (addOne_congr _ _ h)
```

The following checks confirm the type of `addOne_congr` and one more closed computation.

```lean
example (i j : Nat) (h : i = j) : addOne i = addOne j :=
  addOne_congr i j h
example : addOne 30 = 31 := rfl

end Ch03
```

For more practice predicting the types and values of closed expressions, see the supplement in [Chapter 21](chapter-21/index.html#ch21).

*Further reading · Two kinds of equality.* In Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 edition, read [§§6.6.1–6.6.2, from p. 316](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316) on equality as an inductive type and the use of its proofs, together with [§8.1.4, p. 374](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) on definitional equality. Keep apart the two activities they describe: _using_ a proof of an equation, and treating two terms as the same because they compute to the same result. Then look for the hypothesis that connects the two variables in this chapter's exercises.

*Further reading · Sameness in Pie.* Daniel P. Friedman and David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). Chapter 8 introduces equality as a type, and chapter 16 returns to it. [Publisher's table of contents](https://mitpress.ublish.com/book/the-little-typer)

# Sources and Formalization
%%%
tag := "ch03-s6"
number := false
%%%

Equality as an inductive type and its elimination follow Mimram [§§6.6.1–6.6.2](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316); definitional equality follows [§8.1.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374). The exercises and their Lean proofs were written for this book.

* *Definition 3.1.* Corresponds to Mimram §6.6.1.
* *Definition 3.2.* Corresponds to Mimram §8.1.4.
* *Theorem 3.1.* Corresponds to Mimram §6.6.2. Checked in Lean (`transport`).
* *Exercises 3.1–3.3.* Formulated in this book. Checked in Lean (`addOne_congr`, `addOne_congr_symm`, `addOne_twice_congr`).
