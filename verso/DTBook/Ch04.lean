import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Induction and Recursion" =>
%%%
tag := "ch04"
file := "chapter-04"
%%%

In [Chapter 3](chapter-03/index.html#ch03) an equation held for one of two reasons. Either both sides computed to the same term, or a hypothesis supplied the missing link and we rewrote with it. Computation needed inputs concrete enough to unfold the definitions, and rewriting needed a hypothesis that someone had given us.

Now consider a function `len` that counts the elements of a list of numbers, and the claim that counting a concatenation gives the sum of the two counts: `len (xs ++ ys) = len xs + len ys` for _all_ lists `xs` and `ys`. No hypothesis is given. Computation stops at once, because both `len` and `++` first ask whether `xs` is empty or has a head, and for a variable `xs` there is no answer. Yet for every particular list, say `[80, 80, 0]`, the equation can be checked by computation.

Every list is built in finitely many steps: start from the empty list and add heads one at a time. A proof that follows the same construction covers every list. It proves the claim for the empty list. Then, assuming the claim for a list `tail`, it proves the claim for `x :: tail`. This is *structural induction*, and it mirrors *structural recursion*, the way `len` is defined: the recursive call on `tail` corresponds to the assumption about `tail`.

This chapter defines functions on lists by structural recursion and proves equations about them by structural induction. By the end you will be able to prove `len (xs ++ ys) = len xs + len ys`, explain which step of the proof uses the induction hypothesis, and arrange the goal so that the hypothesis applies.

# Lists and structural recursion
%%%
tag := "ch04-s1"
%%%

*Definition 4.1 (Lists).* A list of natural numbers, of type `List Nat`, is either the empty list `[]` or `x :: xs`, a *head* `x : Nat` followed by a *tail* `xs : List Nat`. These are the two constructors of `List Nat`. The notation `[80, 80, 0]` abbreviates `80 :: 80 :: 0 :: []`.

*Definition 4.2 (Length).* The function `len` is defined by one equation per constructor. The empty list has length zero. A list with a head has one more element than its tail, whatever the value of the head.

```lean
namespace Ch04

def len : List Nat → Nat
  | [] => 0
  | _ :: tail => (len tail).succ
```

Here `k.succ` is the successor `k + 1`, and the underscore says that the value of the head is not used. Equal values are still counted separately. The definition is *structurally recursive*: the only recursive call is on `tail`, an immediate part of the input. Each call therefore works on a shorter list, and the computation ends.

*Example 4.1.* Counting `[80, 80, 0]` takes three steps down to the empty tail, which returns `0`, and three successors on the way back.

$$`\mathrm{len}\,[80,80,0] = (\mathrm{len}\,[80,0])+1 = ((\mathrm{len}\,[0])+1)+1 = (((\mathrm{len}\,[\,])+1)+1)+1 = 3.`

```lean
#eval len [80, 80, 0]
```

Concatenation `xs ++ ys` is also defined by recursion on its left argument. Its two equations are available as the lemmas `List.nil_append` and `List.cons_append`:

$$`[\,] \mathbin{+\!\!+} ys = ys \qquad (x :: xs) \mathbin{+\!\!+} ys = x :: (xs \mathbin{+\!\!+} ys).`

Since `len` and `++` both recurse on the left list, splitting the left list into its two cases lets both of them compute.

# Structural induction
%%%
tag := "ch04-s2"
%%%

*Definition 4.3 (Structural induction on lists).* Let $`P` be a property of lists. To prove $`P(xs)` for every list $`xs`, it suffices to prove $`P([\,])` and, for every head $`x` and tail $`t`, to prove $`P(x :: t)` assuming $`P(t)`. The assumption $`P(t)` is the *induction hypothesis*.

$$`\frac{P([\,]) \qquad \forall x\,t,\ P(t) \Rightarrow P(x :: t)}{\forall xs,\ P(xs)}`

Structural induction is the proof counterpart of structural recursion. A recursive function calls itself on the tail; an inductive proof uses the induction hypothesis about the tail. Mimram §6.4.3 explains why both refer to the same smaller input. In Lean, `induction xs with` opens the two cases `| nil => ...` and `| cons x tail ih => ...`, where `ih` is the induction hypothesis.

*Theorem 4.1.* For every list `xs`, `len xs` equals the length `xs.length` computed by Lean's library function.

```lean
theorem len_eq_length (xs : List Nat) :
    len xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [len, ih]
```

*Proof.* By structural induction on `xs`. For the empty list both sides compute to `0`, so `rfl` closes the goal. For `x :: tail` the goal is `len (x :: tail) = (x :: tail).length`. Unfolding `len` once turns the left side into `(len tail).succ`, and the induction hypothesis `ih : len tail = tail.length` turns it into `tail.length.succ`. The right side is `tail.length + 1`, which is the same number. $`\square`

Without induction, `rfl` cannot prove the theorem. For a variable `xs` neither equation of `len` applies, because Lean cannot tell which constructor `xs` was built with. The `induction` tactic supplies exactly that information, one constructor per case.

# Rewriting with lemmas
%%%
tag := "ch04-s3"
%%%

In an induction step the goal rarely has the exact shape of the induction hypothesis. We first rewrite it with the equations of the definitions involved, and sometimes with facts about addition, until the left side of `ih` appears. The tactic `simp only [r₁, r₂]` rewrites the goal using only the listed equations, and closes it if the two sides become the same. A definition name such as `len` in the list stands for its defining equations.

Two facts about addition are used below. `Nat.zero_add` states `0 + n = n`; this needs a proof, because addition recurses on its _second_ argument and `0 + n` does not compute for a variable `n`. `Nat.succ_add` states `n.succ + m = (n + m).succ`, which moves a successor from the left summand to the outside.

*Example 4.2.* One rewrite with `Nat.succ_add` makes both sides identical.

```lean
example (a b : Nat) : a.succ + b = (a + b).succ := by
  simp only [Nat.succ_add]
```

# Exercises
%%%
tag := "ch04-s4"
number := false
%%%

Work the exercises in the Lean editor below or in a local copy of the chapter's code.

*4.1.* Try to prove the theorem of Exercise 4.2 with `rfl` alone. Which equation of `len` would Lean need to unfold, and why can it not choose one?

*4.2.* Prove that the length of a concatenation is the sum of the lengths. Split on the left list, and keep `ys` fixed throughout.

```lean -keep
theorem len_append (xs ys : List Nat) :
    len (xs ++ ys) = len xs + len ys := by
  sorry
```

:::disclosure
Hint

The cases of `induction xs with` are `nil` and `cons x tail ih`. In the empty case, start with `simp [len]`. In the other case, unfold the left side with `List.cons_append`, then apply the equations of `len` and `ih`. The lemma that moves a successor out of the left summand is `Nat.succ_add`.
:::

:::disclosure
Hint 2

Here are the goals of the proof, one stage at a time.

* After `nil`: the goal is `len ([] ++ ys) = len [] + len ys`. Unfolding the concatenation with an empty left list and `len` gives `len ys = 0 + len ys`. The zero on the left of a variable is removed with `Nat.zero_add`.
* After `cons`: the goal is `len ((x :: tail) ++ ys) = len (x :: tail) + len ys`. The left side of `ih` is not visible yet. Unfold with `List.cons_append` and the second equation of `len`.
* After unfolding: the goal is `(len (tail ++ ys)).succ = (len tail).succ + len ys`. Now `ih` rewrites the length of `tail ++ ys` as a sum.
* After `ih`: the goal is `(len tail + len ys).succ = (len tail).succ + len ys`. Applying `Nat.succ_add` to the right side gives both sides the same form.
:::

*4.3.* Suppose that `len` had been defined so that it does not count the head: the second equation returns the length of the tail unchanged. Is the analogue of Exercise 4.2 still true? Explain why checking a non-empty sample such as `len [9, 9, 0] = 3` catches the wrong definition while the concatenation theorem does not.

*4.4.* Appending one element at the end of a list increases its length by one. Does the value of the new element matter? Prove the equation using `len_append`.

```lean -keep
theorem len_snoc (xs : List Nat) (n : Nat) :
    len (xs ++ [n]) = len xs + 1 := by
  sorry
```

:::disclosure
Hint

How does `len [n]` compute, whatever `n` is?
:::

# Solutions and Further Reading
%%%
tag := "ch04-s5"
number := false
%%%

*4.1.* The left side `len (xs ++ ys)` needs the first constructor of `xs ++ ys`, which in turn needs the first constructor of `xs`. For a variable `xs` there is none to inspect, so computation stops and the two sides remain different terms.

```lean -keep +error
example (xs ys : List Nat) :
    len (xs ++ ys) = len xs + len ys := rfl
```

*4.2.* Concatenating the empty list in front gives `ys`, and `0 + len ys` equals `len ys`. In the `cons` case the left side becomes `(len (tail ++ ys)).succ`. The induction hypothesis for the tail rewrites the inner length to `len tail + len ys`, which matches the right side after `Nat.succ_add`.

```lean
theorem len_append (xs ys : List Nat) :
    len (xs ++ ys) = len xs + len ys := by
  induction xs with
  | nil => simp [len]
  | cons x tail ih =>
    simp only [List.cons_append, len, ih, Nat.succ_add]
```

If the second equation of `len` had been written as `len tail + 1`, the goal after unfolding would be `len (tail ++ ys) + 1 = (len tail + 1) + len ys`, and after rewriting with `ih` the left side would be `(len tail + len ys) + 1`. For natural numbers `k + 1` computes to `k.succ`, so the same lemma `Nat.succ_add` still finishes the proof.

*4.3.* Yes. The wrong definition returns `0` for every list, and `0 = 0 + 0` holds. The concatenation theorem is true for this function too, so a proof of it says nothing about whether elements are counted at all. A sample with a known length rules the definition out. This is why a specification usually combines a general law with a few concrete values.

```lean
def zeroLen : List Nat → Nat
  | [] => 0
  | _ :: tail => zeroLen tail

example (xs ys : List Nat) :
    zeroLen (xs ++ ys) = zeroLen xs + zeroLen ys := by
  induction xs with
  | nil => simp [zeroLen]
  | cons x tail ih => simp [zeroLen, ih]

example : zeroLen [9, 9, 0] ≠ 3 := by decide
```

*4.4.* No. A one-element list has length `1` whatever its element, so `len [n]` computes to `1`. Apply `len_append` with `[n]` as the second list.

```lean
theorem len_snoc (xs : List Nat) (n : Nat) :
    len (xs ++ [n]) = len xs + 1 :=
  len_append xs [n]
```

The following checks confirm two concrete values and the type of `len_append`.

```lean
example : len [9, 9, 0] = 3 := rfl
example : len [] = 0 := rfl
example (a b : List Nat) :
    len (a ++ b) = len a + len b :=
  len_append a b

end Ch04
```

*Further reading · Induction in Agda.* In Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 edition, read [§6.4.3, p. 300](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=300) on induction principles in Agda. Find the place where a result about a smaller argument is used to rewrite the goal. Then read [§6.4.5, p. 303](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303), where lists are defined by their two constructors.

*Further reading · Lists and induction in Pie.* Daniel P. Friedman and David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). Chapter 5 (p. 108) introduces lists, and chapter 7 explains how the shape of the goal changes in each step of an induction. [Publisher's table of contents](https://mitpress.ublish.com/book/the-little-typer)

# Sources and Formalization
%%%
tag := "ch04-s6"
number := false
%%%

Lists, structural recursion and structural induction follow Mimram [§6.4.3](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=300) and [§6.4.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303). The exercises and their Lean proofs were written for this book.

* *Definition 4.1.* Corresponds to Mimram §6.4.5.
* *Definition 4.3.* Corresponds to Mimram §6.4.3.
* *Theorem 4.1.* Formulated in this book. Checked in Lean (`len_eq_length`).
* *Exercises 4.2–4.4.* Formulated in this book. Checked in Lean (`len_append`, `len_snoc`).
