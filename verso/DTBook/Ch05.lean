import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Length and Position" =>
%%%
tag := "ch05"
file := "chapter-05"
%%%

In [Chapter 4](chapter-04/index.html#ch04) the function `len` computed the length of a list after the list had been built. The type `List Nat` itself says nothing about the length: `[11, 23, 47]` and `[]` have the same type. To learn how many elements a list has, we must run `len` on it.

This becomes a problem as soon as we read an element by its position. A list with three elements has positions `0`, `1` and `2`. A request for position `3` has no answer. If positions are plain natural numbers, nothing in the types relates the position to the list, so every read must be prepared to fail, and the reader of the code cannot tell from the types which reads are safe.

Dependent types put the length into the type. A value of type `Vector Nat 3` has exactly three elements, and a value of type `Fin 3` is a number together with a proof that it is less than `3`. A function that takes a `Vector Nat n` and a `Fin n` for the _same_ `n` can always return an element. The price is paid when positions are made: each position carries a proof of an inequality, and a vector that grows gets a new type, so positions for the old length have to be made again.

This chapter introduces `Vector` and `Fin` and experiments with the boundary between them. By the end you will be able to build in-bound positions, predict which inequality rejects a position, explain why `Vector Nat 3` and `Vector Nat 4` are different types although their elements have the same type, and explain why the empty vector has no position at all.

# Types that depend on a length
%%%
tag := "ch05-s1"
%%%

*Definition 5.1 (Vectors).* For a type `α` and a natural number `n`, `Vector α n` is the type of sequences of exactly `n` elements of type `α`. The length `n` is part of the type. A type that depends on a value in this way is a *dependent type*. For example, `#v[5, 8]` has type `Vector Nat 2`.

Mimram (§§6.4.7–6.4.8) defines the vector type in Agda by two constructors, the empty vector and the addition of a head, so the length grows by one with each constructor. _The Little Typer_ writes the one-element vector containing `8` as `(the (Vec Nat 1) (vec:: 8 vecnil))`. In Lean the same value is `(#v[8] : Vector Nat 1)`. Both expressions name the element type `Nat` and the length `1`. Lean can also infer the length from the literal alone.

*Example 5.1.* Lean accepts the one-element vector at length `1`. Changing only the expected length to `2` is rejected.

```lean
namespace Ch05

#check (#v[8] : Vector Nat 1)
```

```lean -keep +error
#check (#v[8] : Vector Nat 2)
```

Lean reports a type mismatch: `#v[8]` has type `Vector Nat 1` but is expected to have type `Vector Nat 2`. The element type agrees. The lengths `1` and `2` are different numbers, so the types are different.

Lean's `Vector` is implemented differently from Agda's and Pie's: it is an array together with a proof that the array's size is `n`. The experiments in this chapter, including `Fin` with its proof field and `push`, use this Lean structure. The idea is the same in all three systems: the length is a value that appears in the type.

# Positions below a bound
%%%
tag := "ch05-s2"
%%%

*Definition 5.2 (Finite positions).* For a natural number `n`, `Fin n` is the type of pairs `⟨i, h⟩` where `i : Nat` and `h : i < n`. The first component is the position number and the second is a proof that the number is in bounds. `Fin n` therefore has exactly `n` elements, whose numbers are `0`, …, `n - 1`. In particular `Fin 0` has no elements.

*Example 5.2.* The vector `#v[5, 8]` has positions `0` and `1`. The position `1` is written `(⟨1, by decide⟩ : Fin 2)`, where `by decide` proves the closed comparison `1 < 2` by running the decision procedure for `<` on the two numbers. Reading this position gives the second element, `8`.

```lean
example : #v[5, 8].get ⟨1, by decide⟩ = 8 := rfl
```

*Definition 5.3 (Reading a position).* The vector `row3` has three elements, and `getAt` reads one of them.

```lean
def row3 := #v[11, 23, 47]

def getAt {n : Nat} (row : Vector Nat n) (pos : Fin n) :
    Nat :=
  row.get pos
```

The argument `{n : Nat}` is implicit: Lean determines it from the type of `row` at each call. Once `row` fixes `n`, the type of `pos` must use the same `n`. Mimram §8.1.10 reads such a function as a dependent product, a Π-type, in which later argument types mention an earlier argument:

$$`\mathrm{getAt} : \Pi\,(n : \mathbb{N}).\ \mathrm{Vector}\ \mathbb{N}\ n \to \mathrm{Fin}\ n \to \mathbb{N}.`

Replacing `Nat` by an arbitrary type `α` gives the same relationship for `Vector α n`. Notice what `getAt` does _not_ contain: a case for a position that is out of range. Every value of type `Fin n` is in range, so the function always has an element to return. The obligation to prove `i < n` has moved from the function to whoever builds the position.

# Growing a vector
%%%
tag := "ch05-s3"
%%%

The function `push` adds an element at the end of a vector. Its type, `Vector α n → α → Vector α (n + 1)`, records that the length grows by one.

```lean
def row4 := row3.push 59
```

The type of `row4` is `Vector Nat (3 + 1)`, which computes to `Vector Nat 4`. The old elements keep their positions, and `59` takes the new position `3`.

Positions do not carry over from one length to the next. A value of type `Fin 3` is not a value of type `Fin 4`. To read `row4` at position `2`, we build `⟨2, _⟩` again, this time with a proof of `2 < 4`. The number is the same, but the proof obligation is different. In the same way `Vector Nat 3` and `Vector Nat 4` are different types, so a declaration that promises a vector of length `3` cannot be given `row4`.

# Exercises
%%%
tag := "ch05-s4"
number := false
%%%

Work the exercises in the Lean editor below or in a local copy of the chapter's code.

*5.1.* Write down, on paper, the number of the last position of `row3` and the element stored there. Then define `last3` by replacing `sorry` with `⟨i, by decide⟩` for the right `i`, and evaluate `getAt row3 last3`. Add `#check row3` and `#check last3`. In which of the two types does the length appear, and in which the bound?

```lean -keep
def last3 : Fin 3 := sorry
```

:::disclosure
Hint

Draw three cells and number them from the left, starting at `0`. Distinguish the number of the last cell from the number of cells.
:::

*5.2.* Keep `last3`, and under a new name try to build a `Fin 3` whose number is one more than that of `last3`. Which inequality does Lean fail to prove? Comment out the failing definition afterwards.

*5.3.* Define `last4`, the position of the new last element of `row4`, and evaluate `getAt row4 last4`. Write the bound in the type yourself.

```lean -keep
def last4 : Fin 4 := sorry
```

:::disclosure
Hint

Draw one more cell after `push`. Rewrite the strict inequality that failed in Exercise 5.2 against the new bound.
:::

*5.4.* Add `def stale : Vector Nat 3 := row4`. Record the length Lean inferred and the length the declaration demanded, then fix the declaration. In one sentence: why can `row3` and `row4` not be passed to an argument of the same type, although their elements have the same type?

*5.5.* Test the empty vector. Add `def blank : Vector Nat 0 := #v[]` and `def firstOfBlank : Fin 0 := ⟨0, by decide⟩` one after the other. Which of the two definitions is rejected, and which inequality fails?

*5.6.* After the length has become `4`, what does position `2` of `row4` hold? Prove it.

```lean -keep
theorem oldLast : getAt row4 ⟨2, by decide⟩ = 47 := by
  sorry
```

:::disclosure
Hint

`push` writes the new element at position `3`. What happens to the element at position `2`? Both sides are closed terms.
:::

# Solutions and Further Reading
%%%
tag := "ch05-s5"
number := false
%%%

*5.1.* The positions are `0`, `1` and `2`, so the proof for the last position must show `2 < 3`. The element at that position is `47`. The type of `row3` is `Vector Nat 3`, which shows the length. The type of `last3` is `Fin 3`, which shows the bound.

```lean
def last3 : Fin 3 := ⟨2, by decide⟩

#eval getAt row3 last3
#check row3
#check last3
```

*5.2.* Building `⟨3, by decide⟩` as a `Fin 3` requires `3 < 3`, which is false. The definition fails while the position is being built, before any vector is read.

```lean -keep +error
def afterLast3 : Fin 3 := ⟨3, by decide⟩
```

*5.3.* After `push` the type is `Vector Nat (3 + 1)`, which computes to `Vector Nat 4`. Now `3 < 4` holds, so the same number `3` makes a `Fin 4`, and reading it gives the new element `59`.

```lean
def last4 : Fin 4 := ⟨3, by decide⟩

#eval getAt row4 last4
```

*5.4.* The right-hand side has type `Vector Nat (3 + 1)`, while the declaration demands `Vector Nat 3`. The declaration must say `Vector Nat 4`. The element type `Nat` agrees, but the length indices `3` and `4` are different numbers, and the length is part of the type.

```lean -keep +error
def stale : Vector Nat 3 := row4
```

```lean
example : Vector Nat 4 := row4
```

*5.5.* The empty vector is accepted. The position is rejected, because `Fin 0` would need a proof of `0 < 0`. The empty vector has no positions, and so `getAt` can never be called on it.

```lean
example : Vector Nat 0 := #v[]
```

```lean -keep +error
def firstOfBlank : Fin 0 := ⟨0, by decide⟩
```

*5.6.* `push` keeps the old element at position `2` and writes `59` at position `3`, so position `2` of `row4` still holds `47`. The number is the same as in `row3`, but the proof needed for `row4` is `2 < 4`. Both sides compute to `47`.

```lean
theorem oldLast : getAt row4 ⟨2, by decide⟩ = 47 :=
  rfl
```

The following checks confirm the positions and the values read at them.

```lean
example : last3.val = 2 := rfl
example : last4.val = 3 := rfl
example : getAt row3 last3 = 47 := rfl
example : getAt row4 last4 = 59 := rfl

end Ch05
```

*Further reading · Vectors and finite sets in Agda.* In Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 edition, read [§§6.4.6–6.4.8, pp. 303–305](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303), where Agda defines vectors indexed by their length and the finite sets that serve as their positions. Then read [§8.1.10, p. 377](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) and find where the earlier argument of a Π-type appears in the type of a later one.

*Further reading · Lists and vectors in Pie.* Daniel P. Friedman and David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). In chapter 5 (p. 108), the type of a list fixes its element type but not its length. In chapter 6 (p. 128), `Vec` fixes both, and the chapter explains why the length belongs in the type. Chapter 14 (p. 294) develops the idea of a function that accepts only valid positions. Compare Lean's `List Nat` and `Vector Nat n` in the same order. [Publisher's table of contents](https://mitpress.ublish.com/book/the-little-typer) · [Table of contents of the same edition (ETH Library)](https://toc.library.ethz.ch/objects/pdf03/e01_978-0-262-53643-1_01.pdf#page=2)

*Further reading · Types that depend on values.* Rob Nederpelt and Herman Geuvers, [_Type Theory and Formal Proof: An Introduction_](https://doi.org/10.1017/CBO9781139567725) (Cambridge University Press, 2014), §5.2 (p. 105), discusses types that depend on terms. [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

# Sources and Formalization
%%%
tag := "ch05-s6"
number := false
%%%

Vectors and finite positions follow Mimram [§§6.4.7–6.4.8](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303), and the reading of `getAt` as a Π-type follows [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377). The array-based `Vector`, the proof field of `Fin` and the `push` experiments are specific to Lean. The exercises and their Lean code were written for this book.

* *Definition 5.1.* Corresponds to Mimram §§6.4.7–6.4.8; _The Little Typer_, chapter 6.
* *Definition 5.2.* Corresponds to Mimram §§6.4.7–6.4.8; _The Little Typer_, chapter 14.
* *Definition 5.3.* Formulated in this book; the Π-type reading corresponds to Mimram §8.1.10.
* *Exercises 5.1–5.6.* Formulated in this book. Checked in Lean (`last3`, `last4`, `oldLast`).
