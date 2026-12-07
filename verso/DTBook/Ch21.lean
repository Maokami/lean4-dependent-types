import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Supplement: Values and Their Types" =>
%%%
tag := "ch21"
file := "chapter-21"
%%%

This supplement returns to the first part of the book and can be read at any point after [Chapter 3](chapter-03/index.html#ch03). In the early chapters every declaration had the form `name : type := term`, and Lean checked the term against the type. Chapter 3 also computed with closed terms: `addOne 2` reduces to `3`. Here we practise one habit on such closed terms. Before running anything, predict the type of an expression and then its value, and read a type error as a disagreement between the type an expression has and the type its position requires.

Consider a container with eight slots, of which `k` are already in use. We want to add two more items. Two questions arise. How many slots will be in use afterwards? Do the two items fit? The first answer is a number, the second is yes or no. The second answer is computed from the first, yet the two have different types, `Nat` and `Bool`. A declaration that promises a number cannot be given the yes-or-no answer, even though both come from the same calculation.

By the end of this supplement you will be able to predict what `#check` and `#eval` report for an expression, say where each of the two types in a type mismatch comes from, and repair the declaration.

# Declaring the type first
%%%
tag := "ch21-s1"
%%%

In Pie, the language of _The Little Typer_, `claim` announces a name together with its expected type, and `define` then attaches a term to the name. Lean states both in one declaration. In `def plusTwo (k : Nat) : Nat := k + 2`, the types are written before `:=` and the term after it, and Lean checks the term against the result type.

The Pie expression `(the Nat (add1 4))` and the Lean expression `(Nat.succ 4 : Nat)` both denote the number `5` of type `Nat`. Pie's `the` and Lean's type ascription `(e : T)` write down the type the reader expects. In Lean the ascription can be dropped, because the input and result types of `Nat.succ` are already fixed.

*Example 21.1.* `#check` reports the type of an expression without evaluating it. Changing only the expected result type to `Bool` is rejected.

```lean
namespace Ch21

#check Nat.succ 4
```

```lean -keep +error
#check (Nat.succ 4 : Bool)
```

Lean reports that `Nat.succ 4` has type `Nat` but is expected to have type `Bool`. The first type comes from the expression, the second from the ascription.

# Numbers and decisions
%%%
tag := "ch21-s2"
%%%

*Definition 21.1.* The function `plusTwo` counts the slots in use after adding two items, and `fitsTwoMore` decides whether that count is within the capacity of eight.

```lean
def plusTwo (k : Nat) : Nat := k + 2

def fitsTwoMore (k : Nat) : Bool :=
  decide (plusTwo k ≤ 8)
```

In `plusTwo` the first `Nat` is the type of the input and the second is the type of the result. The type `Nat` contains the natural numbers `0`, `1`, `2`, …. Substituting `4` for `k` turns the body into `4 + 2`, whose value is `6`. Every expression along this computation has the same type `Nat`.

The body of `fitsTwoMore` is `decide (plusTwo k ≤ 8)`. The expression in parentheses is a proposition, a statement that can be true or false. Comparison of natural numbers has a decision procedure, and `decide` runs it and returns the Boolean value `true` or `false`. Following the computation for the input `4` all the way, we reach `6 ≤ 8`, which holds, so the result is `true`.

*Example 21.2.* Both functions compute on closed inputs, so `rfl` checks their values.

```lean
example : plusTwo 4 = 6 := rfl
example : fitsTwoMore 4 = true := rfl
```

# Exercises
%%%
tag := "ch21-s3"
number := false
%%%

Work the exercises in the Lean editor below or in a local copy of the chapter's code.

*21.1.* Suppose seven slots are already in use. Before running anything, write down the type and the value of `plusTwo 7` and of `fitsTwoMore 7`. Then add `#check` and `#eval` for each of the two expressions and compare the four results with your predictions. Next to each expression, note which computation was needed to print its value.

:::disclosure
Hint

Split a sheet of paper into two columns: slots in use, and whether the items fit. In the first column, stop once the addition is done. In the second, the result of that addition still has to be compared with `8`.
:::

*21.2.* Add `def tally : Nat := fitsTwoMore 7` and run it. In the error, find the type Lean found and the type the declaration requires, in that order. Then fix the line by changing the function it calls, so that `tally` records the number of slots in use.

:::disclosure
Hint

In the error message, the type after “has type” was found from the expression on the right of `:=`, and the type after “expected to have type” comes from the declaration on the left.
:::

*21.3.* Now suppose six slots are already in use. Predict whether two more items fit, then run it. If you get a different value than with seven slots, does the type change as well?

# Solutions and Further Reading
%%%
tag := "ch21-s4"
number := false
%%%

*21.1.* Since `7 + 2` is `9`, `plusTwo 7` has type `Nat` and value `9`. Since `9 ≤ 8` does not hold, `fitsTwoMore 7` has type `Bool` and value `false`. Printing the first value needs only the addition; printing the second needs the addition and then the comparison.

```lean
#check plusTwo 7
#eval plusTwo 7
#check fitsTwoMore 7
#eval fitsTwoMore 7
```

*21.2.* With `fitsTwoMore 7` on the right, the expression has type `Bool`, which cannot be used where the declared type `Nat` is expected, and Lean reports a type mismatch. To record the number of slots in use, the right side must be `plusTwo 7`.

```lean -keep +error
def tally : Nat := fitsTwoMore 7
```

```lean
def tally : Nat := plusTwo 7
```

*21.3.* With input `6`, the comparison is `8 ≤ 8`, which holds, so `fitsTwoMore 6` is `true`. The value differs from the case of seven slots, but the result type of the function is still `Bool`. The type is fixed by the declaration, before any input is known.

```lean
example : fitsTwoMore 6 = true := rfl
```

The following checks confirm the two values of Exercise 21.1.

```lean
example : plusTwo 7 = 9 := rfl
example : fitsTwoMore 7 = false := rfl

end Ch21
```

In [Chapter 5](chapter-05/index.html#ch05) a number goes one step further: the length of a vector becomes part of the vector's type.

*Further reading · Judgments and natural numbers in Pie.* Daniel P. Friedman and David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018). Read chapter 1 (p. 2) on the judgments that relate expressions and types, and chapter 2 (p. 32) on computing with natural numbers. [Publisher's table of contents](https://mitpress.ublish.com/book/the-little-typer)

# Sources and Formalization
%%%
tag := "ch21-s5"
number := false
%%%

The comparison between `claim`/`define` and a Lean declaration, and between `the` and a type ascription, follows _The Little Typer_, chapters 1–2. The container example, the Boolean decision and the exercises are Lean experiments written for this book to practise those ideas.

* *Definition 21.1.* Formulated in this book.
* *Exercises 21.1–21.3.* Formulated in this book. Checked in Lean (`plusTwo`, `fitsTwoMore`, `tally`).
