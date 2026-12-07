import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Checked Lookup" =>
%%%
tag := "ch06"
file := "chapter-06"
%%%

In [Chapter 5](chapter-05/index.html#ch05) the function `getAt` read a vector of length `n` at a position of type `Fin n`. Whoever calls it must supply the proof `i < n`. For a position written in the program, such as `⟨2, by decide⟩`, the proof is found when the program is checked. But positions often arrive from outside the program: typed by a user, read from a file, computed at run time. Such a position is a plain natural number, and no proof about it exists in advance.

We need a bridge from `Nat` to `Fin n`: a function of type `Nat → Option (Fin n)` that checks the number once. If the check succeeds it returns `some p`, and the position `p` carries its proof, so it can be used to read safely. If the check fails it returns `none`, and the caller learns that the request was out of range. For length `3`, the input `2` should give the position `2` together with a proof of `2 < 3`. The input `3` should give `none`, because `3 < 3` is false.

The type of such a function is not yet a specification. A function that ignores its input and always returns position `0` (whenever `n > 0`) has the right type, and reading at its result is perfectly safe. It simply reads the wrong element. So we state, as theorems, what a correct check does: it preserves the requested number, it succeeds whenever the number is in range, and it fails exactly when the number is out of range. Then we compose the check with reading and prove that the lookup reads exactly the position that passed the check.

These proofs start from an assumption about the result of a computation, such as `checkIndex n i = some p`, and must recover what the computation did. This chapter introduces the tactics for that kind of reasoning, defines the check and the lookup, and states their properties. By the end you will be able to prove all of them and explain which property a wrong implementation violates first.

# Reasoning from the result of a computation
%%%
tag := "ch06-s1"
%%%

When a hypothesis `h` states an equation about the result of a function, we can unfold the function inside `h` and split on the cases of its computation. Each case adds what the computation learned, and in some cases `h` becomes impossible. The following tactics do this.

* `unfold f at h` unfolds the definition of `f` in the hypothesis `h`.
* `split at h` splits on the `if` or `match` inside `h`. Each case receives the condition of its branch as a new hypothesis.
* `assumption` closes the goal with a hypothesis whose type is the goal.
* `contradiction` closes the goal when the hypotheses are inconsistent, for example when a hypothesis equates two different constructors such as `none` and `some p`, or two different numbers.
* `cases h` on `h : some k = some 8` uses the fact that constructors are injective: it identifies `k` with `8` and substitutes.
* `constructor` splits a goal `P ↔ Q` into the two directions `P → Q` and `Q → P`.
* `by_cases hp : P` splits the proof into a case with `hp : P` and a case with `hp : ¬P`.
* `simp [hp] at h` simplifies the hypothesis `h` using `hp`. If `h` becomes `False`, the goal is closed.

*Example 6.1.* The function `mark` writes `8` for `true` and `0` for `false`. Knowing that the result is `8`, we recover the input. After `split at h`, the first case has the condition `b = true` among its hypotheses, which `assumption` uses. In the second case `h` states `0 = 8`, which `contradiction` rejects.

```lean
namespace Ch06

def mark (b : Bool) : Nat := if b then 8 else 0

example (b : Bool) (h : mark b = 8) : b = true := by
  unfold mark at h
  split at h
  · assumption
  · contradiction
```

*Example 6.2.* Two `some` values are equal only if their contents are equal.

```lean
example (k : Nat) (h : some k = some 8) : k = 8 := by
  cases h
  rfl
```

*Example 6.3.* For a decidable proposition `P`, the proposition itself and the `if` that tests it agree. In the reverse direction, the case `¬P` turns the hypothesis `flag` into `False`.

```lean
example (P : Prop) [Decidable P] :
    P ↔ (if P then True else False) := by
  constructor
  · intro hp
    simp [hp]
  · intro flag
    by_cases hp : P
    · exact hp
    · simp [hp] at flag
```

# Checking an index
%%%
tag := "ch06-s2"
%%%

*Definition 6.1 (Index check).* The function `checkIndex n i` returns the position `i` of `Fin n` when `i < n`, and `none` otherwise.

```lean
def checkIndex (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none
```

The *dependent if* `if h : c then t else e` names the proof of the condition. In the branch `t` we have `h : c`, and in the branch `e` we have `h : ¬c`. Here `h : i < n` is exactly the proof field that `Fin n` requires, so the true branch can build the position `⟨i, h⟩`.

*Example 6.4.* For length `3`, the input `2` passes the check and the input `3` does not.

```lean
example : checkIndex 3 2 = some ⟨2, by decide⟩ := rfl
example : checkIndex 3 3 = none := rfl
```

*Definition 6.2 (Correct check).* A function $`c : \mathbb{N} \to \mathrm{Option}\,(\mathrm{Fin}\ n)` is a *correct check* for length $`n` when it satisfies the following three properties for all $`i` and $`p`.

1. Value preservation: if $`c(i) = \mathrm{some}\ p` then the number of $`p` is $`i`.
2. Success in range: if $`i < n` then $`c(i) = \mathrm{some}\ p` for some $`p`.
3. Exact failure: $`c(i) = \mathrm{none}` if and only if $`n \le i`.

Each property rules out a wrong implementation. Value preservation rules out a check that always returns position `0`. Success rules out a check that always returns `none`, which is safe but useless. Exact failure fixes the boundary: it rules out, for example, a check that also rejects the last position.

# Checked lookup
%%%
tag := "ch06-s3"
%%%

*Definition 6.3 (Checked lookup).* The function `getChecked xs i` checks `i` against the length of `xs` and reads `xs` at the resulting position.

```lean
def getChecked {α : Type} {n : Nat} (xs : Vector α n)
    (i : Nat) : Option α :=
  (checkIndex n i).map xs.get
```

`Option.map f` applies `f` to the contents of `some` and leaves `none` unchanged. So `xs.get` runs only at a position that passed the check, and a failed check reaches the caller unchanged. The lookup never needs a proof from its caller: the proof comes from the check.

The specification of `getChecked` connects it with `checkIndex`. If the check of `i` succeeds with the position `p`, the lookup returns exactly `xs.get p`. A different implementation of the lookup must satisfy the same contract, so the contract, not the implementation, is what callers rely on.

# Exercises
%%%
tag := "ch06-s4"
number := false
%%%

Work the exercises in the Lean editor below or in a local copy of the chapter's code.

*6.1.* Prove value preservation: if the check succeeds with `p`, the number of `p` is `i`. In the true branch, use the hypothesis that two `some` values are equal. In the false branch, can `none` be equal to `some p`?

```lean -keep
theorem checkIndex_val {n i : Nat} {p : Fin n}
    (h : checkIndex n i = some p) : p.val = i := by
  sorry
```

:::disclosure
Hint

Try `unfold checkIndex at h` followed by `split at h`. In the true case, `cases h` identifies the resulting position; in the false case, the hypothesis itself is contradictory.
:::

*6.2.* Prove success in range. Given `h : i < n`, actually _build_ a successful result: an existential statement `∃ p, ...` needs a witness `p` and a proof of the equation for that witness.

```lean -keep
theorem checkIndex_exists {n i : Nat} (h : i < n) :
    ∃ p, checkIndex n i = some p := by
  sorry
```

:::disclosure
Hint

The witness has type `Fin n`. Pair the number with the bound proof explicitly, and check the equation with `simp [checkIndex, h]`.
:::

*6.3.* Prove exact failure. The `↔` needs both directions. Make a table of the truth values of both sides in the case `i < n` and in the other case. If the failure condition `n ≤ i` were replaced by `n < i`, what is the smallest input for which the statement breaks?

```lean -keep
theorem checkIndex_none (n i : Nat) :
    checkIndex n i = none ↔ n ≤ i := by
  sorry
```

:::disclosure
Hint

Split with `by_cases h : i < n`. Before using them, look at the types of `Nat.not_le_of_lt` and `Nat.le_of_not_lt` with `#check`.
:::

*6.4.* Predict the results of the following three lookups: a position in range, the position just past the end, and a lookup in the empty vector. Then evaluate them.

```lean
#eval getChecked #v[11, 23, 47] 2
#eval getChecked #v[11, 23, 47] 3
#eval getChecked (#v[] : Vector Nat 0) 0
```

*6.5.* Prove that a lookup at a checked position reads that position. Work with arbitrary `xs`, `i` and `p`.

```lean -keep
theorem getChecked_some {α : Type} {n i : Nat}
    (xs : Vector α n) {p : Fin n}
    (h : checkIndex n i = some p) :
    getChecked xs i = some (xs.get p) := by
  sorry
```

:::disclosure
Hint

Keep `xs` and `p` as they are. After unfolding `getChecked`, replace the result of the check by `some p` using `h`. With which constructor does `Option.map` then compute?
:::

*6.6.* Suppose the true branch of `checkIndex` returned position `0` instead of `⟨i, h⟩`; this is still in range, because `0 ≤ i < n`. Using length `3` and input `2`, explain which of the theorems above must reject this implementation first.

*6.7.* Prove that a failed check gives a failed lookup. Compare the hypotheses you use with those of Exercise 6.5.

```lean -keep
theorem getChecked_none {α : Type} {n i : Nat}
    (xs : Vector α n) (h : checkIndex n i = none) :
    getChecked xs i = none := by
  sorry
```

*6.8.* When the length grows from `0` to `1`, how does the result of looking up position `0` change? Prove the two results together.

```lean -keep
theorem getChecked_zero :
    (getChecked (#v[] : Vector String 0) 0,
      getChecked #v["x"] 0) = (none, some "x") := by
  sorry
```

:::disclosure
Hint

The check compares the position with the length. Which of `0 < 0` and `0 < 1` holds?
:::

# Solutions and Further Reading
%%%
tag := "ch06-s5"
number := false
%%%

*6.1.* The true branch returns `some ⟨i, h⟩`, which keeps `i` as its number. From the hypothesis that this equals `some p`, `cases h` identifies the two positions, and the equation closes by `rfl`. In the false branch the hypothesis equates the different constructors `none` and `some p`, which is a contradiction.

```lean
theorem checkIndex_val {n i : Nat} {p : Fin n}
    (h : checkIndex n i = some p) : p.val = i := by
  unfold checkIndex at h
  split at h
  · cases h
    rfl
  · contradiction
```

*6.2.* The position `⟨i, h⟩` is the witness, and computing `checkIndex n i` with `h` in hand gives `some ⟨i, h⟩`.

```lean
theorem checkIndex_exists {n i : Nat} (h : i < n) :
    ∃ p, checkIndex n i = some p := by
  exact ⟨⟨i, h⟩, by simp [checkIndex, h]⟩
```

*6.3.* If `i < n`, the check returns `some`, so the left side is false, and `n ≤ i` is false as well. Otherwise the check returns `none`, so the left side is true, and `n ≤ i` holds. The two sides agree in both cases. With the strict condition `n < i`, the input `n = i = 0` breaks the statement: the check returns `none`, but `0 < 0` is false.

```lean
theorem checkIndex_none (n i : Nat) :
    checkIndex n i = none ↔ n ≤ i := by
  by_cases h : i < n
  · simp [checkIndex, h, Nat.not_le_of_lt h]
  · simp [checkIndex, h, Nat.le_of_not_lt h]

example : checkIndex 0 0 = none ∧ ¬ (0 < 0) :=
  ⟨rfl, by decide⟩
```

*6.4.* The three results are `some 47`, `none` and `none`. The function `getChecked` runs `get` only at a position that passed the check.

```lean
example : getChecked #v[11, 23, 47] 2 = some 47 := rfl
example : getChecked #v[11, 23, 47] 3 = none := rfl
example : getChecked (#v[] : Vector Nat 0) 0 = none := rfl
```

*6.5.* Unfold `getChecked` and replace the result of the check by `some p` using `h`. Then `Option.map` applies `xs.get` to `p`, which gives `some (xs.get p)`, and `simp [getChecked, h]` closes the goal.

```lean
theorem getChecked_some {α : Type} {n i : Nat}
    (xs : Vector α n) {p : Fin n}
    (h : checkIndex n i = some p) :
    getChecked xs i = some (xs.get p) := by
  simp [getChecked, h]
```

*6.6.* With length `3` and input `2`, the wrong check returns a position whose number is `0`. Value preservation (Exercise 6.1) demands the number `2`, so `checkIndex_val` is the first theorem that fails. The other properties still hold: the wrong check succeeds and fails for exactly the same inputs as the correct one. Here is the wrong check and its result.

```lean
def checkZero (n i : Nat) : Option (Fin n) :=
  if h : i < n then
    some ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) h⟩
  else none

example : (checkZero 3 2).map Fin.val = some 0 := rfl
```

*6.7.* The same unfolding works, now with `h` rewriting the result of the check to `none`, and `Option.map` leaves `none` unchanged. Exercise 6.5 needed the successful position `p`; this proof needs only the failure, and no position appears at all.

```lean
theorem getChecked_none {α : Type} {n i : Nat}
    (xs : Vector α n) (h : checkIndex n i = none) :
    getChecked xs i = none := by
  simp [getChecked, h]
```

*6.8.* The check asks whether the position is less than the length. Since `0 < 0` is false and `0 < 1` is true, the same position gives different results for the two vectors. Both sides are closed terms, so `rfl` checks them by computation.

```lean
theorem getChecked_zero :
    (getChecked (#v[] : Vector String 0) 0,
      getChecked #v["x"] 0) = (none, some "x") :=
  rfl
```

The following checks confirm the types of the four general theorems and three concrete lookups.

```lean
example {n i : Nat} {p : Fin n}
    (h : checkIndex n i = some p) : p.val = i :=
  checkIndex_val h
example {n i : Nat} (h : i < n) :
    ∃ p, checkIndex n i = some p :=
  checkIndex_exists h
example (n i : Nat) : checkIndex n i = none ↔ n ≤ i :=
  checkIndex_none n i
example {α : Type} {n i : Nat} (xs : Vector α n)
    {p : Fin n} (h : checkIndex n i = some p) :
    getChecked xs i = some (xs.get p) :=
  getChecked_some xs h
example : getChecked #v["a", "b"] 1 = some "b" := rfl
example : getChecked #v["a", "b"] 2 = none := rfl
example : getChecked (#v[] : Vector Bool 0) 0 = none :=
  rfl

end Ch06
```

[Chapter 7](chapter-07/index.html#ch07) begins the second part of the book. Instead of proving properties of Lean functions, we define a small language of our own, with its own terms and evaluation rules, and prove properties of that language.

*Further reading · Options, vectors and finite sets.* In Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 edition, read [§§6.4.6–6.4.8, pp. 303–305](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303) on optional values, vectors and finite sets in Agda, and [§8.1.10, p. 377](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) on dependent functions. The program of this chapter combines these ingredients; it is not taken from the book.

*Further reading · Safety in numbers.* Daniel P. Friedman and David Thrane Christiansen, [_The Little Typer_](https://thelittletyper.com/) (MIT Press, 2018), chapter 14 (p. 294), builds a lookup that cannot fail by restricting the positions it accepts. Compare it with the two halves of this chapter: `getAt` from Chapter 5 accepts only valid positions, and `checkIndex` produces them from unchecked numbers. [Publisher's table of contents](https://mitpress.ublish.com/book/the-little-typer)

# Sources and Formalization
%%%
tag := "ch06-s6"
number := false
%%%

The ingredients follow Mimram [§§6.4.6–6.4.8](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303) and [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377). The check, the lookup, their specification, the exercises and the Lean proofs were written for this book.

* *Definitions 6.1–6.3.* Formulated in this book.
* *Exercises 6.1–6.3.* Formulated in this book. Checked in Lean (`checkIndex_val`, `checkIndex_exists`, `checkIndex_none`).
* *Exercises 6.5, 6.7 and 6.8.* Formulated in this book. Checked in Lean (`getChecked_some`, `getChecked_none`, `getChecked_zero`).
