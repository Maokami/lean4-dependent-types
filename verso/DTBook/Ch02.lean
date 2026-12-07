import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Introduction and Elimination" =>
%%%
tag := "ch02"
file := "chapter-02"
%%%

In [Chapter 1](chapter-01/index.html#ch01) every proposition was built from implication alone. A proof of `A → B` is a function: we build it with `fun` and use it by application. With only arrows we can chain rules, but we cannot yet say that two facts hold together, or that at least one of two facts holds.

Both situations are common. A hypothesis may tell us `A` and, in addition, that `B` or `C` holds, without telling us which of the two. Suppose we also know a rule that turns `B` into `C`. Then `A` and `C` should both hold, whichever alternative was the case. To use such a hypothesis we have to take it apart: keep its first component, and treat the two alternatives separately. In the alternative where `C` already holds, the rule is not needed at all.

Every connective in this book comes with two kinds of rules. *Introduction* rules say how to build a proof of a proposition with that connective. *Elimination* rules say how to use such a proof. For implication these were abstraction and application. For conjunction, building a proof means pairing two proofs, and using one means projecting a component. For disjunction, a proof records one alternative, and using it means preparing an argument for _each_ alternative.

This chapter introduces conjunction and disjunction with their introduction and elimination rules, both as terms and as the tactics `obtain` and `cases`. By the end you will be able to prove `A ∧ C` from `A ∧ (B ∨ C)` and `B → C`, and to read the error Lean reports when a case is missing.

# Conjunction
%%%
tag := "ch02-s1"
%%%

*Definition 2.1 (Conjunction).* For propositions `A` and `B`, `A ∧ B` is a proposition. A proof of `A ∧ B` is a pair of a proof of `A` and a proof of `B`. There is one introduction rule and two elimination rules.

$$`\frac{\Gamma \vdash a : A \quad \Gamma \vdash b : B}{\Gamma \vdash \langle a, b\rangle : A \land B}\qquad\frac{\Gamma \vdash h : A \land B}{\Gamma \vdash h.1 : A}\qquad\frac{\Gamma \vdash h : A \land B}{\Gamma \vdash h.2 : B}`

In Lean the pair is written `⟨a, b⟩` and the projections are `h.1` and `h.2`. In the editor, type `\and` for `∧`, `\<` for `⟨` and `\>` for `⟩`.

*Example 2.1 (Swapping a conjunction).* Project both components and pair them in the opposite order.

```lean
namespace Ch02

example {A B : Prop} (h : A ∧ B) : B ∧ A := ⟨h.2, h.1⟩
```

In tactic mode, `obtain ⟨a, b⟩ := h` eliminates the conjunction once and names both components. An underscore marks a component that will not be used.

*Example 2.2 (Naming the components).* The same projection, written as a tactic proof.

```lean
example {A B : Prop} (pair : A ∧ B) : A := by
  obtain ⟨first, _⟩ := pair
  exact first
```

# Disjunction
%%%
tag := "ch02-s2"
%%%

*Definition 2.2 (Disjunction).* For propositions `A` and `B`, `A ∨ B` is a proposition. A proof of `A ∨ B` is either `Or.inl a` with `a : A` or `Or.inr b` with `b : B`. The two constructors are its introduction rules. The elimination rule is reasoning by cases: to derive `C` from `h : A ∨ B`, derive `C` once assuming `A` and once assuming `B`.

$$`\frac{\Gamma \vdash a : A}{\Gamma \vdash \mathsf{inl}\,a : A \lor B}\qquad\frac{\Gamma \vdash b : B}{\Gamma \vdash \mathsf{inr}\,b : A \lor B}\qquad\frac{\Gamma \vdash h : A \lor B \quad \Gamma,\ a : A \vdash c_1 : C \quad \Gamma,\ b : B \vdash c_2 : C}{\Gamma \vdash \mathsf{cases}\ h\ (a.\,c_1)\ (b.\,c_2) : C}`

A proof of `A ∨ B` does not claim that only one side holds. Both `A` and `B` may be true. The proof records _one_ side for which it has evidence, and someone who receives the proof cannot know in advance which side that is. This is why the elimination rule demands an argument for each side, and why each argument may use only the hypothesis of its own side.

In tactic mode, `cases h with` followed by one alternative per constructor performs the elimination. The name introduced in an alternative is in scope only within that alternative.

*Example 2.3.* A proof of `A ∨ A` contains a proof of `A` on whichever side it was made.

```lean
example {A : Prop} (h : A ∨ A) : A := by
  cases h with
  | inl left => exact left
  | inr right => exact right
```

*Example 2.4 (A missing case).* If we delete the second alternative, Lean refuses the proof. The error names the missing constructor.

```lean -keep +error
example {A : Prop} (h : A ∨ A) : A := by
  cases h with
  | inl left => exact left
```

Lean reports that the alternative `inr` has not been provided. The proof covered evidence made with `Or.inl`, but a proof made with `Or.inr` would have no argument.

# Combining the rules
%%%
tag := "ch02-s3"
%%%

A single proof often eliminates one connective and introduces another, or eliminates several in turn. The order matters for what is in scope. Consider a hypothesis `h : A ∧ (B ∨ C)`. Eliminating the conjunction first gives `a : A` and `hbc : B ∨ C`. Eliminating the disjunction then gives two cases, one with `b : B` and one with `c : C`. Both cases may use `a`, because `a` was obtained before the split.

*Example 2.5 (Splitting first).* When the disjunction is on the outside, we split first. Each case then has its own conjunction to project.

```lean
example {A B C : Prop} (h : (A ∧ B) ∨ (A ∧ C)) : A := by
  cases h with
  | inl ab => exact ab.1
  | inr ac => exact ac.1
```

Read the proof line by line. The `cases` line eliminates `∨`. In each alternative, the projection `.1` eliminates `∧`. No rule is introduced, because the goal `A` is an atom.

# Exercises
%%%
tag := "ch02-s4"
number := false
%%%

Work the exercises in the Lean editor below or in a local copy of the chapter's code.

*2.1.* Prove that `A ∧ (B ∨ C)` and a rule `B → C` together give `A ∧ C`. Before writing tactics, write down the type of each component of `h` and draw the two cases: the one where the disjunction was made with `Or.inl` and the one where it was made with `Or.inr`. In which case is `f` unnecessary?

```lean -keep
theorem collapseOr {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  sorry
```

:::disclosure
Hint

Name the components with `obtain ⟨a, hbc⟩ := h`. Under `cases hbc with`, write which proposition each of `| inl b => ...` and `| inr c => ...` assumes. Both cases build the same kind of pair; only the way to obtain the right component differs.
:::

*2.2.* After your proof of Exercise 2.1 is accepted, delete one of the two alternatives and read the error. Which constructor does it name? Restore the alternative. Then point to the line that introduces `∧`, the line that eliminates `∨`, and the hypothesis that supplies the left component of the result.

*2.3.* Suppose the disjunction was proved on the right, so that `c : C` is available directly. The goal `C` then follows from `c` alone. Prove it instead by passing `⟨a, Or.inr c⟩` to `collapseOr` and selecting a component of the result. Which component do you select? What would the proof need if the disjunction had been made with `Or.inl`?

```lean -keep
theorem collapseOrRight {A B C : Prop}
    (a : A) (c : C) (f : B → C) : C := by
  sorry
```

:::disclosure
Hint

The result of `collapseOr` is a pair whose first component proves `A` and whose second component proves `C`.
:::

# Solutions and Further Reading
%%%
tag := "ch02-s5"
number := false
%%%

*2.1.* Take `a` and `hbc` out of `h`. If `hbc` was made from `b : B`, then `f b` proves `C`. If it was made from `c : C`, use `c` directly. Both cases keep `a` as the left component.

```lean
theorem collapseOr {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  obtain ⟨a, hbc⟩ := h
  cases hbc with
  | inl b => exact ⟨a, f b⟩
  | inr c => exact ⟨a, c⟩
```

*2.2.* If only the `inl` alternative remains, Lean reports that the alternative `inr` has not been provided. The goal of the missing case still has to be proved, and in that case there is no `b : B` to pass to `f`. The `obtain` line eliminates `∧`, the `cases` line eliminates `∨`, and the pairs `⟨a, f b⟩` and `⟨a, c⟩` introduce `∧`. The left component of the result is `a`, taken from the first component of `h`.

```lean -keep +error
example {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  obtain ⟨a, hbc⟩ := h
  cases hbc with
  | inl b => exact ⟨a, f b⟩
```

*2.3.* The second component of the result proves `C`, so we select `.2`. The proof `⟨a, Or.inr c⟩` goes through the `inr` case of `collapseOr`, which never uses `f`. Had the disjunction been made with `Or.inl`, we would need a proof `b : B`, and the second component would be `f b`.

```lean
theorem collapseOrRight {A B C : Prop}
    (a : A) (c : C) (f : B → C) : C :=
  (collapseOr ⟨a, Or.inr c⟩ f).2
```

The following check confirms that `collapseOr` has the stated type for arbitrary propositions.

```lean
example {A B C : Prop}
    (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C :=
  collapseOr h f

end Ch02
```

*Further reading · Natural deduction.* In Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 edition, read [§§2.2.3–2.2.5, from p. 47](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47). Concentrate on the rules for conjunction and disjunction in §2.2.4, and compare each with the Lean syntax of this chapter.

*Further reading · Rules on paper.* Simon Thompson, [_Type Theory and Functional Programming_](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/) (Addison-Wesley, 1991). Chapter 4 states conjunction elimination on printed p. 72 and disjunction elimination, with its two cases, on [printed p. 76](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/ttfp.pdf#page=89). The rule table at the end of the book is useful when writing contexts, introductions and eliminations on paper. The author distributes the out-of-print original as a free PDF.

# Sources and Formalization
%%%
tag := "ch02-s6"
number := false
%%%

The rules for conjunction and disjunction follow Mimram [§2.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47); Thompson's chapter 4 gives the same rules with explicit contexts. The exercises and their Lean proofs were written for this book.

* *Definition 2.1.* Corresponds to Mimram §2.2.4 (conjunction); Thompson, printed p. 72.
* *Definition 2.2.* Corresponds to Mimram §2.2.4 (disjunction); Thompson, printed p. 76.
* *Exercises 2.1 and 2.3.* Formulated in this book. Checked in Lean (`collapseOr`, `collapseOrRight`).
