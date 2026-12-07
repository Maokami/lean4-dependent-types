import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Functions and Implication" =>
%%%
tag := "ch01"
file := "chapter-01"
%%%

A function of type `Nat → Nat` takes a natural number and returns a natural number. Lean writes the same arrow between two propositions. A proof of `A → B` is a function: give it a proof of `A` and it returns a proof of `B`. This is the first instance of a correspondence that runs through the whole book. A proposition is read as a type, and a proof of the proposition is a program of that type.

Suppose we know three things: whenever $`B` holds, $`C` holds; whenever $`A` holds, $`B` holds; and $`A` holds. On paper we chain the two rules. From $`A` we obtain $`B`, and from $`B` we obtain $`C`. Notice that we were _given_ the rule for $`C` first but _use_ it last. A proof checker cannot accept “chain them” as an argument. It needs an object it can check, step by step, against the claim.

In Lean that object is a nested application, `g (f a)`. The checker compares the type of every argument with the type the function expects. If we pass `a` straight to `g`, it reports that `g` expected a proof of `B` and received a proof of `A`. The rejected step names exactly the evidence that is missing.

This chapter introduces propositions and proofs in Lean, reads implication as the function type, and writes the same proof in two styles: as a term and as a sequence of tactics. By the end you will be able to state the composition of two implications as a Lean proposition, prove it both ways, and explain a rejected application by naming the evidence it lacked.

# Propositions and proofs
%%%
tag := "ch01-s1"
%%%

*Definition 1.1 (Propositions and proofs).* In Lean, `Prop` is the type of propositions. The declaration `A : Prop` says that `A` is a proposition. The declaration `a : A` says that `a` is a proof of `A`. We call `a` a *proof term* or *evidence* for `A`. Checking a proof is checking a typing judgment: Lean accepts `a : A` exactly when the term `a` has the type `A`.

The simplest proposition with a proof is `True`. Its proof is `True.intro`. The keyword `example` asks Lean to check a term against a type without giving the result a name.

```lean
namespace Ch01

example : True := True.intro
```

Mimram reads types as propositions from the first pages of his book (§0.2). The reading is not a metaphor added afterwards. Lean has one checker, and that checker decides both “this program has this type” and “this proof proves this proposition”.

# Implication is the function type
%%%
tag := "ch01-s2"
%%%

*Definition 1.2 (Implication).* For propositions `A` and `B`, `A → B` is a proposition. A proof of `A → B` is a function that sends every proof of `A` to a proof of `B`. Two rules say how such proofs are built and used. Here $`\Gamma` is the list of hypotheses currently in scope.

$$`\frac{\Gamma,\ a : A \vdash b : B}{\Gamma \vdash (\mathsf{fun}\ a \Rightarrow b) : A \to B}\qquad\frac{\Gamma \vdash f : A \to B \quad \Gamma \vdash a : A}{\Gamma \vdash f\,a : B}`

The left rule is *introduction*. If we can build a proof `b` of `B` while assuming a proof `a` of `A`, then `fun a => b` proves `A → B`. The right rule is *elimination*. A proof `f` of `A → B` applied to a proof `a` of `A` gives the proof `f a` of `B`. Read logically, these are the introduction and elimination rules for implication in natural deduction (Mimram §2.2.4); elimination is modus ponens. Read as programs, they are the typing rules for abstraction and application in the simply typed λ-calculus (Mimram §4.1.4). Mimram §4.1.7 lines the two readings up rule by rule.

*Example 1.1 (Identity).* The function that returns its argument proves that every proposition implies itself. The braces make `A` an implicit argument: Lean works it out from the context in which the theorem is used.

```lean
example {A : Prop} : A → A := fun a => a
```

Arrows associate to the right. `A → B → C` means `A → (B → C)`: a proof takes a proof of `A` and returns a proof of `B → C`, which in turn takes a proof of `B`. In practice we read it as a function of two arguments. To take an implication _as an argument_ we need parentheses. `(A → B) → C` is a different proposition, whose proofs receive a rule rather than a fact.

*Example 1.2 (Two arguments).* Given a rule `f : A → B → C`, the partial application `f a` already proves `B → C`, and `f a b` proves `C`.

```lean
example {A B C : Prop} (f : A → B → C) (a : A) (b : B) :
    C :=
  f a b
```

# Tactic proofs
%%%
tag := "ch01-s3"
%%%

A term states the whole proof at once. A tactic proof, written after `by`, builds the term step by step. At each step Lean shows the current *goal*: the hypotheses in scope and the proposition still to be proved. Three tactics are enough for this chapter.

* `intro a` applies the introduction rule backwards. When the goal is `A → B`, it adds the hypothesis `a : A` and leaves the goal `B`.
* `exact t` closes the goal with a term `t` whose type is the goal.
* `apply f` applies the elimination rule backwards. When `f : A → B` and the goal is `B`, it replaces the goal by `A`, the input that `f` still needs.

*Example 1.3.* The identity proof again, this time with tactics. After `intro a` the goal is `A` and `a : A` is in scope.

```lean
example {A : Prop} : A → A := by
  intro a
  exact a
```

*Example 1.4.* With `f : A → B` in scope and goal `B`, the tactic `apply f` leaves the goal `A`, which `exact a` closes.

```lean
example {A B : Prop} (f : A → B) (a : A) : B := by
  apply f
  exact a
```

Tactics do not add trust. The tactic script elaborates to an ordinary proof term, here `f a`, and Lean's kernel checks that term with the same rules as in Definition 1.2. A tactic proof is a way of _constructing_ a term while looking at the goal.

# Reading a rejected application
%%%
tag := "ch01-s4"
%%%

When an application does not type-check, Lean names two types: the type the function expects for its argument, and the type the argument actually has. Read as logic, the message says which proposition the rule needed and which proposition we offered instead.

*Example 1.5.* The rule `f : A → B` needs a proof of `A`. Passing it the proof `b : B` is rejected.

```lean -keep +error
example {A B : Prop} (f : A → B) (b : B) : B := f b
```

Lean reports an application type mismatch: the argument `b` has type `B` but is expected to have type `A`. The expected type comes from the domain of `f`, the actual type from the declaration of `b`. Here the goal could be closed by `b` alone; the error tells us that `f` was the wrong step, not that the goal is false.

# Exercises
%%%
tag := "ch01-s5"
number := false
%%%

Work the exercises in the Lean editor below or in a local copy of the chapter's code.

*1.1.* Write the following statement as a Lean proposition about `A B C : Prop`: if `B` implies `C` and `A` implies `B`, then `A` implies `C`. Take the arguments in this order: the rule from `B` to `C`, the rule from `A` to `B`, and finally a proof of `A`. Where are parentheses required?

:::disclosure
Hint

Put the final conclusion at the far right. Each rule that is taken as an argument is an implication, so it needs its own parentheses. The proof of `A` comes last.
:::

*1.2.* Prove the proposition of Exercise 1.1 with a term.

```lean -keep
theorem composeTerm {A B C : Prop} :
    (B → C) → (A → B) → A → C :=
  sorry
```

:::disclosure
Hint

Start with `fun g f a => _` and name the three arguments. Write the input and output of each rule on paper. Then connect the place where a proof of `B` is _needed_ with the place where a proof of `B` is _produced_. The order in which the arguments arrive need not be the order in which they are called.
:::

*1.3.* Prove the same proposition with the tactics `intro`, `apply` and `exact`.

```lean -keep
theorem composeTactic {A B C : Prop} :
    (B → C) → (A → B) → A → C := by
  sorry
```

:::disclosure
Hint

Introduce the three arguments, then work backwards from the goal `C`. Each `apply` replaces the goal by the input of the rule you applied.
:::

*1.4.* In your term from Exercise 1.2, replace `g (f a)` by `g a`. Before running it, predict the expected type and the actual type that Lean will report. Which piece of evidence is missing? Undo the change afterwards.

*1.5.* Suppose a third rule `h : C → D` is available. Prove `D` from `a : A` by passing a proof built with `composeTerm` to `h`. Which proposition does `h` require a proof of?

```lean -keep
theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D := by
  sorry
```

:::disclosure
Hint

`composeTerm` takes the rule into the final proposition first. Which of `f` and `g` ends in `C`?
:::

# Solutions and Further Reading
%%%
tag := "ch01-s6"
number := false
%%%

*1.1.* The proposition is `(B → C) → (A → B) → A → C`. The two rules are arguments, so each is parenthesized. The rest needs no parentheses: since arrows associate to the right, the proposition is read as `(B → C) → ((A → B) → (A → C))`.

*1.2.* The rule `g` needs a proof of `B`. The proof `a` in hand proves `A`, so we first apply `f` and then pass the result to `g`. In `g (f a)` the intermediate proposition `B` joins the two rules.

```lean
theorem composeTerm {A B C : Prop} :
    (B → C) → (A → B) → A → C :=
  fun g f a => g (f a)
```

*1.3.* After `intro g f a` the goal is `C`. Applying `g` changes the goal to `B`, applying `f` changes it to `A`, and `a` closes it.

```lean
theorem composeTactic {A B C : Prop} :
    (B → C) → (A → B) → A → C := by
  intro g f a
  apply g
  apply f
  exact a
```

*1.4.* The argument `a` has type `A`, but `g` expects type `B`. The missing evidence is a proof of `B`, which only `f` can supply.

```lean -keep +error
example {A B C : Prop} : (B → C) → (A → B) → A → C :=
  fun g f a => g a
```

*1.5.* The rule `h` requires a proof of `C`. The term `composeTerm g f a` has type `C`, so it can be passed to `h`. Swapping `f` and `g` fails, because the first argument of `composeTerm` must end in the final proposition.

```lean
theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D :=
  h (composeTerm g f a)
```

The following checks confirm that the three theorems have the stated types for arbitrary propositions.

```lean
example {A B C : Prop} : (B → C) → (A → B) → A → C :=
  composeTerm
example {A B C : Prop} : (B → C) → (A → B) → A → C :=
  composeTactic
example {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D :=
  composeThree f g h a

end Ch01
```

*Further reading · Propositions as types.* Samuel Mimram, [_Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/), 2026-12-03 edition. Section and page numbers below refer to this edition. Read [§0.2, p. 11](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=11) for types read as propositions, then [§2.2, p. 47](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47), where §2.2.4 builds conclusions from hypotheses with the implication rules. Compare them with the typing of abstraction and application in [§4.1.4, p. 176](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176) and the correspondence in [§4.1.7, p. 180](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=180). While reading, trace which hypothesis each term and tactic in this chapter uses.

*Further reading · Formal rules.* Rob Nederpelt and Herman Geuvers, [_Type Theory and Formal Proof: An Introduction_](https://doi.org/10.1017/CBO9781139567725) (Cambridge University Press, 2014). §2.4 (p. 39) gives the function types of this chapter as formal derivation rules. [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

# Sources and Formalization
%%%
tag := "ch01-s7"
number := false
%%%

Propositions as types and the implication rules follow Mimram, [§0.2](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=11), [§2.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47) and [§§4.1.4, 4.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176). The exercises and their Lean proofs were written for this book.

* *Definition 1.1.* Corresponds to Mimram §0.2.
* *Definition 1.2.* Corresponds to Mimram §2.2.4 (implication introduction and elimination) and §4.1.4 (abstraction and application); Nederpelt–Geuvers §2.4.
* *Exercises 1.2–1.5.* Formulated in this book. Checked in Lean (`composeTerm`, `composeTactic`, `composeThree`).
