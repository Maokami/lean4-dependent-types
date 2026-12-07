import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Three Axes of Dependency: The Lambda Cube" =>
%%%
tag := "ch15"
file := "chapter-15"
%%%

In [Chapter 14](chapter-14/index.html) we added type variables to the simply typed language. The polymorphic identity $`\Lambda\alpha.\,\lambda x{:}\alpha.\,x` has type $`\forall\alpha.\,\alpha\to\alpha`, and applying it to the type $`\mathsf{bool}` gives a function of type $`\mathsf{bool}\to\mathsf{bool}`. A term can now take a type as its argument. The language still has two separate grammars, `SystemF.Ty` for types and `SystemF.Tm` for terms, and no type ever takes an argument.

Two kinds of abstraction are therefore still missing. A *type operator* such as $`\lambda\alpha.\,\alpha\to\alpha` would send a type to a type; System F has no syntax for it. A *type family* such as the type $`\mathsf{Vec}\ n` of vectors of length $`n` would send a term to a type. This is the dependency we used in Lean in Chapters 5 and 6 with `Vector α n`. System F cannot express it either, because its types never contain terms.

Barendregt's *λ-cube* organizes these extensions. Terms and types are written in one grammar, the sort $`\ast` classifies types, and the sort $`\square` classifies kinds, with $`\ast:\square`. A product $`\Pi x{:}A.\,B` may be formed when $`A` lies in a sort $`s_1` and $`B` lies in a sort $`s_2`, provided the system contains the rule $`(s_1,s_2)`. The simply typed λ-calculus has only the rule $`(\ast,\ast)`. Each of the three other pairs is one independent axis, and choosing any subset of them gives one of the eight corners of the cube.

This chapter does not yet build a dependent type system; [Chapter 16](chapter-16/index.html) does that. Its product rule switches on all three axes at once, and it replaces the two sorts by a hierarchy of universes $`\mathsf{U}_0:\mathsf{U}_1:\cdots`. Here we model only the choice of formation rules: a configuration of three Boolean flags and an inductive relation saying which pairs of sorts the configuration permits. By the end of the chapter we will have proved, for each axis, that its formation rule is derivable exactly when its flag is on, and that the configuration with type operators alone forms products from $`\square` to $`\square` but not from $`\square` to $`\ast`.

# Sorts and product formation
%%%
tag := "ch15-s1"
%%%

*Definition 15.1 (Sorts).* There are two sorts. The sort $`\ast` classifies types: $`\mathsf{Nat}:\ast` and $`\mathsf{Nat}\to\mathsf{Bool}:\ast`. The sort $`\square` classifies kinds: $`\ast:\square` and $`\ast\to\ast:\square`. In Lean the two sorts are the constructors of `SortTag`.

```lean
namespace Cube

inductive SortTag where | star | box deriving DecidableEq
```

*Definition 15.2 (Product formation rule).* For sorts $`s_1,s_2`, the rule $`(s_1,s_2)` is

$$`\dfrac{\Gamma\vdash A:s_1\qquad\Gamma,\,x{:}A\vdash B:s_2}{\Gamma\vdash\Pi x{:}A.\,B:s_2}\;(s_1,s_2)`

The first premise fixes the sort of the domain and the second the sort of the codomain, which may mention the bound variable $`x`. The conclusion lies in the sort of the codomain. When $`x` does not occur in $`B` we write $`A\to B` for $`\Pi x{:}A.\,B`.

The four pairs describe four kinds of function.

1. $`(\ast,\ast)`: functions from terms to terms, such as $`\mathsf{Nat}\to\mathsf{Bool}:\ast`. This is the simply typed λ-calculus $`\lambda{\to}`.
2. $`(\square,\ast)`: terms that depend on types. The product $`\Pi\alpha{:}\ast.\,\alpha\to\alpha` has a domain of sort $`\square` and a codomain of sort $`\ast`. It is the type $`\forall\alpha.\,\alpha\to\alpha` of Chapter 14, and the rule gives System F, written $`\lambda 2`.
3. $`(\square,\square)`: types that depend on types. The kind $`\ast\to\ast` of the type operator $`\lambda\alpha{:}\ast.\,\alpha\to\alpha` is formed by this rule. Alone with $`(\ast,\ast)` it gives $`\lambda\underline{\omega}`.
4. $`(\ast,\square)`: types that depend on terms. The kind $`\mathsf{Nat}\to\ast` of the family $`\mathsf{Vec}` is formed by this rule. Alone with $`(\ast,\ast)` it gives $`\lambda P`.

*Definition 15.3 (Configurations and permitted rules).* A *configuration* is a triple of Booleans $`(\mathit{poly},\mathit{operator},\mathit{family})`. The configuration permits the rule $`(\ast,\ast)` always, the rule $`(\square,\ast)` when $`\mathit{poly}` is true, the rule $`(\square,\square)` when $`\mathit{operator}` is true, and the rule $`(\ast,\square)` when $`\mathit{family}` is true.

```lean
structure Axes where
  poly : Bool
  operator : Bool
  family : Bool

inductive Forms (cfg : Axes) : SortTag → SortTag → Prop where
  | simple : Forms cfg .star .star
  | poly : cfg.poly = true → Forms cfg .box .star
  | operator : cfg.operator = true → Forms cfg .box .box
  | family : cfg.family = true → Forms cfg .star .box
```

`Forms cfg s₁ s₂` is a proposition of the metalanguage, Lean. It says that the configuration `cfg` contains the rule $`(s_1,s_2)`. It is not a typing judgment: there are no contexts, terms or types here, only the names of the two sorts. Each constructor of `Forms` is one rule of Definition 15.3, and its premise, if any, is the equation that switches the corresponding axis on. The constructor `simple` has no premise.

The eight configurations are the eight corners of the cube. In the order $`(\mathit{poly},\mathit{operator},\mathit{family})`: $`(\mathsf{f},\mathsf{f},\mathsf{f})` is $`\lambda{\to}`, $`(\mathsf{t},\mathsf{f},\mathsf{f})` is $`\lambda 2`, $`(\mathsf{f},\mathsf{t},\mathsf{f})` is $`\lambda\underline{\omega}`, $`(\mathsf{f},\mathsf{f},\mathsf{t})` is $`\lambda P`, $`(\mathsf{t},\mathsf{t},\mathsf{f})` is $`\lambda\omega` (System $`F_\omega`), $`(\mathsf{t},\mathsf{f},\mathsf{t})` is $`\lambda P2`, $`(\mathsf{f},\mathsf{t},\mathsf{t})` is $`\lambda P\underline{\omega}`, and $`(\mathsf{t},\mathsf{t},\mathsf{t})` is the calculus of constructions $`\lambda C`.

*Example 15.1.* In the configuration $`(\mathsf{t},\mathsf{f},\mathsf{f})` of System F, the rule $`(\square,\ast)` is derivable by the constructor `poly` applied to the proof `rfl` of $`\mathsf{true}=\mathsf{true}`:

```lean
example : Forms ⟨true, false, false⟩ .box .star := .poly rfl
```

# Inversion: reading a configuration from its rules
%%%
tag := "ch15-s2"
%%%

Example 15.1 goes from a flag to a rule. The converse question is how to show that a rule is *not* permitted. Suppose we have a derivation of `Forms cfg .box .star`. Its last constructor must have the conclusion indices $`(\square,\ast)`. The four constructors have four different pairs of indices, so only `poly` fits, and its premise gives `cfg.poly = true`. This is *inversion*: from a derivation of a judgment we recover the premises of the only rule that can conclude it. In Lean, `cases h` on such a derivation `h` performs exactly this analysis and leaves one case.

*Theorem 15.2 (Each axis is controlled by its flag).* For every configuration $`c`:

* (a) $`c` permits $`(\square,\ast)` if and only if $`\mathit{poly}=\mathsf{true}` in $`c`.
* (b) $`c` permits $`(\square,\square)` if and only if $`\mathit{operator}=\mathsf{true}` in $`c`.
* (c) $`c` permits $`(\ast,\square)` if and only if $`\mathit{family}=\mathsf{true}` in $`c`.

The direction from right to left applies the constructor of the axis. The direction from left to right is the inversion just described. The three parts are Exercises 15.1–15.3 below. Part (a) explains why the configuration $`(\mathsf{f},\mathsf{t},\mathsf{f})` of $`\lambda\underline{\omega}` rejects the polymorphic identity type $`\Pi\alpha{:}\ast.\,\alpha\to\alpha`: a derivation of $`(\square,\ast)` would give $`\mathsf{false}=\mathsf{true}`. The rule $`(\ast,\ast)` is not controlled by any flag; it is permitted in every configuration.

# Exercises
%%%
tag := "ch15-s3"
number := false
%%%

Do the exercises in the Lean editor below or in a local copy of the chapter's code. Each `sorry` marks a proof to complete.

*15.1.* Prove Theorem 15.2(a).

```lean -keep
theorem poly_iff : Forms c .box .star ↔ c.poly = true := by
  sorry
```

:::disclosure
Hint

Use `constructor` to split the two directions. From left to right, `intro h; cases h` leaves only the case of the constructor whose conclusion indices are `.box .star`, and its premise is the equation you need. From right to left, apply that constructor.
:::

:::disclosure
Hint 2

`simple` has no flag premise, and the other three constructors have pairwise different conclusion indices. So `cases h` never leaves more than one case.
:::

*15.2.* Prove Theorem 15.2(b).

```lean -keep
theorem operator_iff : Forms c .box .box ↔ c.operator = true := by
  sorry
```

:::disclosure
Hint

The proof has the same shape as Exercise 15.1, with the constructor `operator`.
:::

*15.3.* Prove Theorem 15.2(c).

```lean -keep
theorem family_iff : Forms c .star .box ↔ c.family = true := by
  sorry
```

:::disclosure
Hint

The proof has the same shape as Exercise 15.1, with the constructor `family`.
:::

*15.4.* Consider the configuration $`(\mathsf{f},\mathsf{t},\mathsf{f})` in which only type operators are switched on. Which of the products from $`\square` to $`\square` and from $`\square` to $`\ast` can it form? Predict the answer, then prove it. Of the six directions in Theorem 15.2, which one explains the rejection?

```lean -keep
theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star := by
  sorry
```

:::disclosure
Hint

The first conjunct reads the field `operator` and the second the field `poly`. For the second, assume a derivation and use Exercise 15.1 to turn it into an equation between Booleans.
:::

*15.5.* Switch all three flags off. Can the configuration still form the product from $`\ast` to $`\ast`? Which of the other three pairs are rejected, and by which direction of Theorem 15.2?

# Solutions and Further Reading
%%%
tag := "ch15-s4"
number := false
%%%

*15.1.* From left to right, case analysis on the derivation leaves only `poly`, whose premise is the goal. From right to left, `Forms.poly` turns the equation into a derivation.

```lean
theorem poly_iff : Forms c .box .star ↔ c.poly = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.poly
```

*15.2.* The same argument with the constructor `operator`.

```lean
theorem operator_iff : Forms c .box .box ↔ c.operator = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.operator
```

*15.3.* The same argument with the constructor `family`.

```lean
theorem family_iff : Forms c .star .box ↔ c.family = true := by
  constructor
  · intro h; cases h; assumption
  · exact Forms.family
```

*15.4.* Only the product from $`\square` to $`\square` can be formed. It is derived by `operator` applied to `rfl`, that is, by the right-to-left direction of Theorem 15.2(b). For the product from $`\square` to $`\ast`, the left-to-right direction of Theorem 15.2(a) turns a derivation into $`\mathsf{false}=\mathsf{true}`, and `cases` closes a goal with this impossible equation. The left-to-right direction of (a) is the one that explains the rejection. The product from $`\ast` to $`\square` is rejected in the same way by the left-to-right direction of (c).

```lean
theorem operatorOnly : Forms ⟨false,true,false⟩ .box .box ∧ ¬ Forms ⟨false,true,false⟩ .box .star :=
  ⟨.operator rfl, fun h => by cases poly_iff.mp h⟩
```

*15.5.* Yes: `simple` has no premise, so the product from $`\ast` to $`\ast` exists in every configuration, and with all flags off we have exactly $`\lambda{\to}`. The other three pairs are rejected, each by the left-to-right direction of its part of Theorem 15.2, which would require $`\mathsf{false}=\mathsf{true}`. The rule for dependent products in [Chapter 16](chapter-16/index.html) lets the domain and the codomain lie in universes of any levels, so it switches on the other three axes, including the axis $`(\ast,\square)` of type families.

```lean
example : Forms ⟨false,false,false⟩ .star .star := .simple
example : ¬ Forms ⟨false,false,false⟩ .box .star := fun h => by cases poly_iff.mp h
example : ¬ Forms ⟨false,false,false⟩ .box .box := fun h => by cases operator_iff.mp h
example : ¬ Forms ⟨false,false,false⟩ .star .box := fun h => by cases family_iff.mp h
```

*Public statements of this chapter.* The following checks state the results of the chapter in the form that later chapters may rely on.

```lean
example : Forms c .box .star ↔ c.poly = true := poly_iff
example : Forms c .box .box ↔ c.operator = true := operator_iff
example : Forms c .star .box ↔ c.family = true := family_iff
example : Forms ⟨true,false,false⟩ .box .star := .poly rfl
example : ¬ Forms ⟨true,false,false⟩ .star .box := by intro h; cases family_iff.mp h

end Cube
```

*Further reading · Pure type systems.* The cube is one family of *pure type systems*. A pure type system is given by a set of sorts, a set of axioms such as $`\ast:\square`, and a set of rules such as $`(\square,\ast)`. Nederpelt and Geuvers present the cube this way in §6.2 and the calculus of constructions $`\lambda C` in §6.1. Some presentations use rules with three sorts $`(s_1,s_2,s_3)`, where the product lands in $`s_3`; Definition 15.2 is the special case $`s_3=s_2`.

*Further reading · Where Lean sits.* Lean's type theory has all three axes and more. It replaces the two sorts by an infinite hierarchy of universes and adds inductive types. Our core language of [Chapter 16](chapter-16/index.html) also has a hierarchy of universes, and [Chapter 18](chapter-18/index.html) explains why a single sort that contains itself must be avoided and proves that no universe of the hierarchy contains itself.

# Sources and Formalization
%%%
tag := "ch15-s5"
number := false
%%%

Rob Nederpelt and Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §6.1 (p. 123) and §6.2 (p. 125). [Book DOI](https://doi.org/10.1017/CBO9781139567725) · [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

Samuel Mimram, _Program = Proof_, edition of 2026-12-03, §8.1.10 (p. 377), for the rules of Π-types in a single dependent system, to compare with Definition 15.2. [Author's PDF, §8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)

Benjamin C. Pierce, _Types and Programming Languages_ (MIT Press, 2002), §23.3 (p. 341) for System F and §30.1 (p. 449) for System $`F_\omega`. [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definition 15.2.* Source: Nederpelt–Geuvers §6.2. The rule with two sorts follows their presentation.
* *Definition 15.3.* Formulated in this book as a model of the choice of rules.
* *Example 15.1.* Checked in Lean.
* *Theorem 15.2.* Formulated in this book. Checked in Lean (`poly_iff`, `operator_iff`, `family_iff`).
* *Exercises 15.4–15.5.* Checked in Lean (`operatorOnly` and the examples of the solution to 15.5).
