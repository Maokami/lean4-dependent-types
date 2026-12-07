import DTBook.Disclosure
import DTBook.Ch16
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Conversion: Computation Inside Types" =>
%%%
tag := "ch17"
file := "chapter-17"
%%%

The typing judgment of [Chapter 16](chapter-16/index.html) has a parameter $`R`, and so far we have used syntactic equality for it. With that choice the conversion rule can only replace a type by itself. Consider the context $`x{:}c_0`, where $`c_0` is the registered name whose definition is $`\mathsf{U}_0`. The variable $`x` has type $`c_0`. Can we use it where an element of $`\mathsf{U}_0` is expected? The trees $`c_0` and $`\mathsf{U}_0` are different, so with $`R` equal to syntactic equality the answer is no, although $`c_0` is by definition just another name for $`\mathsf{U}_0`.

The same problem appears without names. The application $`(\lambda.\,\#0)\,c_0` computes to $`c_0` and then to $`\mathsf{U}_0`, but it is a third, different tree. In a dependent type system such types arise by themselves: the rule `app` gives $`f\,a` the type $`B[a]`, and the instantiated codomain can contain applications and names that have not been computed. A type checker that compares types only as trees would reject many terms that ought to be accepted.

Dependent type theories therefore compare types up to computation. Two types are *definitionally equal*, or *convertible*, when computation can bring them to a common form. In this chapter we define one-step reduction for the core language: β-reduction, which applies a λ-abstraction to its argument, and δ-reduction, which unfolds the name $`c_0`. We take paths of such steps as the parameter $`R`. We also separate three notions that are easy to confuse: conversion in the object language, propositional equality in an object language that has identity types, and Lean's equality of syntax trees.

By the end of the chapter we will have proved that $`(\lambda.\,\#0)\,c_0` reduces to $`\mathsf{U}_0`, that an unregistered name does not reduce, that every term of type $`c_0` also has type $`\mathsf{U}_0`, and that $`c_0` and $`\mathsf{U}_0` are nevertheless different syntax trees.

# Weak head reduction
%%%
tag := "ch17-s1"
%%%

*Definition 17.1 (One-step reduction).* The relation $`t\to u` is defined by three rules.

$$`\dfrac{}{(\lambda.\,b)\,a\to b[a]}\;\beta\qquad\dfrac{}{c_0\to\mathsf{U}_0}\;\delta\qquad\dfrac{f\to g}{f\,a\to g\,a}\;\textsf{fn}`

```lean
namespace Core

inductive Red : E → E → Prop where
  | beta : Red (.app (.lam b) a) (instantiate b a)
  | delta : Red (.name 0) (.univ 0)
  | fn : Red f g → Red (.app f a) (.app g a)
```

The only congruence rule is `fn`, which reduces the function position of an application. There is no rule that reduces inside the body of a λ-abstraction, inside either part of a product, or in the argument of an application. A step therefore always happens at the *head* of the expression: at the leftmost λ-abstraction or name of a chain of applications. This strategy is called *weak head reduction*. The names $`c_k` with $`k\ge 1` are not registered and have no δ-rule; they are *opaque*.

*Definition 17.2 (Reduction paths).* A path from $`t` to $`v`, written $`t\to^* v`, is a finite sequence of steps. It is either empty, when $`t=v`, or a first step $`t\to u` followed by a path from $`u` to $`v`.

```lean
inductive Path : E → E → Prop where
  | refl : Path t t
  | cons : Red t u → Path u v → Path t v
```

*Example 17.1.* The term $`(\lambda.\,\#0)\,c_0` has a path of two steps to $`\mathsf{U}_0`. The first step is β: the body $`\#0` instantiated with $`c_0` is $`c_0`. The second is δ. The term $`\mathsf{U}_0` has no step at all, because no rule has a universe on the left. Exercise 17.1 writes this path in Lean.

# Conversion
%%%
tag := "ch17-s2"
%%%

*Definition 17.3 (Convertibility).* Types $`A` and $`B` are *convertible* if they are joinable by paths: $`A\to^* w` and $`B\to^* w` for some $`w`. In Lean this is `Join Path A B`, an instance of the relation `Join` of Chapter 16. From now on the typing judgment is `Has Path`, and its conversion rule reads

$$`\dfrac{\Gamma\vdash t:A\qquad A\to^* w\qquad B\to^* w}{\Gamma\vdash t:B}\;\textsf{conv}`

*Example 17.2.* In the context $`[c_0]`, the variable $`\#0` has type $`c_0` by `var`, since the stored type $`c_0` is closed and shifting it leaves it unchanged. The types $`c_0` and $`\mathsf{U}_0` are joinable at $`\mathsf{U}_0`: on the left by one δ-step, on the right by the empty path. So `conv` gives $`[c_0]\vdash\#0:\mathsf{U}_0`.

```lean
example : Has Path [.name 0] (.var 0) (.univ 0) :=
  .conv (.var rfl) ⟨_, .cons .delta .refl, .refl⟩
```

The term $`\#0` itself did not change. The rule `conv` changes the type in the conclusion of a derivation and leaves the term as it is. This is the sense of definitional equality: it is a property of derivations, not a new term.

Weak head reduction is only a part of the conversion found in the literature. Mimram's definitional equality (§8.1.4, §8.1.7) is a congruence: it also relates two products whose domains are convertible, and two applications whose arguments are convertible. With our relation, $`\Pi\,c_0.\,\mathsf{U}_0` and $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0` are not joinable, because no step reaches inside a product. This narrower relation is enough for this course: Chapter 19 decides it with a bounded number of head steps.

# Three kinds of equality
%%%
tag := "ch17-s3"
%%%

We now have three different statements that $`c_0` "equals" $`\mathsf{U}_0`, at three different levels.

1. *Equality of syntax trees.* `E.name 0 = E.univ 0` is a proposition of the metalanguage. It compares two elements of the Lean type `E`, and it is false, because the trees have different constructors.
2. *Conversion.* `Join Path (.name 0) (.univ 0)` is also a proposition of the metalanguage, but it describes the object theory: it says that the object-level conversion rule may exchange the two types. Its evidence is a pair of reduction paths. It produces no term of the object language.
3. *Propositional equality.* In a theory with identity types, such as the equality type of Agda in Mimram's §6.6 or Lean's own `Eq`, an equality $`x=y` is itself a type, and a proof of it is a term $`p:\mathrm{Id}_A\,x\,y` that other terms can use. The core language of this course has no identity type, so this third kind of equality does not exist in it.

Exercises 17.3 and 17.4 put the first two side by side.

# Exercises
%%%
tag := "ch17-s4"
number := false
%%%

Do the exercises in the Lean editor below or in a local copy of the chapter's code. Each `sorry` marks a proof to complete.

*17.1.* Write the reduction path of Example 17.1.

```lean -keep
theorem aliasBeta : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := by
  sorry
```

:::disclosure
Hint

Join the two steps with `Path.cons` and end with `Path.refl`. Which rule of `Red` justifies each step?
:::

*17.2.* Show that the unregistered name $`c_1` has no reduction step.

```lean -keep
theorem opaqueName {u} : ¬ Red (.name 1) u := by
  sorry
```

:::disclosure
Hint

Look for a constructor of `Red` whose left side can be `.name 1`. If there is none, case analysis on the assumed step closes the goal.
:::

*17.3.* Show that every term of type $`c_0` also has type $`\mathsf{U}_0`. Does the term $`t` itself need a δ-step?

```lean -keep
theorem changeType (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) := by
  sorry
```

:::disclosure
Hint

The joinability premise of `conv` compares the type of $`t` before and after the rule, not $`t` itself. Give the common reduct explicitly.
:::

*17.4.* Show that $`c_0` and $`\mathsf{U}_0` are different syntax trees.

```lean -keep
theorem syntaxDiffers : E.name 0 ≠ E.univ 0 := by
  sorry
```

:::disclosure
Hint

Distinguish Lean's equality on `E` from the conversion judgment of the object theory. The type `E` derives `DecidableEq`.
:::

*17.5.* Show that $`(\lambda.\,\#0)\,c_0` and $`\mathsf{U}_0` are joinable. Does the right side need any reduction?

```lean -keep
theorem betaJoin : Join Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := by
  sorry
```

:::disclosure
Hint

Choose $`\mathsf{U}_0` as the common reduct and reuse Exercise 17.1.
:::

# Solutions and Further Reading
%%%
tag := "ch17-s5"
number := false
%%%

*17.1.* A β-step followed by a δ-step.

```lean
theorem aliasBeta : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) :=
  .cons .beta (.cons .delta .refl)
```

*17.2.* No constructor of `Red` has a left side of the form `.name 1`, so `cases` on the step leaves no case.

```lean
theorem opaqueName {u} : ¬ Red (.name 1) u := by intro h; cases h
```

*17.3.* No. The term $`t` stays as it is; only the type in the conclusion changes. The common reduct is $`\mathsf{U}_0`, reached from $`c_0` by one δ-step and from $`\mathsf{U}_0` by the empty path.

```lean
theorem changeType (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) :=
  .conv h ⟨_, .cons .delta .refl, .refl⟩
```

*17.4.* The two trees have different constructors, and `decide` evaluates the decidable equality of `E`.

```lean
theorem syntaxDiffers : E.name 0 ≠ E.univ 0 := by decide
```

*17.5.* No. Take $`\mathsf{U}_0` as the common reduct. The left side reaches it by β and then δ, and the right side is already there.

```lean
theorem betaJoin : Join Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) :=
  ⟨_, aliasBeta, .refl⟩
```

Exercises 17.3 and 17.4 together show that conversion is not equality of syntax: $`c_0` and $`\mathsf{U}_0` are interchangeable as types but different as trees. Neither of them is a proof term of an object-level equality. The core language has no constructor that would produce such a term, and `Path` is evidence about reduction described in Lean. [Chapter 18](chapter-18/index.html) asks whether two different universes can ever be joined.

*Public statements of this chapter.*

```lean
example : Path (.app (.lam (.var 0)) (.name 0)) (.univ 0) := aliasBeta
example : ¬ Red (.name 1) u := opaqueName
example (h : Has Path Γ t (.name 0)) : Has Path Γ t (.univ 0) := changeType h
example : E.name 0 ≠ E.univ 0 := syntaxDiffers

end Core
```

*Further reading · Definitions and δ-conversion.* Nederpelt and Geuvers extend $`\lambda C` with definitions in Chapter 9. A definition gives a name to a term, and δ-conversion unfolds it (§9.5–9.6). Their conversion rule then uses β- and δ-conversion together (§9.7). Our single registered name $`c_0` is the smallest instance of this mechanism.

*Further reading · Why the rule set matters.* Because conversion is part of typing, a type checker must decide it. For full βδ-conversion this needs normalization of well-typed terms, a deep theorem that this course does not prove. Weak head reduction with a bound on the number of steps, as in [Chapter 19](chapter-19/index.html), avoids the question at the price of answers that may be "out of fuel".

# Sources and Formalization
%%%
tag := "ch17-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, edition of 2026-12-03: §8.1.4 (p. 374) on definitional equality, §8.1.7 (p. 375) on the rules for equality, and §6.6 (p. 316) on propositional equality in Agda. [§8.1.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) · [§8.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375) · [§6.6](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316)

Rob Nederpelt and Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014): §9.5 (p. 197) on definition unfolding and δ-conversion, §9.6 (p. 200) for examples, and §9.7 (p. 202) on the conversion rule. [Book DOI](https://doi.org/10.1017/CBO9781139567725) · [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *Definitions 17.1–17.3.* Formulated in this book. Mimram's definitional equality and Nederpelt–Geuvers's βδ-conversion are congruences and therefore larger than the relation defined here.
* *Example 17.2.* Checked in Lean.
* *Exercises 17.1–17.5.* Checked in Lean (`aliasBeta`, `opaqueName`, `changeType`, `syntaxDiffers`, `betaJoin`).
