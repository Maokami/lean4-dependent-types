import DTBook.Disclosure
import DTBook.Ch17
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Universes Without Self-Membership" =>
%%%
tag := "ch18"
file := "chapter-18"
%%%

The rule `sort` of [Chapter 16](chapter-16/index.html) gives $`\mathsf{U}_i:\mathsf{U}_{i+1}`, so the universes form a hierarchy $`\mathsf{U}_0:\mathsf{U}_1:\mathsf{U}_2:\cdots`. A simpler design would have a single universe $`\mathsf{U}` of all types, including itself, with the axiom $`\mathsf{U}:\mathsf{U}`. Martin-Löf's first type theory did exactly this, and it is inconsistent: Girard's paradox builds, from $`\mathsf{U}:\mathsf{U}`, a term of every type. The hierarchy avoids the paradox by placing each universe only in larger universes.

In our system no rule concludes $`\mathsf{U}_i:\mathsf{U}_i` directly. But a derivation can end with the conversion rule of [Chapter 17](chapter-17/index.html), and conversion changes types. Could some chain of conversions turn the type $`\mathsf{U}_{i+1}` of $`\mathsf{U}_i` into $`\mathsf{U}_i` itself? Inverting the last rule of a derivation does not settle this, because `conv` may be applied any number of times, and each application only requires that the old and the new type be joinable.

To answer the question we need two facts about reduction. Universes do not reduce at all. And weak head reduction is deterministic, so two reduction paths from the same expression are comparable: one is an initial segment of the other. Together they imply that two universes are joinable only if they are equal. An induction on typing derivations then shows that every type of $`\mathsf{U}_i` reduces to $`\mathsf{U}_{i+1}`.

By the end of the chapter we will have proved that joinable universes have equal levels and that no context derives $`\mathsf{U}_i:\mathsf{U}_i`.

# Universes are normal forms
%%%
tag := "ch18-s1"
%%%

An expression is a *normal form* if it has no reduction step. No rule of Definition 17.1 has a universe on its left side, so every universe is a normal form.

*Lemma 18.1 (Universes do not reduce).* If $`\mathsf{U}_i\to^* v`, then $`v=\mathsf{U}_i`.

A path from $`\mathsf{U}_i` is either empty or starts with a step from $`\mathsf{U}_i`, and there is no such step. The proof is Exercise 18.1.

*Corollary 18.2.* If $`\mathsf{U}_i` and $`\mathsf{U}_j` are joinable, then $`i=j`.

A common reduct $`w` satisfies $`w=\mathsf{U}_i` and $`w=\mathsf{U}_j` by Lemma 18.1, and the constructor `E.univ` is injective. The proof is Exercise 18.2.

*Example 18.1.* For each level the hierarchy has its next step: $`[\,]\vdash\mathsf{U}_i:\mathsf{U}_{i+1}` by `sort`.

```lean
namespace Core

theorem higher : Has Path [] (.univ i) (.univ (i+1)) := .sort
```

# Determinism and comparable paths
%%%
tag := "ch18-s2"
%%%

*Lemma 18.3 (Determinism).* If $`a\to b` and $`a\to c`, then $`b=c`.

*Proof.* By induction on the derivation of $`a\to b`, with case analysis on the derivation of $`a\to c`. If both steps use the same rule, the results agree, using the induction hypothesis in the case `fn`. The rules β and `fn` cannot both apply to one expression: `fn` would need a step from the λ-abstraction in the function position, and λ-abstractions do not reduce. The rule δ applies only to $`c_0`, where no other rule applies. $`\square`

*Lemma 18.4 (Comparable paths).* If $`a\to^* b` and $`a\to^* c`, then $`b\to^* c` or $`c\to^* b`.

*Proof.* By induction on the path $`a\to^* b`, for all $`c`. If it is empty, the second path is a path from $`b` to $`c`. Otherwise it starts with $`a\to u` and continues with $`u\to^* b`. If the second path is empty, then $`c=a`, and $`a\to u\to^* b` is a path from $`c` to $`b`. If it starts with $`a\to u'`, then $`u'=u` by Lemma 18.3, and the induction hypothesis for $`u\to^* b` applies to the rest of the second path. $`\square`

*Lemma 18.5 (Concatenation).* If $`a\to^* b` and $`b\to^* c`, then $`a\to^* c`.

These three lemmas are provided. They are private to this chapter.

```lean
-- A sort can only acquire types in the conversion class of its successor.
private theorem red_unique (h : Red a b) (k : Red a c) : b = c := by
  induction h generalizing c <;> cases k <;> first
    | rfl
    | solve_by_elim [congrArg]
    | exact False.elim (show False by cases ‹Red (.lam _) _›)

private theorem comparable (p : Path a b) (q : Path a c) : Path b c ∨ Path c b := by
  induction p generalizing c with
  | refl => exact .inl q
  | cons h _ ih =>
    cases q with
    | refl => exact .inr (.cons h ‹_›)
    | cons k rest => cases red_unique h k; exact ih rest

private theorem append (p : Path a b) (q : Path b c) : Path a c := by
  induction p with
  | refl => exact q
  | cons s _ ih => exact .cons s (ih q)
```

Lemma 18.4 depends on determinism. Full β-reduction, which may reduce any redex, is not deterministic, and two of its paths from the same term need not be comparable. For such relations the corresponding tool is confluence (the Church–Rosser property), which is harder to prove.

# No universe contains itself
%%%
tag := "ch18-s3"
%%%

*Lemma 18.6 (Types of a universe).* If $`\Gamma\vdash t:A` and $`t=\mathsf{U}_i`, then $`A\to^*\mathsf{U}_{i+1}`.

*Proof.* By induction on the derivation $`D` of $`\Gamma\vdash t:A`. The equation $`t=\mathsf{U}_i` is a separate hypothesis rather than part of the judgment, so that the induction ranges over derivations with any subject $`t`. In the case `conv` the premise has the same subject, and the induction hypothesis applies to it.

* *Case* `sort`. Then $`t=\mathsf{U}_k` and $`A=\mathsf{U}_{k+1}`; the equation gives $`k=i`, and the empty path suffices.
* *Case* `conv`. The premises are $`D':\Gamma\vdash t:A'` and a common reduct $`w` with $`A'\to^* w` and $`A\to^* w`. The induction hypothesis for $`D'` gives $`A'\to^*\mathsf{U}_{i+1}`. By Lemma 18.4 applied to the two paths from $`A'`, either $`\mathsf{U}_{i+1}\to^* w` or $`w\to^*\mathsf{U}_{i+1}`. In the first case $`w=\mathsf{U}_{i+1}` by Lemma 18.1, and $`A\to^* w` is the required path. In the second case Lemma 18.5 joins $`A\to^* w` and $`w\to^*\mathsf{U}_{i+1}`.
* *Other cases.* The subject of the conclusion is a variable, a name, a product, an abstraction or an application, which contradicts $`t=\mathsf{U}_i`. $`\square`

*Theorem 18.7 (No self-membership).* For every context $`\Gamma` and level $`i`, the judgment $`\Gamma\vdash\mathsf{U}_i:\mathsf{U}_i` is not derivable.

*Proof.* Lemma 18.6 with $`t=A=\mathsf{U}_i` gives $`\mathsf{U}_i\to^*\mathsf{U}_{i+1}`. Lemma 18.1 gives $`\mathsf{U}_{i+1}=\mathsf{U}_i`, so $`i+1=i`, which is impossible. $`\square`

Theorem 18.7 rules out one judgment. It is not a proof that the type system is consistent: consistency would say that some type has no closed term, and it needs a much stronger argument, such as normalization.

# Exercises
%%%
tag := "ch18-s4"
number := false
%%%

Do the exercises in the Lean editor below or in a local copy of the chapter's code. Each `sorry` marks a proof to complete.

*18.1.* Prove Lemma 18.1.

```lean -keep
theorem univNormal (p : Path (.univ i) v) : v = .univ i := by
  sorry
```

:::disclosure
Hint

Do case analysis on the path. In the nonempty case the first step starts from a universe; case analysis on that step leaves no case.
:::

*18.2.* Prove Corollary 18.2. In particular, can reduction paths from $`\mathsf{U}_2` and from $`\mathsf{U}_3` reach the same expression?

```lean -keep
theorem apart (h : Join Path (.univ i) (.univ j)) : i = j := by
  sorry
```

:::disclosure
Hint

Destructure the join into a common reduct and two paths, apply `univNormal` to both, and use the injectivity lemma `E.univ.inj`.
:::

*18.3.* Prove Lemma 18.6.

```lean -keep
private theorem sortClass (h : Has Path Γ t A) (eq : t = .univ i) : Path A (.univ (i+1)) := by
  sorry
```

:::disclosure
Hint

Use `induction h`. In the case `sort`, `cases eq` identifies the levels. In the case `conv`, destructure the join and apply `comparable` to the induction hypothesis and the left path. All other cases are closed by `cases eq`.
:::

:::disclosure
Hint 2

`comparable` uses the one-step determinism of `Red` (Lemma 18.3). It is a property of this weak head reduction, not of β-reduction in general.
:::

*18.4.* Prove Theorem 18.7.

```lean -keep
theorem noSelf (i : Nat) : ¬ Has Path Γ (.univ i) (.univ i) := by
  sorry
```

:::disclosure
Hint

Apply `sortClass` with `rfl`, then `univNormal` and `E.univ.inj`. The resulting equation between natural numbers is closed by `omega`.
:::

*18.5.* Suppose $`\mathsf{U}_1` and $`\mathsf{U}_2` had a common reduct. Which equation between natural numbers would follow? Predict the answer, then refute the assumption.

```lean -keep
theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) := by
  sorry
```

:::disclosure
Hint

Corollary 18.2 turns the assumption into an equation that `cases` can refute.
:::

# Solutions and Further Reading
%%%
tag := "ch18-s5"
number := false
%%%

*18.1.* The empty path ends at $`\mathsf{U}_i`, and a nonempty path would start with a step from a universe.

```lean
theorem univNormal (p : Path (.univ i) v) : v = .univ i := by
  cases p with
  | refl => rfl
  | cons s _ => cases s
```

*18.2.* Both paths from the universes are empty, so the common reduct equals both universes. For $`\mathsf{U}_2` and $`\mathsf{U}_3` a common reduct would give $`2=3`; so it is impossible.

```lean
theorem apart (h : Join Path (.univ i) (.univ j)) : i = j := by
  obtain ⟨v,l,r⟩ := h
  exact E.univ.inj ((univNormal l).symm.trans (univNormal r))
```

*18.3.* The proof follows the cases of Lemma 18.6.

```lean
private theorem sortClass (h : Has Path Γ t A) (eq : t = .univ i) : Path A (.univ (i+1)) := by
  induction h with
  | sort => cases eq; exact .refl
  | conv _ j ih =>
    obtain ⟨w,l,r⟩ := j
    cases comparable (ih eq) l with
    | inl p => cases univNormal p; exact r
    | inr p => exact append r p
  | _ => cases eq
```

*18.4.* Lemma 18.6 and Lemma 18.1 give $`i+1=i`.

```lean
theorem noSelf (i : Nat) : ¬ Has Path Γ (.univ i) (.univ i) := by
  intro h
  have bad := E.univ.inj (univNormal (sortClass h rfl))
  omega
```

*18.5.* Both universes are normal forms, so `apart` gives the equation $`1=2` of levels. Both sides start with the successor; injectivity of the successor gives $`0=1`, where zero and successor clash. `cases` performs these two steps.

```lean
theorem apartOneTwo : ¬ Join Path (.univ 1) (.univ 2) :=
  fun h => by cases apart h
```

[Chapter 19](chapter-19/index.html) checks universes and products of this kind with a program that is given a bounded amount of computation.

*Public statements of this chapter.*

```lean
example (p : Path (.univ i) v) : v = .univ i := univNormal p
example : Has Path [] (.univ i) (.univ (i+1)) := higher
example : ¬ Has Path Γ (.univ i) (.univ i) := noSelf i
example (h : Join Path (.univ i) (.univ j)) : i = j := apart h

end Core
```

*Further reading · Paradoxes.* Mimram explains the role of the type of types in §8.2.1, derives Russell's paradox in a type theory with $`\mathsf{Type}:\mathsf{Type}` in §8.2.2, and presents Girard's paradox in §8.2.3. His fix in §8.2.4 is a hierarchy of universes, as here.

*Further reading · Two sorts versus a hierarchy.* The λ-cube of [Chapter 15](chapter-15/index.html) uses two sorts with the single axiom $`\ast:\square`, and $`\square` has no type. Nederpelt and Geuvers discuss the sort rule of this two-sort presentation in §4.2. A hierarchy replaces the two sorts by $`\mathsf{U}_0,\mathsf{U}_1,\ldots`, so that every universe has a type. Lean's own universes `Sort u` form such a hierarchy.

# Sources and Formalization
%%%
tag := "ch18-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, edition of 2026-12-03: §8.2.1 (p. 380) on the type of types, §8.2.3 (p. 384) on Girard's paradox, and §8.2.4 (p. 388) on the hierarchy of universes. [§8.2.1](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=380) · [§8.2.3](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=384) · [§8.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=388)

Rob Nederpelt and Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §4.2 (p. 88), for comparison with the two-sort rules. [Book DOI](https://doi.org/10.1017/CBO9781139567725) · [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *Lemma 18.1 and Corollary 18.2.* Formulated in this book. Checked in Lean (`univNormal`, `apart`).
* *Example 18.1.* Checked in Lean (`higher`).
* *Lemmas 18.3–18.5.* Formulated in this book. Checked in Lean (private lemmas `red_unique`, `comparable`, `append`).
* *Lemma 18.6.* Formulated in this book. Checked in Lean (private lemma `sortClass`).
* *Theorem 18.7.* Formulated in this book; compare Mimram §8.2.4. Checked in Lean (`noSelf`).
* *Exercise 18.5.* Checked in Lean (`apartOneTwo`).
