import DTBook.Disclosure
import DTBook.Ch08
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Contexts and Typing Derivations" =>
%%%
tag := "ch09"
file := "chapter-09"
%%%

Chapter 8 gave the terms of a small functional language: variables as de Bruijn indices, boolean literals, conditionals, annotated abstractions and applications. The grammar accepts every tree built from these constructors, including trees that make no sense as programs. The term $`\mathsf{true}\ \mathsf{false}` applies a boolean as if it were a function. The term $`\mathsf{if}\ (\lambda{:}\mathsf{bool}.\,\#0)\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` uses a function as a condition. The term $`\#0` on its own refers to a variable that nothing binds.

When such terms are run, evaluation reaches a point where no rule applies although no answer has been produced. We want to rule them out before running them, by a static check. The check is a *typing judgment* $`\Gamma\vdash t:A`, read "in context $`\Gamma`, the term $`t` has type $`A`". The context records the types of the free variables. Because a variable is an index, the context is a list, and entry $`i` is the type of $`\#i`.

The typing judgment is defined, like one-step reduction in Chapter 7, by inference rules, and a typing derivation is a tree of rule applications. Two directions of reasoning will matter. Building a derivation shows that a term has a type. Inverting a derivation, that is, reading off the premises of the last rule, recovers information about the parts of a well-typed term.

By the end of this chapter we will have defined contexts and the typing rules of the simply typed lambda calculus with booleans in Lean, derived the type $`\mathsf{bool}\to\mathsf{bool}` for the identity function in the empty context, proved that the open term $`\#0` has no type in the empty context, and proved the inversion lemma for applications: a derivation for $`t_1\,t_2` yields a type $`A` with derivations for $`t_1:A\to B` and $`t_2:A`.

# Contexts and typing rules
%%%
tag := "ch09-s1"
%%%

*Definition 9.1 (Contexts).* A *typing context* $`\Gamma` is a finite list of types. The entry at position $`0`, the head of the list, is the type of the most recently bound variable. We write $`A::\Gamma` for the context with $`A` added at the front and $`\Gamma(i)=A` when entry $`i` of $`\Gamma` exists and equals $`A`. The empty context is written $`[]`.

Adding an entry at the front of a context matches moving under a binder in Chapter 8. Under one more abstraction, index $`0` refers to the new parameter, and index $`i+1` to what index $`i` referred to outside. In Lean a context is a `List Ty`, and `Γ[i]?` is the lookup, which returns `some A` or `none`.

*Definition 9.2 (Typing).* The judgment $`\Gamma\vdash t:A` is the least relation closed under the following rules.

$$`\frac{\Gamma(i)=A}{\Gamma\vdash\#i:A}\ \textsf{T-Var}\qquad\frac{}{\Gamma\vdash b:\mathsf{bool}}\ \textsf{T-Lit}`

$$`\frac{\Gamma\vdash t_1:\mathsf{bool}\quad\Gamma\vdash t_2:A\quad\Gamma\vdash t_3:A}{\Gamma\vdash\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3:A}\ \textsf{T-If}`

$$`\frac{A::\Gamma\vdash t:B}{\Gamma\vdash\lambda{:}A.\,t:A\to B}\ \textsf{T-Abs}\qquad\frac{\Gamma\vdash t_1:A\to B\quad\Gamma\vdash t_2:A}{\Gamma\vdash t_1\,t_2:B}\ \textsf{T-App}`

The rule T-Var has a side condition instead of a premise judgment: the lookup must succeed with the type $`A`. T-Lit applies to both literals $`b\in\{\mathsf{true},\mathsf{false}\}`. T-If requires a boolean condition and the same type $`A` for both branches, whichever branch would be taken. T-Abs is the only rule whose premise has a different context from its conclusion: the body is checked in the context extended by the annotation $`A`. In T-App the type $`A` of the argument occurs in both premises and not in the conclusion.

In Lean the judgment is the inductive family `HasType : Ctx → Tm → Ty → Prop` with one constructor per rule. The rule T-Lit is the constructor `lit`, which covers both literals.

```lean
namespace STLC

abbrev Ctx := List Ty

inductive HasType : Ctx → Tm → Ty → Prop where
  | var : Γ[i]? = some A → HasType Γ (.var i) A
  | lit : HasType Γ (.lit b) .bool
  | ite : HasType Γ c .bool → HasType Γ t A →
      HasType Γ e A → HasType Γ (.ite c t e) A
  | lam : HasType (A :: Γ) b B →
      HasType Γ (.lam A b) (.arr A B)
  | app : HasType Γ f (.arr A B) → HasType Γ a A →
      HasType Γ (.app f a) B
```

The whole judgment $`\Gamma\vdash t:A` belongs to the object language's type system. The Lean proposition `HasType Γ t A` states it, and a proof of the proposition is a derivation.

# Derivations
%%%
tag := "ch09-s2"
%%%

*Example 9.1 (Identity function).* In the empty context, the identity function $`\lambda{:}\mathsf{bool}.\,\#0` has type $`\mathsf{bool}\to\mathsf{bool}`. Read the derivation from the root. The term is an abstraction, so the last rule is T-Abs, and its premise checks the body $`\#0` in the context $`[\mathsf{bool}]`. Lookup of index $`0` in $`[\mathsf{bool}]` gives $`\mathsf{bool}`, so T-Var applies:

$$`\frac{\dfrac{[\mathsf{bool}](0)=\mathsf{bool}}{[\mathsf{bool}]\vdash\#0:\mathsf{bool}}\ \textsf{T-Var}}{[]\vdash\lambda{:}\mathsf{bool}.\,\#0:\mathsf{bool}\to\mathsf{bool}}\ \textsf{T-Abs}`

*Example 9.2 (An application).* The term $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}` has type $`\mathsf{bool}` in the empty context. The last rule is T-App with $`A=\mathsf{bool}` and $`B=\mathsf{bool}`. Its first premise is the derivation of Example 9.1, and its second premise is T-Lit for $`\mathsf{true}`. The order of the premises matters. The first concerns the function and the second the argument.

*Lemma 9.1 (Open variable).* For every type $`A`, there is no derivation of $`[]\vdash\#0:A`.

*Proof.* Suppose there is one and invert its last rule. The term is a variable, so the rule is T-Var, and its side condition says that entry $`0` of the empty context is $`A`. The empty context has no entries, so the lookup gives nothing and the side condition fails. $`\square`

The variable $`\#0` does have a type in a non-empty context. In $`[\mathsf{bool}]` it has type $`\mathsf{bool}`, as in the premise of Example 9.1. Whether a term has a type depends on the context. A term can be typed in the empty context only if it is *closed*, that is, only if all its variables are bound.

# Inversion
%%%
tag := "ch09-s3"
%%%

The proof of Lemma 9.1 used the fact that the shape of the term determines the last rule of every derivation. Each constructor of terms appears in the conclusion of exactly one rule. A variable can only be typed by T-Var, an abstraction only by T-Abs, and an application only by T-App. Read backwards, each rule therefore gives an *inversion* lemma. The one for applications is the most useful, because the premises of T-App mention a type that the conclusion does not.

*Lemma 9.2 (Inversion for application).* If $`\Gamma\vdash t_1\,t_2:B`, then there is a type $`A` with $`\Gamma\vdash t_1:A\to B` and $`\Gamma\vdash t_2:A`.

*Proof.* Invert the given derivation. The term is an application, so the last rule is T-App. That rule was applied with some type $`A`, and its two premises are the required derivations. $`\square`

The conclusion is an existential statement. The type $`A` is not determined by $`\Gamma`, $`t_1\,t_2` and $`B` as they appear in the judgment. It is a witness extracted from the derivation, namely the domain of the function's type. Chapter 11 uses Lemma 9.2 and the analogous facts for the other rules to show that a reduction step preserves the type, and Chapter 10 needs the rules themselves to move derivations between contexts.

# Exercises
%%%
tag := "ch09-s4"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a proof and keep the declaration header as it is.

*9.1.* Write the derivation of Example 9.1 as a Lean proof term.

```lean -keep
theorem boolId :
    HasType [] (.lam .bool (.var 0)) (.arr .bool .bool) := by
  sorry
```

*9.2.* Prove Lemma 9.1. Check the lookup equation of the only possible last rule.

```lean -keep
theorem emptyVar {A} : ¬ HasType [] (.var 0) A := by
  sorry
```

*9.3.* Prove Lemma 9.2. From the evidence that the application has type $`B`, extract the hidden argument type and the two premises.

```lean -keep
theorem app_inv (h : HasType Γ (.app f a) B) :
    ∃ A, HasType Γ f (.arr A B) ∧ HasType Γ a A := by
  sorry
```

:::disclosure
Hint

For the existential, supply the type. For the conjunction, supply the derivation for the function and then the derivation for the argument.
:::

*9.4.* What are the two premises of T-App when we derive the type of $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}` in Example 9.2? Give the derivation in Lean.

```lean -keep
theorem applyBoolId :
    HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool := by
  sorry
```

*9.5.* Apply Lemma 9.2 to the derivation of Exercise 9.4. Which type $`A` does it recover?

# Solutions and Further Reading
%%%
tag := "ch09-s5"
number := false
%%%

*9.1.* The derivation is T-Abs over T-Var. The lookup equation of T-Var holds by computation.

```lean
theorem boolId :
    HasType [] (.lam .bool (.var 0)) (.arr .bool .bool) :=
  .lam (.var rfl)
```

*9.2.* After `cases h` only the constructor `var` remains, and its premise is the lookup `[][0]? = some A`. The lookup computes to `none`, so `cases` on the equation closes the goal.

```lean
theorem emptyVar {A} : ¬ HasType [] (.var 0) A := by
  intro h
  cases h with
  | var look => cases look
```

*9.3.* Inversion leaves only `app`. Its premises are the two derivations, and the argument type is the witness.

```lean
theorem app_inv (h : HasType Γ (.app f a) B) :
    ∃ A, HasType Γ f (.arr A B) ∧ HasType Γ a A := by
  cases h with
  | app hf ha => exact ⟨_, hf, ha⟩
```

*9.4.* The first premise is the derivation `boolId` of the arrow type for the identity function in the empty context. The second is `HasType.lit`, the type $`\mathsf{bool}` of the literal $`\mathsf{true}`. If the two premises are swapped, a derivation for a literal stands where the function's derivation is required, and Lean rejects the term.

```lean
theorem applyBoolId :
    HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool :=
  .app boolId .lit
```

The same derivation can be given with named constructors.

```lean
example :
    HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool := by
  exact HasType.app boolId HasType.lit
```

*9.5.* The witness is $`\mathsf{bool}`. In the empty context the function has a derivation of $`\mathsf{bool}\to\mathsf{bool}`, and the argument has a derivation of $`\mathsf{bool}` by T-Lit.

```lean
example :
    ∃ A, HasType [] (.lam .bool (.var 0)) (.arr A .bool) ∧
      HasType [] (.lit true) A :=
  app_inv applyBoolId

end STLC
```

*Further reading · Church and Curry.* The abstractions of this chapter carry the type of their parameter, as in Church's formulation. Mimram §4.1.2–4.1.4 presents contexts and the typing rules in this style, and Nederpelt and Geuvers §2.4 give the derivation rules of $`\lambda{\to}` in Church style with a worked derivation. In Curry's formulation abstractions are unannotated, and a term such as $`\lambda x.\,x` has many types. With annotations, every typable term has exactly one type in a given context. Chapter 12 turns this observation into an algorithm.

*Further reading · Basic properties.* Mimram §4.1.5 lists the basic properties of the typing system: typing is preserved by adding unused entries to the context and by substituting well-typed terms for variables. These are the subject of Chapter 10.

# Sources and Formalization
%%%
tag := "ch09-s6"
number := false
%%%

The typing rules are those of the simply typed lambda calculus with booleans in Mimram, *Program = Proof* (edition of 2026-12-03), §§4.1.2–4.1.4, and in Nederpelt–Geuvers §2.4, written with de Bruijn indices so that the context is a list. [Mimram, §4.1.2, p. 175](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=175) · [Mimram, §4.1.4, p. 176](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176) · [Nederpelt–Geuvers, contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definitions 9.1 and 9.2.* Mimram §§4.1.2–4.1.4; Nederpelt–Geuvers §2.4; TAPL §9.2. Checked in Lean.
* *Examples 9.1 and 9.2.* Formulated in this book. Checked in Lean (Exercises 9.1 and 9.4).
* *Lemma 9.1.* Formulated in this book. Checked in Lean (Exercise 9.2).
* *Lemma 9.2.* TAPL §9.3, inversion of the typing relation. Checked in Lean (Exercise 9.3).
