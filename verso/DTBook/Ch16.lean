import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Contexts and Dependent Products" =>
%%%
tag := "ch16"
file := "chapter-16"
%%%

[Chapter 15](chapter-15/index.html) named the axis $`(\ast,\square)` on which types depend on terms, but only as a flag in a configuration. To use that axis, a type must be able to contain a term. The languages of Chapters 9–14 cannot do this: types and terms were separate grammars, so a type could mention a type variable but never a term variable. In this chapter types and terms are written in one grammar, and the same variables range over both.

Two things change once types contain variables. First, the order of a context matters. In the context $`X{:}\mathsf{U}_0,\ x{:}X`, the type of $`x` mentions $`X`, so $`X` must be declared first. A context is *well formed* only if each of its types is a type in the context of the assumptions before it. Second, the result type of an application is computed. If $`f:\Pi x{:}A.\,B` and $`a:A`, then $`f\,a:B[x:=a]`: the argument is substituted into the codomain. With de Bruijn indices this substitution must adjust the free variables of $`a` whenever it passes under a binder.

The typing judgment of this chapter has a parameter $`R`, a relation that says when one type may replace another. [Chapter 17](chapter-17/index.html) supplies reduction for $`R`. Here we take $`R` to be syntactic equality, so the conversion rule can only replace a type by itself.

By the end of the chapter we will have derived a well-formed context with a dependent assumption, the type and the term of the identity function on $`\mathsf{U}_0`, and a dependent application whose result type is its own argument. We will also compute the substitution of a free variable under a binder and see which index appears there.

# One grammar for terms and types
%%%
tag := "ch16-s1"
%%%

*Definition 16.1 (Expressions).* The expressions of the core language are

$$`e ::= \#i \mid \mathsf{U}_i \mid c_k \mid \Pi\,e_1.\,e_2 \mid \lambda.\,e \mid e_1\,e_2`

where $`i` and $`k` range over natural numbers. The variable $`\#i` is a de Bruijn index, as in [Chapter 8](chapter-08/index.html): it refers to the $`i`-th enclosing binder, counting from the innermost one as $`0`. The universe $`\mathsf{U}_i` is a type whose elements are types; [Chapter 18](chapter-18/index.html) studies the levels $`i`. The constant $`c_k` is a *name*. Only $`c_0` is registered: it is a definition whose body is $`\mathsf{U}_0`, and Chapter 17 adds the rule that unfolds it.

The product $`\Pi\,A.\,B` binds one variable: in the codomain $`B`, the index $`\#0` refers to the parameter of type $`A`, and every other index is shifted by one. In named notation, $`\Pi\,A.\,B` is $`\Pi x{:}A.\,B`. The abstraction $`\lambda.\,b` also binds one variable in $`b`, but unlike the abstraction of [Chapter 12](chapter-12/index.html) it carries no type annotation. Its domain will come from the type it is checked against.

```lean
namespace Core

inductive E where
  | var (i : Nat)
  | univ (level : Nat)
  | name (key : Nat)
  | pi (dom cod : E)
  | lam (body : E)
  | app (f a : E)
  deriving DecidableEq, Repr
```

The grammar is part of the *object language*: an element of `E` is a syntax tree, and Lean's equality on `E` compares syntax trees. The judgments below are inductive propositions of the *metalanguage*, Lean, about these trees.

# Renaming and substitution
%%%
tag := "ch16-s2"
%%%

*Definition 16.2 (Renaming).* A renaming $`\rho:\mathbb N\to\mathbb N` acts on the free variables of an expression. When it passes under a binder, index $`0` refers to the new bound variable and is kept, and every other index $`i+1` is sent to $`\rho(i)+1`.

```lean
def ren (ρ : Nat → Nat) : E → E
  | .var i => .var (ρ i)
  | .univ i => .univ i
  | .name k => .name k
  | .pi A B => .pi (ren ρ A) (ren (fun | 0 => 0 | i+1 => ρ i + 1) B)
  | .lam b => .lam (ren (fun | 0 => 0 | i+1 => ρ i + 1) b)
  | .app f a => .app (ren ρ f) (ren ρ a)
```

*Definition 16.3 (Substitution).* A substitution $`\sigma:\mathbb N\to E` replaces each free variable $`\#i` by $`\sigma(i)`. Under a binder it is replaced by its *lifting*: index $`0` is kept, and the expression $`\sigma(i)` placed at index $`i+1` is shifted by one, because it now sits under one more binder. Instantiation $`B[a]` substitutes $`a` for $`\#0` and lowers every other free index by one; it is the substitution used when a binder is removed.

```lean
def lift (σ : Nat → E) : Nat → E
  | 0 => .var 0
  | i+1 => ren Nat.succ (σ i)

def sub (σ : Nat → E) : E → E
  | .var i => σ i
  | .name k => .name k
  | .univ i => .univ i
  | .pi A B => .pi (sub σ A) (sub (lift σ) B)
  | .lam b => .lam (sub (lift σ) b)
  | .app f a => .app (sub σ f) (sub σ a)

def instantiate (B a : E) := sub (fun | 0 => a | i+1 => .var i) B
```

In `sub`, the domain of a product is substituted with $`\sigma` and the codomain with `lift σ`: only the codomain lies under the binder.

*Example 16.1.* Take $`B=\Pi\,\mathsf{U}_0.\,\#1`. Inside the inner product, $`\#0` is the inner parameter, so $`\#1` refers past it to the variable that $`B[a]` replaces. For a closed argument such as $`\mathsf{U}_0` the shift has no effect, and $`B[\mathsf{U}_0]=\Pi\,\mathsf{U}_0.\,\mathsf{U}_0`. For an argument with free variables the shift matters; Exercises 16.5 and 16.6 compute two such cases.

```lean
example : instantiate (.pi (.univ 0) (.var 1)) (.univ 0) = .pi (.univ 0) (.univ 0) := rfl
```

# Contexts and dependent products
%%%
tag := "ch16-s3"
%%%

*Definition 16.4 (Contexts and lookup).* A context is a list of expressions with the most recent assumption at the head, so $`\#0` refers to the head. The type stored at position $`i` was written in the context of the assumptions older than it. To read it in the whole context we shift it by $`i+1`, one step for each assumption from position $`i` to the head. `lookup Γ i` returns the shifted type, or nothing when $`i` is out of range.

```lean
def lookup : List E → Nat → Option E
  | [], _ => none
  | A :: _, 0 => some (ren Nat.succ A)
  | _ :: Γ, i+1 => (lookup Γ i).map (ren Nat.succ)
```

For example, the list `[.var 0, .univ 0]` is the context $`X{:}\mathsf{U}_0,\ x{:}\#0` written from the head. The type $`\#0` of $`x` was written in the context $`X{:}\mathsf{U}_0`, where it denotes $`X`. In the whole context $`X` is $`\#1`, and indeed `lookup` returns $`\#1` at position $`0`.

*Definition 16.5 (Typing).* Let $`R` be a relation on expressions, and say that $`A` and $`B` are *joinable* under $`R`, written $`A\Join_R B`, if $`R\,A\,w` and $`R\,B\,w` for some expression $`w`. The judgment $`\Gamma\vdash_R t:A` is defined by the following rules.

$$`\dfrac{\mathrm{lookup}\ \Gamma\ i=A}{\Gamma\vdash_R\#i:A}\;\textsf{var}\qquad\dfrac{}{\Gamma\vdash_R\mathsf{U}_i:\mathsf{U}_{i+1}}\;\textsf{sort}\qquad\dfrac{}{\Gamma\vdash_R c_0:\mathsf{U}_1}\;\textsf{alias}`

$$`\dfrac{\Gamma\vdash_R A:\mathsf{U}_i\qquad A::\Gamma\vdash_R B:\mathsf{U}_j}{\Gamma\vdash_R\Pi\,A.\,B:\mathsf{U}_{\max(i,j)}}\;\textsf{pi}\qquad\dfrac{\Gamma\vdash_R A:\mathsf{U}_i\qquad A::\Gamma\vdash_R b:B}{\Gamma\vdash_R\lambda.\,b:\Pi\,A.\,B}\;\textsf{lam}`

$$`\dfrac{\Gamma\vdash_R f:\Pi\,A.\,B\qquad\Gamma\vdash_R a:A}{\Gamma\vdash_R f\,a:B[a]}\;\textsf{app}\qquad\dfrac{\Gamma\vdash_R t:A\qquad A\Join_R B}{\Gamma\vdash_R t:B}\;\textsf{conv}`

```lean
-- R is a path from a type to a reduct. Chapter 17 supplies its rules.
abbrev Join (R : E → E → Prop) (a b : E) := ∃ w, R a w ∧ R b w

inductive Has (R : E → E → Prop) : List E → E → E → Prop where
  | var : lookup Γ i = some A → Has R Γ (.var i) A
  | sort : Has R Γ (.univ i) (.univ (i+1))
  | alias : Has R Γ (.name 0) (.univ 1)
  | pi : Has R Γ A (.univ i) → Has R (A :: Γ) B (.univ j) →
      Has R Γ (.pi A B) (.univ (max i j))
  | lam : Has R Γ A (.univ i) → Has R (A :: Γ) b B → Has R Γ (.lam b) (.pi A B)
  | app : Has R Γ f (.pi A B) → Has R Γ a A → Has R Γ (.app f a) (instantiate B a)
  | conv : Has R Γ t A → Join R A B → Has R Γ t B
```

The rules `pi` and `lam` are the formation and introduction rules of the dependent product, and `app` is its elimination rule. In `pi` and `lam` the second premise is a judgment in the extended context $`A::\Gamma`: this is where the codomain may mention the parameter. The premise of `pi` places $`A` and $`B` in universes of any levels, so in the sense of Chapter 15 all three axes are switched on; the product lands in the larger of the two universes. In `app` the codomain $`B` is instantiated with the argument $`a`, so the result type can depend on the value of the argument.

The rule `var` has no premise about the context. Whether a context is well formed is a separate judgment.

*Definition 16.6 (Well-formed contexts).* The empty context is well formed. If $`\Gamma` is well formed and $`\Gamma\vdash_R A:\mathsf{U}_i` for some $`i`, then $`A::\Gamma` is well formed.

```lean
inductive WF (R : E → E → Prop) : List E → Prop where
  | nil : WF R []
  | cons : WF R Γ → Has R Γ A (.univ i) → WF R (A :: Γ)
```

With $`R` equal to Lean's `Eq`, $`A\Join_{=}B` holds exactly when $`A=B`, so `conv` adds nothing yet.

*Example 16.2.* $`[\,]\vdash_{=}\mathsf{U}_0:\mathsf{U}_1` and $`[\,]\vdash_{=}c_0:\mathsf{U}_1` are derived by the axioms `sort` and `alias`.

```lean
example : Has Eq [] (.univ 0) (.univ 1) := .sort
example : Has Eq [] (.name 0) (.univ 1) := .alias
```

# Exercises
%%%
tag := "ch16-s4"
number := false
%%%

Do the exercises in the Lean editor below or in a local copy of the chapter's code. Each `sorry` marks a proof to complete.

*16.1.* Show that the context $`X{:}\mathsf{U}_0,\ x{:}X` of §16.3 is well formed. Which universe derivation does each of the two extensions need?

```lean -keep
theorem sampleCtx : WF Eq [.var 0, .univ 0] := by
  sorry
```

:::disclosure
Hint

Build the context from the oldest assumption. The first extension needs $`[\,]\vdash\mathsf{U}_0:\mathsf{U}_{i}` for some $`i`. The second needs $`[\mathsf{U}_0]\vdash\#0:\mathsf{U}_{i}`; compute `lookup [.univ 0] 0`.
:::

*16.2.* Derive the type $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0` of functions from types to types. Show that its domain and its codomain both lie in $`\mathsf{U}_1`.

```lean -keep
theorem identityFamily : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := by
  sorry
```

:::disclosure
Hint

Use `pi` with two applications of `sort`. The level of the conclusion is $`\max(1,1)`.
:::

*16.3.* Derive the identity function on $`\mathsf{U}_0`.

```lean -keep
theorem identityTerm : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := by
  sorry
```

:::disclosure
Hint

Use `lam`. The body $`\#0` is typed in the extended context $`[\mathsf{U}_0]`, by looking up position $`0`.
:::

*16.4.* Let $`f:\Pi\,A.\,\#0`, a function whose result type is its argument. Show that $`f\,a:a` for every $`a:A`, for any relation $`R`.

```lean -keep
theorem dependentApp (f : Has R Γ fn (.pi A (.var 0))) (a : Has R Γ arg A) :
    Has R Γ (.app fn arg) arg := by
  sorry
```

:::disclosure
Hint

The rule `app` concludes with the type `instantiate (.var 0) arg`. Compute it.
:::

*16.5.* Substitute the free variable $`\#2` for the outer variable of $`\Pi\,\mathsf{U}_0.\,\#1`. Which index appears in the body? Prove your answer.

```lean -keep
theorem captureBoundary : instantiate (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := by
  sorry
```

:::disclosure
Hint

`lookup` shifts the free variables of a stored type to the current context; `sub` does the same when it lifts a substitution. Check which of the two recursive calls of `sub` on a product uses `lift σ`.
:::

*16.6.* If we substitute the free variable $`\#4` under a nested binder, does its index stay the same? Predict the answer, then prove it.

```lean -keep
theorem nestedIndex : instantiate (.pi (.univ 0) (.var 1)) (.var 4) = .pi (.univ 0) (.var 5) := by
  sorry
```

:::disclosure
Hint

The computation is the same as in Exercise 16.5.
:::

# Solutions and Further Reading
%%%
tag := "ch16-s5"
number := false
%%%

*16.1.* The first extension needs $`[\,]\vdash\mathsf{U}_0:\mathsf{U}_1`, by `sort`. The second needs $`[\mathsf{U}_0]\vdash\#0:\mathsf{U}_0`, by `var`: the stored type $`\mathsf{U}_0` is closed, so shifting it leaves it unchanged.

```lean
theorem sampleCtx : WF Eq [.var 0, .univ 0] :=
  .cons (.cons .nil .sort) (.var rfl)
```

*16.2.* Both premises of `pi` are instances of `sort`.

```lean
theorem identityFamily : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := .pi .sort .sort
```

*16.3.* The domain $`\mathsf{U}_0` lies in $`\mathsf{U}_1` by `sort`, and the body $`\#0` has type $`\mathsf{U}_0` in $`[\mathsf{U}_0]` by `var`.

```lean
theorem identityTerm : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := .lam .sort (.var rfl)
```

*16.4.* The rule `app` gives the type `instantiate (.var 0) arg`, and this instantiation computes to `arg`. No property of $`R` is used.

```lean
theorem dependentApp (f : Has R Γ fn (.pi A (.var 0))) (a : Has R Γ arg A) :
    Has R Γ (.app fn arg) arg := Has.app f a
```

*16.5.* The body is $`\#3`. Under the inner binder the substitution is lifted, and the lifted substitution shifts $`\#2` to $`\#3`. If $`\#2` were left unchanged, it would refer to the assumption one position closer than the original $`\#2`: the inner binder would have captured part of the context.

```lean
theorem captureBoundary : instantiate (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := rfl
```

*16.6.* No. The inner binder takes the new index $`0`, so to keep referring to the outer variable $`\#4` the codomain must contain $`\#5`.

```lean
theorem nestedIndex : instantiate (.pi (.univ 0) (.var 1)) (.var 4) = .pi (.univ 0) (.var 5) :=
  rfl
```

*Public statements of this chapter.* Later chapters rely on the definitions of this chapter and on the following statements.

```lean
example : WF Eq [.var 0,.univ 0] := sampleCtx
example (h : Has R Γ f (.pi A (.var 0))) (k : Has R Γ a A) : Has R Γ (.app f a) a := dependentApp h k
example : instantiate (.pi (.univ 0) (.var 1)) (.var 2) = .pi (.univ 0) (.var 3) := captureBoundary
example : Has Eq [] (.pi (.univ 0) (.univ 0)) (.univ 1) := identityFamily
example : Has Eq [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) := identityTerm

end Core
```

*Further reading · What is missing.* The judgment of Definition 16.5 is deliberately small. The rule `lam` does not check that the product $`\Pi\,A.\,B` is itself a type, and `conv` does not check that the new type lies in a universe. Mimram's system has a premise of this kind in its rules (§8.1.10), and proves admissible rules such as weakening and substitution (§8.1.11). We do not need them: the soundness theorem of [Chapter 20](chapter-20/index.html) returns derivations of this judgment and makes no claim about its metatheory.

*Further reading · Dependent products and logic.* When the codomain does not mention the parameter, $`\Pi\,A.\,B` is the function type $`A\to B`. Under the reading of types as propositions, a dependent product is a universal quantification, as in Nederpelt and Geuvers §5.2 and Mimram §8.1.10.

# Sources and Formalization
%%%
tag := "ch16-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, edition of 2026-12-03: §8.1.2 (p. 373) on free variables and substitution, §8.1.3 (p. 373) on contexts, §8.1.6 (p. 375) on the rules for contexts, and §8.1.10 (p. 377) on the rules for Π-types. [§8.1.2](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=373) · [§8.1.6](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375) · [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)

Rob Nederpelt and Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §5.2 (p. 105), derivation rules of $`\lambda P`. [Book DOI](https://doi.org/10.1017/CBO9781139567725) · [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

Benjamin C. Pierce, _Types and Programming Languages_ (MIT Press, 2002), §30.5 (p. 462), on going further to dependent types. [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definitions 16.1–16.3.* Formulated in this book; de Bruijn indices as in Chapter 8. Compare Mimram §8.1.1–8.1.2.
* *Definitions 16.4–16.6.* Formulated in this book. Compare Mimram §8.1.6 and §8.1.10 and Nederpelt–Geuvers §5.2.
* *Examples 16.1–16.2.* Checked in Lean.
* *Exercises 16.1–16.6.* Checked in Lean (`sampleCtx`, `identityFamily`, `identityTerm`, `dependentApp`, `captureBoundary`, `nestedIndex`).
