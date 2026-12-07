import DTBook.Disclosure
import DTBook.Ch08
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "System F: Abstraction over Types" =>
%%%
tag := "ch14"
file := "chapter-14"
%%%

In the simply typed lambda calculus of Chapters 8–13 every abstraction names the type of its parameter. The identity function on booleans is $`\lambda{:}\mathsf{bool}.\,\#0`, of type $`\mathsf{bool}\to\mathsf{bool}`. The identity function on boolean functions is a different term, $`\lambda{:}\mathsf{bool}\to\mathsf{bool}.\,\#0`, of type $`(\mathsf{bool}\to\mathsf{bool})\to(\mathsf{bool}\to\mathsf{bool})`. The two bodies are the same, yet the language cannot express the one function that both are instances of. Each type needs its own copy.

System F, the polymorphic lambda calculus of Girard and Reynolds, adds abstraction over types. The term $`\Lambda\alpha.\,\lambda x{:}\alpha.\,x` takes a type $`\alpha` and returns the identity function on $`\alpha`. Its type is the *universal type* $`\forall\alpha.\,\alpha\to\alpha`. A *type application* $`t\,[A]` supplies a type, and the result has the type obtained by substituting $`A` for $`\alpha`. So $`(\Lambda\alpha.\,\lambda x{:}\alpha.\,x)\,[\mathsf{bool}]` has type $`\mathsf{bool}\to\mathsf{bool}`.

Types now contain variables and binders of their own. With de Bruijn indices there are two independent kinds of index: type variables, bound by $`\forall` and $`\Lambda`, and term variables, bound by $`\lambda`. A typing judgment must record which type variables are in scope, and a type argument must not mention a type variable that is not. Both the renaming and substitution of Chapter 8 return, this time on types.

By the end of this chapter we will have defined the types, terms and typing rules of System F with booleans in Lean, derived the type $`\forall\alpha.\,\alpha\to\alpha` for the polymorphic identity function, instantiated it at $`\mathsf{bool}` and at $`\mathsf{bool}\to\mathsf{bool}`, and proved that a type argument with an unbound type variable is rejected.

# Types with variables
%%%
tag := "ch14-s1"
%%%

*Definition 14.1 (Types).* The types of System F are given by the grammar

$$`A,B ::= \#i \mid \mathsf{bool} \mid A\to B \mid \forall.\,A,`

where $`\#i` is a type variable with de Bruijn index $`i`. The type $`\forall.\,A` binds one type variable in $`A`. In named notation, $`\forall\alpha.\,\alpha\to\alpha` is written $`\forall.\,\#0\to\#0`.

Type variables are renamed and substituted exactly as term variables were in Chapter 8. Renaming under $`\forall` uses the lifting $`{\Uparrow}\rho` of Definition 8.3, and the Lean code reuses `STLC.liftRen` from Chapter 8. Substitution under $`\forall` keeps index $`0` and shifts the substituted types.

*Definition 14.2 (Instantiation).* For types $`A` and $`B`, the type $`\mathrm{inst}(A,B)` is $`B` with $`A` substituted for type variable $`0` and every other free type variable moved down by one. It is the substitution $`\sigma_A` of Definition 8.7, now on types.

For example, $`\mathrm{inst}(\mathsf{bool},\#0\to\#0)=\mathsf{bool}\to\mathsf{bool}`. When $`\forall.\,B` is the type of a polymorphic term, $`\mathrm{inst}(A,B)` is the type of its application to $`A`.

*Definition 14.3 (Well-scoped types).* A type $`A` is *well scoped* at depth $`n`, written $`\mathrm{Scoped}_n(A)`, if every free type variable of $`A` has an index less than $`n`. Under $`\forall` the depth increases by one:

$$`\mathrm{Scoped}_n(\#i)\iff i<n,\qquad\mathrm{Scoped}_n(\forall.\,A)\iff\mathrm{Scoped}_{n+1}(A),`

and $`\mathsf{bool}` is well scoped, and an arrow is well scoped when both sides are.

The depth $`n` counts the type variables in scope. A type written in a context with $`n` enclosing type abstractions may mention the type variables $`\#0,\dots,\#(n-1)`, and no others. This is the well-formedness condition on types: a well-scoped type is a *well-formed type* in that context.

```lean
namespace SystemF

inductive Ty where
  | var (i : Nat)
  | bool
  | arr (a b : Ty)
  | all (body : Ty)
  deriving DecidableEq, Repr

def rename (ρ : Nat → Nat) : Ty → Ty
  | .var i => .var (ρ i)
  | .bool => .bool
  | .arr a b => .arr (rename ρ a) (rename ρ b)
  | .all b => .all (rename (STLC.liftRen ρ) b)

def subst (σ : Nat → Ty) : Ty → Ty
  | .var i => σ i
  | .bool => .bool
  | .arr a b => .arr (subst σ a) (subst σ b)
  | .all b =>
    .all (subst (fun | 0 => .var 0
                     | i+1 => rename Nat.succ (σ i)) b)

def inst (a b : Ty) := subst (fun | 0 => a | i+1 => .var i) b

def Scoped (n : Nat) : Ty → Prop
  | .var i => i < n
  | .bool => True
  | .arr a b => Scoped n a ∧ Scoped n b
  | .all b => Scoped (n+1) b
```

# Terms and typing
%%%
tag := "ch14-s2"
%%%

*Definition 14.4 (Terms).* The terms of System F with booleans are given by the grammar

$$`t ::= \#i \mid \mathsf{true} \mid \mathsf{false} \mid \lambda{:}A.\,t \mid t_1\,t_2 \mid \Lambda.\,t \mid t\,[A].`

The *type abstraction* $`\Lambda.\,t` binds one type variable in $`t`, and the *type application* $`t\,[A]` supplies a type argument. The index of a term variable $`\#i` counts only the $`\lambda`-binders between the occurrence and its binder. The index of a type variable inside a type counts only the $`\Lambda`- and $`\forall`-binders. The two kinds of index do not interfere. The conditional is omitted in this chapter.

*Definition 14.5 (Typing).* The judgment $`n;\Gamma\vdash t:A` says that in a scope of $`n` type variables and a context $`\Gamma` of term variables, $`t` has type $`A`. Write $`\Gamma{\uparrow}` for the context obtained by shifting every type in $`\Gamma`. The rules are those of Chapter 9 for variables, literals and applications, with $`n` unchanged, together with

$$`\frac{\mathrm{Scoped}_n(A)\quad n;A::\Gamma\vdash t:B}{n;\Gamma\vdash\lambda{:}A.\,t:A\to B}\ \textsf{T-Abs}\qquad\frac{n+1;\Gamma{\uparrow}\vdash t:B}{n;\Gamma\vdash\Lambda.\,t:\forall.\,B}\ \textsf{T-TAbs}`

$$`\frac{n;\Gamma\vdash t:\forall.\,B\quad\mathrm{Scoped}_n(A)}{n;\Gamma\vdash t\,[A]:\mathrm{inst}(A,B)}\ \textsf{T-TApp}`

The rules T-TAbs and T-TApp are the introduction and elimination rules of the universal type. T-TAbs enters the scope of a new type variable. The new variable gets index $`0`, so every type already in $`\Gamma`, which referred to the outer type variables, must be shifted by one. This is the type-level counterpart of weakening in Chapter 10. T-TApp and T-Abs both check that the type they introduce is well scoped at the current depth.

```lean
inductive Tm where
  | var (i : Nat)
  | lit (b : Bool)
  | lam (a : Ty) (b : Tm)
  | app (f x : Tm)
  | tabs (b : Tm)
  | tapp (f : Tm) (a : Ty)

inductive Has : Nat → List Ty → Tm → Ty → Prop where
  | var : Γ[i]? = some A → Has n Γ (.var i) A
  | lit : Has n Γ (.lit b) .bool
  | lam : Scoped n A → Has n (A::Γ) b B →
      Has n Γ (.lam A b) (.arr A B)
  | app : Has n Γ f (.arr A B) → Has n Γ x A →
      Has n Γ (.app f x) B
  | tabs : Has (n+1) (Γ.map (rename Nat.succ)) b B →
      Has n Γ (.tabs b) (.all B)
  | tapp : Has n Γ f (.all B) → Scoped n A →
      Has n Γ (.tapp f A) (inst A B)
```

# The polymorphic identity function
%%%
tag := "ch14-s3"
%%%

*Example 14.1 (Polymorphic identity).* In named notation the polymorphic identity function is $`\Lambda\alpha.\,\lambda x{:}\alpha.\,x`. In de Bruijn notation it is $`\Lambda.\,\lambda{:}\#0.\,\#0`. The index $`0` occurs twice and means two different things. In the annotation $`\#0` is a type variable and refers to $`\alpha`, the nearest $`\Lambda`. In the body $`\#0` is a term variable and refers to $`x`, the nearest $`\lambda`.

```lean
def polyId := Tm.tabs (.lam (.var 0) (.var 0))
```

Its derivation in the empty scope and the empty context reads as follows. T-TAbs moves to depth $`1`; shifting the empty context changes nothing. T-Abs needs $`\mathrm{Scoped}_1(\#0)`, that is $`0<1`, and checks the body in the context $`[\#0]`. T-Var looks up index $`0` there and finds $`\#0`:

$$`\frac{\dfrac{0<1\qquad\dfrac{[\#0](0)=\#0}{1;[\#0]\vdash\#0:\#0}\ \textsf{T-Var}}{1;[]\vdash\lambda{:}\#0.\,\#0:\#0\to\#0}\ \textsf{T-Abs}}{0;[]\vdash\Lambda.\,\lambda{:}\#0.\,\#0:\forall.\,\#0\to\#0}\ \textsf{T-TAbs}`

*Example 14.2 (Specialization).* Applying the polymorphic identity to $`\mathsf{bool}` gives $`0;[]\vdash(\Lambda.\,\lambda{:}\#0.\,\#0)\,[\mathsf{bool}]:\mathsf{bool}\to\mathsf{bool}`. The rule T-TApp needs the derivation of Example 14.1 and $`\mathrm{Scoped}_0(\mathsf{bool})`, which holds trivially. Its conclusion type is $`\mathrm{inst}(\mathsf{bool},\#0\to\#0)`, which replaces both sides of the arrow by $`\mathsf{bool}`.

*Proposition 14.1 (Unbound type argument).* For no type $`T` is there a derivation of $`0;[]\vdash(\Lambda.\,\lambda{:}\#0.\,\#0)\,[\#0]:T`.

*Proof.* The term is a type application, so the last rule is T-TApp. Its second premise is $`\mathrm{Scoped}_0(\#0)`, which says $`0<0`. This is false. $`\square`

The argument $`\#0` is a well-formed piece of syntax, a type variable, but at depth $`0` no type variable is in scope. The scopes of type variables and of term variables are checked separately. Adding entries to the term context would not help, because a term variable does not bring a type variable into scope.

# Exercises
%%%
tag := "ch14-s4"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a proof and keep the declaration header as it is.

*14.1.* Give the derivation of Example 14.1. The constructor `tabs` raises the depth of the type scope by one. Prove the premise `Scoped` of `lam` and the lookup of `var` separately.

```lean -keep
theorem universal :
    Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) := by
  sorry
```

:::disclosure
Hint

Compare how the context changes in `lam`, which adds a term variable, and in `tabs`, which adds a type variable.
:::

*14.2.* Give the derivation of Example 14.2 by filling in the two premises of `tapp`.

```lean -keep
theorem specialized :
    Has 0 [] (.tapp polyId .bool) (.arr .bool .bool) := by
  sorry
```

*14.3.* Prove Proposition 14.1. Compute which arithmetic statement the premise `Scoped` becomes for $`\#0` at depth $`0`.

```lean -keep
theorem unbound {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T := by
  sorry
```

*14.4.* Instantiate the polymorphic identity at $`\mathsf{bool}\to\mathsf{bool}` instead of $`\mathsf{bool}`. What are the domain and the codomain of the resulting function? Prove the typing judgment.

```lean -keep
theorem arrowSpecialization :
    Has 0 [] (.tapp polyId (.arr .bool .bool))
      (.arr (.arr .bool .bool) (.arr .bool .bool)) := by
  sorry
```

*14.5.* Try to put the literal $`\mathsf{true}` in the type argument position. Does it fail when the syntax is built with `Tm.tapp`, or when the derivation is built with `Has.tapp`?

:::disclosure
Hint

The second field of `Tm.tapp` has type `Ty`.
:::

# Solutions and Further Reading
%%%
tag := "ch14-s5"
number := false
%%%

*14.1.* The derivation is T-TAbs over T-Abs over T-Var. The premise `Scoped 1 (.var 0)` unfolds to `0 < 1`, which `decide` proves. The lookup holds by computation.

```lean
theorem universal :
    Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) :=
  .tabs (.lam (by change 0 < 1; decide) (.var rfl))
```

*14.2.* The first premise is Exercise 14.1. The second is `Scoped 0 .bool`, which is `True`. Lean computes `inst .bool (.arr (.var 0) (.var 0))` to `.arr .bool .bool` when it checks the conclusion.

```lean
theorem specialized :
    Has 0 [] (.tapp polyId .bool) (.arr .bool .bool) :=
  Has.tapp universal trivial
```

*14.3.* Inversion leaves only `tapp`, and its premise `Scoped 0 (.var 0)` is `0 < 0`.

```lean
theorem unbound {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T := by
  intro h
  cases h with
  | tapp _ scope => exact Nat.not_lt_zero _ scope
```

*14.4.* The domain and the codomain are both $`\mathsf{bool}\to\mathsf{bool}`. The same arrow type is substituted for both occurrences of the type variable in the body of the universal type. Both occurrences of $`\mathsf{bool}` in the type argument are well scoped even at depth $`0`, so the premise `Scoped` is a pair of trivial facts.

```lean
theorem arrowSpecialization :
    Has 0 [] (.tapp polyId (.arr .bool .bool))
      (.arr (.arr .bool .bool) (.arr .bool .bool)) :=
  Has.tapp universal ⟨trivial, trivial⟩
```

The same proof written with named constructors:

```lean
example :
    Has 0 [] (.tapp polyId (.arr .bool .bool))
      (.arr (.arr .bool .bool) (.arr .bool .bool)) := by
  exact Has.tapp universal (And.intro True.intro True.intro)
```

*14.5.* It fails at the syntax. The literal $`\mathsf{true}` is a `Tm`, so it does not fit the second argument of `Tm.tapp`, which requires a `Ty`. Lean rejects the construction of the term before any premise of `Has.tapp` is checked. A wrong type argument that the type grammar can express, such as `Ty.var 0`, is rejected at depth $`0` by the typing rule, as in Exercise 14.3. The next chapter treats terms that depend on types as one of three independent axes.

The three main facts of the chapter:

```lean
example : Has 0 [] polyId (.all (.arr (.var 0) (.var 0))) :=
  universal

example : Has 0 [] (.tapp polyId .bool) (.arr .bool .bool) :=
  specialized

example {T} : ¬ Has 0 [] (.tapp polyId (.var 0)) T :=
  unbound

end SystemF
```

*Further reading · System F.* TAPL chapter 23 presents System F with named variables, and §23.3 gives its typing rules, including T-TAbs and T-TApp. Nederpelt and Geuvers chapter 3 present the same system as $`\lambda 2`, the second-order typed lambda calculus, in §§3.1–3.5, with the polymorphic identity function as their first example. Mimram Example 8.1.10.1 types the polymorphic identity function in a dependent type theory, where the type argument is an ordinary argument of type $`\mathsf{Type}`, and its type is the dependent product $`\Pi(A:\mathsf{Type}).\,\Pi(x:A).\,A`. Chapters 15 and 16 take this route.

*Further reading · Normalization and impredicativity.* System F is also normalizing, but the logical relation of Chapter 13 does not extend directly. The relation is defined by recursion on types, and the clause for $`\forall.\,B` would have to refer to $`\mathrm{inst}(A,B)` for every type $`A`, including types larger than $`\forall.\,B` itself. A quantifier that ranges over a collection containing the type being defined is called *impredicative*. Girard's proof replaces the type-indexed predicates by reducibility candidates. TAPL chapter 23 discusses the result, and Mimram §4.2 develops reducibility candidates for the simply typed case.

# Sources and Formalization
%%%
tag := "ch14-s6"
number := false
%%%

The types, terms and typing rules are those of System F in TAPL §23.3 and of $`\lambda 2` in Nederpelt–Geuvers §§3.1–3.5, restricted to booleans and written with de Bruijn indices and an explicit depth for the type scope. [Mimram, §8.1.10, p. 377](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) · [Mimram, Example 8.1.10.1, p. 378](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=378) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) · [Nederpelt–Geuvers, contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *Definitions 14.1–14.5.* TAPL §23.3; Nederpelt–Geuvers §§3.1–3.5. The depth and the condition $`\mathrm{Scoped}` are formulated in this book for de Bruijn indices. Checked in Lean.
* *Examples 14.1 and 14.2.* TAPL §23.3 and Nederpelt–Geuvers §3.1, the polymorphic identity; compare Mimram Example 8.1.10.1. Checked in Lean (Exercises 14.1, 14.2 and 14.4).
* *Proposition 14.1.* Formulated in this book. Checked in Lean (Exercise 14.3).
