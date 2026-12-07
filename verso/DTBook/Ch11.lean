import DTBook.Disclosure
import DTBook.Ch10
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Type Safety: Progress and Preservation" =>
%%%
tag := "ch11"
file := "chapter-11"
%%%

Chapter 7 defined one-step reduction for boolean conditionals and proved it deterministic. Chapters 8–10 added functions, a typing judgment and the substitution lemma for β-reduction. What is still missing is the reduction relation of the whole language and the connection between the two judgments: what does a type promise about running a term?

Without types, the answer is nothing. The term $`\mathsf{true}\ \mathsf{false}` is not a value, yet no rule can reduce it, because the operator of the application is not a function. The term $`\mathsf{if}\ (\lambda{:}\mathsf{bool}.\,\#0)\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{false}` is stuck for the same reason in the condition position. Such a *stuck* term is the formal counterpart of a run-time type error. Neither term has a type. The claim of this chapter is that this is no accident: a closed term with a type never reaches a stuck term, however many steps it takes.

The claim is proved in two parts, following TAPL. *Progress* says that a closed well-typed term is a value or can take a step. *Preservation* says that a step keeps the type. Preservation for β-reduction is exactly Corollary 10.6. Combining the two along a path of steps gives *type safety*.

By the end of this chapter we will have defined values, the value-first one-step reduction of the simply typed lambda calculus with booleans, and paths of steps in Lean, and proved progress by induction on the typing derivation, preservation by induction on the derivation of the step, and safety by induction on the path. Safety does not say that evaluation ends. That is the subject of Chapter 13.

# Values and one-step reduction
%%%
tag := "ch11-s1"
%%%

*Definition 11.1 (Values).* The *values* are the boolean literals and the abstractions: $`v ::= \mathsf{true}\mid\mathsf{false}\mid\lambda{:}A.\,t`.

An abstraction is a value whatever its body contains. Its body is not reduced until the function is applied.

*Definition 11.2 (One-step reduction).* The relation $`t\longrightarrow t'` is the least relation closed under the three rules of Definition 7.2, now for the terms of Chapter 8, and the following three rules.

$$`\frac{t_1\longrightarrow t_1'}{t_1\,t_2\longrightarrow t_1'\,t_2}\ \textsf{E-App1}\qquad\frac{v_1\ \text{value}\quad t_2\longrightarrow t_2'}{v_1\,t_2\longrightarrow v_1\,t_2'}\ \textsf{E-App2}`

$$`\frac{v_2\ \text{value}}{(\lambda{:}A.\,t_{12})\,v_2\longrightarrow t_{12}[\sigma_{v_2}]}\ \textsf{E-AppAbs}`

The rules fix an order. In an application, the function position steps first (E-App1). Once it is a value, the argument steps (E-App2). Once both are values and the function is an abstraction, β-reduction substitutes the argument into the body (E-AppAbs), with the substitution $`\sigma_{v_2}` of Definition 8.7. This order is *call by value*. The premise "$`v_2` value" of E-AppAbs is a judgment about the argument, not a step.

In Lean, `Value` and `Step` are inductive predicates. The constructors of `Step` are named `ifTrue`, `ifFalse`, `ifCond` as in Chapter 7, and `fn`, `arg` and `beta` for E-App1, E-App2 and E-AppAbs.

```lean
namespace STLC

inductive Value : Tm → Prop where
  | lit : Value (.lit b)
  | lam : Value (.lam A b)

inductive Step : Tm → Tm → Prop where
  | ifTrue : Step (.ite (.lit true) t e) t
  | ifFalse : Step (.ite (.lit false) t e) e
  | ifCond : Step c c' → Step (.ite c t e) (.ite c' t e)
  | fn : Step f f' → Step (.app f a) (.app f' a)
  | arg : Value f → Step a a' → Step (.app f a) (.app f a')
  | beta : Value a →
      Step (.app (.lam A b) a) (subst (plug a) b)
```

*Definition 11.3 (Paths).* The relation $`t\longrightarrow^* t'` is the reflexive and transitive closure of one-step reduction: $`t\longrightarrow^* t`, and if $`t\longrightarrow u` and $`u\longrightarrow^* v`, then $`t\longrightarrow^* v`. A derivation of $`t\longrightarrow^* v` is a finite path of steps from $`t` to $`v`.

```lean
inductive Steps : Tm → Tm → Prop where
  | refl : Steps t t
  | next : Step t u → Steps u v → Steps t v
```

*Example 11.1.* $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}\longrightarrow\mathsf{true}` by E-AppAbs. The argument $`\mathsf{true}` is a value, and substituting it for $`\#0` in the body gives $`\mathsf{true}`. The result has type $`\mathsf{bool}` by T-Lit, like the application.

*Example 11.2.* The open term $`\#0` is not a value, and no rule reduces a variable. So $`\#0` is stuck. It has a type in the context $`[\mathsf{bool}]`, which shows that progress must be restricted to closed terms, typed in the empty context.

# Progress
%%%
tag := "ch11-s2"
%%%

The proof of progress needs to know what a value of a given type looks like. This is read off the typing rules.

*Lemma 11.1 (Canonical forms).* Let $`v` be a value with $`\Gamma\vdash v:A`. If $`A=\mathsf{bool}`, then $`v` is a literal. If $`A` is an arrow type, then $`v` is an abstraction.

*Proof.* A value is a literal or an abstraction. A literal can only be typed by T-Lit, whose type is $`\mathsf{bool}`. An abstraction can only be typed by T-Abs, whose type is an arrow. $`\square`

*Theorem 11.2 (Progress).* If $`[]\vdash t:A`, then $`t` is a value or there is a $`t'` with $`t\longrightarrow t'`.

*Proof.* By induction on the derivation of $`[]\vdash t:A`. Every premise of every rule except T-Abs has the same context as the conclusion, so the induction hypotheses for those premises are again about the empty context.

*Case T-Var.* The side condition requires an entry in the empty context, so this case cannot occur.

*Cases T-Lit and T-Abs.* The term is a value.

*Case T-If.* By the induction hypothesis the condition $`t_1` is a value or steps. If it steps, E-If gives a step of the conditional. If it is a value, it has type $`\mathsf{bool}`, so by Lemma 11.1 it is $`\mathsf{true}` or $`\mathsf{false}`, and E-IfTrue or E-IfFalse applies.

*Case T-App.* By the induction hypothesis for the function $`t_1`, it steps or is a value. If it steps, E-App1 applies. If it is a value, use the induction hypothesis for the argument $`t_2`. If $`t_2` steps, E-App2 applies, with the value $`t_1`. If $`t_2` is also a value, then $`t_1` is a value of an arrow type, hence an abstraction by Lemma 11.1, and E-AppAbs applies. $`\square`

In Lean, `induction` on a derivation of `HasType [] e A` cannot keep the context fixed at `[]`, because the context is an index of the family. The exercise therefore states progress for an arbitrary `Γ` together with the hypothesis `Γ = []`. In the case T-Var this hypothesis makes the lookup fail.

# Preservation and safety
%%%
tag := "ch11-s3"
%%%

*Theorem 11.3 (Preservation).* If $`t\longrightarrow t'` and $`\Gamma\vdash t:A`, then $`\Gamma\vdash t':A`.

*Proof.* By induction on the derivation of $`t\longrightarrow t'`, for all $`\Gamma` and $`A`. In each case, invert the typing derivation of $`t`.

*Cases E-IfTrue and E-IfFalse.* Inverting T-If gives derivations of both branches at the type $`A`, and the result is one of them.

*Case E-If.* Inverting T-If gives $`\Gamma\vdash t_1:\mathsf{bool}` and the branches at type $`A`. The induction hypothesis for the premise $`t_1\longrightarrow t_1'` gives $`\Gamma\vdash t_1':\mathsf{bool}`, and T-If rebuilds the derivation.

*Cases E-App1 and E-App2.* Inverting T-App (Lemma 9.2) gives derivations for the function and the argument. The induction hypothesis applies to the part that steps, and T-App rebuilds the derivation.

*Case E-AppAbs.* Inverting T-App gives $`\Gamma\vdash\lambda{:}B.\,t_{12}:B'\to A` and $`\Gamma\vdash v_2:B'`. Inverting T-Abs in the first derivation gives $`B'=B` and $`B::\Gamma\vdash t_{12}:A`. Corollary 10.6 gives $`\Gamma\vdash t_{12}[\sigma_{v_2}]:A`. $`\square`

Unlike progress, preservation holds in every context. The induction is on the step, not on the typing derivation, because the step determines which inversion is needed.

*Corollary 11.4 (Preservation along paths).* If $`t\longrightarrow^* v` and $`\Gamma\vdash t:A`, then $`\Gamma\vdash v:A`.

*Proof.* By induction on the path. The empty path keeps the derivation. For a path $`t\longrightarrow u\longrightarrow^* v`, Theorem 11.3 gives $`\Gamma\vdash u:A`, and the induction hypothesis for the rest of the path gives $`\Gamma\vdash v:A`. $`\square`

*Theorem 11.5 (Type safety).* If $`[]\vdash t:A` and $`t\longrightarrow^* v`, then $`v` is a value or there is a $`v'` with $`v\longrightarrow v'`.

*Proof.* Corollary 11.4 gives $`[]\vdash v:A`, and Theorem 11.2 applies to $`v`. $`\square`

Safety speaks about the end of an arbitrary finite path. It says that no reachable term is stuck. It does not say how many steps remain, nor that a value is ever reached.

# Exercises
%%%
tag := "ch11-s4"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a proof and keep the declaration header as it is.

*11.1.* Prove Theorem 11.2 in the generalized form described at the end of §11.2. In the application case, use `fn` if the function steps, and examine the argument if the function is a value.

```lean -keep
theorem progressAux (t : HasType Γ e A) (closed : Γ = []) :
    Value e ∨ ∃ u, Step e u := by
  sorry
```

:::disclosure
Hint

The constructor `Value.lam` has no premise about the body. In the conditional and application cases, decompose the evidence that a subterm is a value together with the typing derivation of the same subterm. This is Lemma 11.1.
:::

*11.2.* Prove Theorem 11.3. In the β case, invert the derivations for the application and for the abstraction.

```lean -keep
theorem preservation (s : Step e u) (t : HasType Γ e A) :
    HasType Γ u A := by
  sorry
```

*11.3.* Prove Corollary 11.4 by induction on `Steps`.

```lean -keep
theorem reachableType (ss : Steps e v) (h : HasType Γ e A) :
    HasType Γ v A := by
  sorry
```

*11.4.* Prove Theorem 11.5 by applying progress to the end of the path. Exercise 11.1 gives progress as `progressAux`, and `rfl` discharges its hypothesis `closed : [] = []`.

```lean -keep
theorem safe (ss : Steps e v) (h : HasType [] e A) :
    Value v ∨ ∃ u, Step v u := by
  sorry
```

*11.5.* After the identity function is applied to $`\mathsf{true}`, which derivation does the remaining term inherit? Prove it with `preservation` and the step of Example 11.1.

```lean -keep
theorem betaBool
    (h : HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool) :
    HasType [] (.lit true) .bool := by
  sorry
```

*11.6.* If a conditional remains inside the body of an abstraction, has evaluation finished?

# Solutions and Further Reading
%%%
tag := "ch11-s5"
number := false
%%%

*11.1.* The induction is on the typing derivation. In the variable case the hypothesis `closed` turns the lookup into a lookup in the empty context, which fails. In the conditional and application cases, a value whose type is `.bool` or an arrow is decomposed, and the impossible combinations are closed by inverting the typing derivation.

```lean
theorem progressAux (t : HasType Γ e A) (closed : Γ = []) :
    Value e ∨ ∃ u, Step e u := by
  induction t with
  | var look => subst_vars; simp at look
  | lit => exact .inl .lit
  | lam => exact .inl .lam
  | ite hc _ _ ic _ _ =>
    rcases ic closed with v | ⟨_, s⟩
    · cases v with
      | lit =>
        rename_i b
        cases b with
        | false => exact .inr ⟨_, .ifFalse⟩
        | true => exact .inr ⟨_, .ifTrue⟩
      | lam => cases hc
    · exact .inr ⟨_, .ifCond s⟩
  | app hf _ ih ik =>
    rcases ih closed with vf | ⟨_, s⟩
    · rcases ik closed with va | ⟨_, s⟩
      · cases vf with
        | lam => exact .inr ⟨_, .beta va⟩
        | lit => cases hf
      · exact .inr ⟨_, .arg vf s⟩
    · exact .inr ⟨_, .fn s⟩
```

Progress itself is the case `Γ = []`.

```lean
theorem progress (t : HasType [] e A) :
    Value e ∨ ∃ u, Step e u :=
  progressAux t rfl
```

*11.2.* The induction is on the step, generalizing the context and the type. Each case inverts the typing derivation of the source term. The β case inverts twice and then uses `betaType` from Chapter 10.

```lean
theorem preservation (s : Step e u) (t : HasType Γ e A) :
    HasType Γ u A := by
  induction s generalizing Γ A with
  | ifTrue => cases t with | ite _ y _ => exact y
  | ifFalse => cases t with | ite _ _ n => exact n
  | ifCond _ ih =>
    cases t with | ite c y n => exact .ite (ih c) y n
  | fn _ ih => cases t with | app f a => exact .app (ih f) a
  | arg _ _ ih =>
    cases t with | app f a => exact .app f (ih a)
  | beta =>
    cases t with
    | app f a =>
      cases f with | lam body => exact betaType body a
```

*11.3.* The empty path keeps the derivation. A path that starts with a step first applies preservation.

```lean
theorem reachableType (ss : Steps e v) (h : HasType Γ e A) :
    HasType Γ v A := by
  induction ss with
  | refl => exact h
  | next s _ ih => exact ih (preservation s h)
```

*11.4.* The end of the path has the type of its start, and progress applies to it in the form of Exercise 11.1, with `rfl` as the proof that the context is empty.

```lean
theorem safe (ss : Steps e v) (h : HasType [] e A) :
    Value v ∨ ∃ u, Step v u :=
  progressAux (reachableType ss h) rfl
```

*11.5.* The argument is a value, so the β step applies, and the body's index $`0` is replaced by $`\mathsf{true}`. `preservation` takes this step and the typing derivation of the starting term.

```lean
theorem betaBool
    (h : HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool) :
    HasType [] (.lit true) .bool :=
  preservation (.beta .lit) h
```

The literal also has its type directly by T-Lit, so the statement can be proved without the step. Preservation matters because it gives the type of the result without computing that result.

```lean
example
    (h : HasType [] (.app (.lam .bool (.var 0)) (.lit true))
      .bool) :
    HasType [] (.lit true) .bool := by
  exact HasType.lit
```

*11.6.* Yes. Under this value-first strategy an abstraction is itself a value, whatever its body contains. The body is exposed only when the function is applied, and then the conditional is reduced as part of the result of β-reduction.

The main results, with the computation of Example 11.1 and the stuck open term of Example 11.2:

```lean
example (h : HasType [] e A) : Value e ∨ ∃ u, Step e u :=
  progress h

example (s : Step e u) (h : HasType Γ e A) :
    HasType Γ u A :=
  preservation s h

example (s : Steps e v) (h : HasType [] e A) :
    Value v ∨ ∃ u, Step v u :=
  safe s h

example :
    Step (.app (.lam .bool (.var 0)) (.lit true)) (.lit true) :=
  .beta .lit

example : ¬ (Value (.var 0) ∨ ∃ u, Step (.var 0) u) := by
  rintro (v | ⟨u, s⟩)
  · cases v
  · cases s

end STLC
```

*Further reading · Safety in two languages.* Mimram §1.4.3 states subject reduction and progress for a small language of integers and booleans, which extends the boolean conditionals of Chapter 7 with integers, addition and comparison, and §4.1.8 proves subject reduction for the simply typed lambda calculus with full β-reduction, where a step may happen anywhere in a term. TAPL §8.3 introduces the slogan "safety = progress + preservation" for typed arithmetic expressions, and §9.3 proves both theorems for the simply typed lambda calculus with call by value. Our proof of progress follows TAPL. Our proof of preservation is by induction on the step rather than on the typing derivation. Both orders work, and ours avoids a separate inversion lemma for each term former.

*Further reading · What safety does not say.* Safety leaves open whether evaluation ends. In this language it always does: every closed well-typed term reaches a value. The proof requires a stronger induction hypothesis than the typing derivation provides, and Chapter 13 supplies it.

# Sources and Formalization
%%%
tag := "ch11-s6"
number := false
%%%

The values and evaluation rules are those of TAPL §9.3 extended with the boolean rules of TAPL §3.5, with substitution written with de Bruijn indices as in Chapter 8. The safety theorems follow TAPL §§8.3 and 9.3 and Mimram, *Program = Proof* (edition of 2026-12-03), §§1.4.3 and 4.1.8. [Mimram, §1.4.3, p. 34](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=34) · [Mimram, §4.1.8, p. 183](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=183) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definitions 11.1–11.3.* TAPL §§3.5 and 9.3, with call by value. Checked in Lean.
* *Examples 11.1 and 11.2.* Formulated in this book. Checked in Lean.
* *Lemma 11.1.* TAPL §9.3, canonical forms. Checked in Lean, inside Exercise 11.1.
* *Theorem 11.2.* TAPL §9.3, progress; Mimram Theorem 1.4.3.3. Checked in Lean (Exercise 11.1).
* *Theorem 11.3.* TAPL §9.3, preservation; Mimram Theorem 4.1.8.3, subject reduction. Checked in Lean (Exercises 11.2 and 11.5).
* *Corollary 11.4 and Theorem 11.5.* TAPL §8.3; Mimram Theorem 1.4.3.4. Checked in Lean (Exercises 11.3 and 11.4).
