import DTBook.Disclosure
import DTBook.Ch09
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Type Inference for Annotated Terms" =>
%%%
tag := "ch12"
file := "chapter-12"
%%%

In Chapter 9 we built typing derivations by hand. For $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}` we chose T-App, supplied the argument type $`\mathsf{bool}` ourselves, and checked each premise. Chapter 11 showed what a derivation is worth: a closed term with a type never gets stuck. Before running a program we therefore want to know whether it has a type, and we want a procedure that finds out, not a person who searches for a derivation.

The typing judgment is a relation, and a relation does not compute. At each step of building a derivation a choice seems to be needed. Which rule ends the derivation? Which type $`A` should the premises of T-App use, when $`A` does not occur in the conclusion? For the annotated terms of Chapter 8 the choices are forced. The shape of the term determines the last rule, as in the inversion lemmas of §9.3, and the annotation on each abstraction supplies the type of its parameter. The type of every subterm can then be computed from the types of its immediate subterms.

This chapter defines that computation as a Lean function `infer` from a context and a term to an optional type, and proves that it agrees with the typing judgment. The agreement has two directions. *Soundness* says that when the function returns a type, there is a derivation of that type. *Completeness* says that when there is a derivation, the function returns its type.

By the end of the chapter we will have proved $`\mathrm{infer}(\Gamma,t)=A` if and only if $`\Gamma\vdash t:A`, completeness by induction on the typing derivation and soundness by structural induction on the term. As a consequence, a term has at most one type in a given context, and the typability of a term is decided by running a function.

# An inference function
%%%
tag := "ch12-s1"
%%%

*Definition 12.1 (Type inference).* The partial function $`\mathrm{infer}(\Gamma,t)` is defined by structural recursion on $`t`. It either returns a type or fails.

$$`\begin{aligned}
\mathrm{infer}(\Gamma,\#i)&=\Gamma(i)\ \text{if this entry exists}\\
\mathrm{infer}(\Gamma,b)&=\mathsf{bool}\\
\mathrm{infer}(\Gamma,\lambda{:}A.\,t)&=A\to B\ \text{if}\ \mathrm{infer}(A::\Gamma,t)=B\\
\mathrm{infer}(\Gamma,t_1\,t_2)&=B\ \text{if}\ \mathrm{infer}(\Gamma,t_1)=A\to B\ \text{and}\ \mathrm{infer}(\Gamma,t_2)=A\\
\mathrm{infer}(\Gamma,\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3)&=A\ \text{if}\ \mathrm{infer}(\Gamma,t_1)=\mathsf{bool},\ \mathrm{infer}(\Gamma,t_2)=A\ \text{and}\ \mathrm{infer}(\Gamma,t_3)=A
\end{aligned}`

In every other situation the function fails. In Lean the result type is `Option Ty`. Success is `some A` and failure is `none`.

The Lean definition is Exercise 12.1. Like the definitions of Chapters 8–10, it lives in the namespace `STLC`.

```lean
namespace STLC
```

Each equation reads a typing rule from the conclusion to the premises. The abstraction case puts the annotation at the front of the context, as T-Abs does. The application case takes the domain $`A` from the inferred type of the function and compares it with the inferred type of the argument. This is where the hidden type of T-App is found. The conditional case compares the types of both branches.

*Example 12.1.* For the identity function, $`\mathrm{infer}([\mathsf{bool}],\#0)=\mathsf{bool}`, so $`\mathrm{infer}([],\lambda{:}\mathsf{bool}.\,\#0)=\mathsf{bool}\to\mathsf{bool}`.

*Example 12.2.* For $`\mathsf{true}\ \mathsf{false}`, the function position has inferred type $`\mathsf{bool}`, which is not an arrow, so inference fails.

*Example 12.3.* For $`\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ (\lambda{:}\mathsf{bool}.\,\#0)\ \mathsf{else}\ \mathsf{true}`, the branches have the types $`\mathsf{bool}\to\mathsf{bool}` and $`\mathsf{bool}`, so inference fails. Evaluation would take the else-branch and reach $`\mathsf{true}` in one step. The typing rule T-If nonetheless requires both branches to have the same type, and inference checks both.

# Completeness and soundness
%%%
tag := "ch12-s2"
%%%

*Theorem 12.1 (Completeness).* If $`\Gamma\vdash t:A`, then $`\mathrm{infer}(\Gamma,t)=A`.

*Proof.* By induction on the derivation of $`\Gamma\vdash t:A`. In each case, the induction hypotheses give the results of $`\mathrm{infer}` on the immediate subterms, and the corresponding equation of Definition 12.1 gives the result on $`t`. For T-Abs the hypothesis is about the extended context $`A::\Gamma`, which is the context that $`\mathrm{infer}` uses for the body. For T-App the hypotheses give $`A\to B` for the function and $`A` for the argument, so the comparison succeeds. For T-If both branches have inferred type $`A`. $`\square`

*Theorem 12.2 (Soundness).* If $`\mathrm{infer}(\Gamma,t)=A`, then $`\Gamma\vdash t:A`.

*Proof.* By structural induction on $`t`, for all $`\Gamma` and $`A`. The context must be generalized, because the abstraction case uses the induction hypothesis for the body in the extended context. In each case, the assumption that $`\mathrm{infer}` succeeded on $`t` means that every recursive call in its equation succeeded with the stated results. The induction hypotheses turn these results into derivations for the subterms, and the matching typing rule combines them. For an application, success means that the function's inferred type is some $`A\to B` and the argument's inferred type equals $`A`. These give the two premises of T-App, with $`A` as the hidden type. $`\square`

The two inductions are on different objects. Completeness starts from a derivation, so it is natural to take its last rule apart. Soundness starts from a successful computation, and there is no derivation yet. The term is what can be taken apart, and its constructor says which equation of $`\mathrm{infer}` was used.

*Corollary 12.3 (Uniqueness of types).* If $`\Gamma\vdash t:A` and $`\Gamma\vdash t:B`, then $`A=B`.

*Proof.* By Theorem 12.1, $`\mathrm{infer}(\Gamma,t)` equals both $`A` and $`B`. $`\square`

In particular, Example 12.3 shows that a term with a type error in a branch that is never taken still has no type. The type system is a static approximation of run-time behaviour. It rejects some terms that would evaluate to a value.

# Exercises
%%%
tag := "ch12-s3"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a definition or a proof and keep the declaration headers as they are. Exercises 12.1–12.5 share one block, because the theorems are about the function of Exercise 12.1.

*12.1.* Define `infer` following Definition 12.1. In the abstraction case, put the annotation at the front of the context. In the application case, compare the domain of the function with the result for the argument.

*12.2.* Prove Theorem 12.1 by induction on the derivation.

*12.3.* Prove Theorem 12.2 by induction on the term. Turn each successful recursive computation into a derivation.

:::disclosure
Hint

Splitting a recursive call with `cases h : infer Γ t` leaves an equation that can be passed to the induction hypothesis. In each branch where the types do not match, check whether a `some` result is possible at all.
:::

*12.4.* Combine the two directions.

*12.5.* Put a function into the branch that a false condition does not take, as in Example 12.3. Does inference succeed? Prove your answer.

```lean -keep
def infer (Γ : Ctx) : Tm → Option Ty := by
  sorry

theorem infer_complete (h : HasType Γ e A) :
    infer Γ e = some A := by
  sorry

theorem infer_sound (e : Tm) {Γ A}
    (h : infer Γ e = some A) : HasType Γ e A := by
  sorry

theorem infer_iff : infer Γ e = some A ↔ HasType Γ e A := by
  sorry

theorem mixedBranches :
    infer [] (.ite (.lit false) (.lam .bool (.var 0))
      (.lit true)) = none := by
  sorry
```

*12.6.* The term $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ (\lambda{:}\mathsf{bool}.\,\#0)` evaluates to $`\mathsf{false}` in one step. Does inference succeed?

# Solutions and Further Reading
%%%
tag := "ch12-s4"
number := false
%%%

*12.1.* The function follows Definition 12.1 clause by clause. The `do` notation of `Option` fails as soon as a recursive call returns `none` or a pattern such as `.arr A B` does not match.

```lean
def infer (Γ : Ctx) : Tm → Option Ty
  | .var i => Γ[i]?
  | .lit _ => some .bool
  | .lam A b => (infer (A :: Γ) b).map (.arr A)
  | .app f a => do
    let .arr A B ← infer Γ f | none
    if (← infer Γ a) = A then some B else none
  | .ite c t e => do
    let .bool ← infer Γ c | none
    let A ← infer Γ t
    if (← infer Γ e) = A then some A else none
```

*12.2.* Each case of the derivation is closed by unfolding `infer` and rewriting with the induction hypotheses.

```lean
theorem infer_complete (h : HasType Γ e A) :
    infer Γ e = some A := by
  induction h <;> simp_all [infer]
```

*12.3.* In each case, split the recursive calls of `infer` one by one. Branches in which a call fails, or in which the types do not match, contradict the assumption `h`. In the remaining branch, the equations obtained from the splits are passed to the induction hypotheses.

```lean
theorem infer_sound (e : Tm) {Γ A}
    (h : infer Γ e = some A) : HasType Γ e A := by
  induction e generalizing Γ A with
  | var => exact .var h
  | lit => simp [infer] at h; subst_vars; exact .lit
  | lam T b ih =>
    cases hb : infer (T :: Γ) b <;> simp [infer, hb] at h
    subst_vars; exact .lam (ih hb)
  | app f a ic ia =>
    cases hf : infer Γ f with
    | none => simp [infer, hf] at h
    | some F =>
      cases F with
      | bool => simp [infer, hf] at h
      | arr D C =>
        cases ha : infer Γ a <;> simp [infer, hf, ha] at h
        rcases h with ⟨rfl, rfl⟩
        exact .app (ic hf) (ia ha)
  | ite c y n ic iy ine =>
    cases hc : infer Γ c with
    | none => simp [infer, hc] at h
    | some C =>
      cases C with
      | arr => simp [infer, hc] at h
      | bool =>
        cases hy : infer Γ y <;> simp [infer, hc, hy] at h
        cases hn : infer Γ n <;> simp [hn] at h
        rcases h with ⟨rfl, rfl⟩
        exact .ite (ic hc) (iy hy) (ine hn)
```

*12.4.* The two directions are Exercises 12.3 and 12.2.

```lean
theorem infer_iff : infer Γ e = some A ↔ HasType Γ e A :=
  ⟨infer_sound e, infer_complete⟩
```

Corollary 12.3 follows from completeness.

```lean
example (h₁ : HasType Γ e A) (h₂ : HasType Γ e B) :
    A = B := by
  have k := (infer_complete h₁).symm.trans (infer_complete h₂)
  injection k
```

*12.5.* No. Evaluation takes the else-branch, but inference checks both branches. The arrow type of the then-branch and the type $`\mathsf{bool}` of the else-branch differ, so the result is `none`.

```lean
theorem mixedBranches :
    infer [] (.ite (.lit false) (.lam .bool (.var 0))
      (.lit true)) = none :=
  rfl
```

*12.6.* The result is again `none`. Knowing where one evaluation path ends does not help, because the static rule requires both branches to have the same type. The computations of Examples 12.1 and 12.2 are checked the same way.

```lean
example :
    infer [] (.ite (.lit true) (.lit false)
      (.lam .bool (.var 0))) = none := rfl

example :
    infer [] (.lam .bool (.var 0))
      = some (.arr .bool .bool) := rfl

example :
    infer [] (.app (.lit true) (.lit false)) = none := rfl

end STLC
```

*Further reading · Checking, inference and typability.* Mimram §4.1.6 distinguishes three problems: type checking (does $`t` have type $`A`?), type inference (find a type of $`t`) and typability (does $`t` have some type?). With annotated abstractions all three are decided by one structural recursion. Nederpelt and Geuvers §§2.7–2.8 discuss the same problems for $`\lambda{\to}` in Church style and in Curry style. Without annotations, as in Curry style, inference must invent types for parameters, and a term like $`\lambda x.\,x` has infinitely many types. The standard solution collects equations between unknown types and solves them by unification. Chapter 19 returns to the comparison between an algorithm and the declarative rules for dependent types, where checking a type may require computation.

# Sources and Formalization
%%%
tag := "ch12-s5"
number := false
%%%

The inference function is the standard algorithm for the simply typed lambda calculus in Church style, as in Mimram, *Program = Proof* (edition of 2026-12-03), §4.1.6, and Nederpelt–Geuvers §§2.7–2.8. [Mimram, §4.1.6, p. 178](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=178) · [Nederpelt–Geuvers, contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definition 12.1.* Mimram §4.1.6. Checked in Lean (Exercise 12.1).
* *Examples 12.1–12.3.* Formulated in this book. Checked in Lean (Exercises 12.5 and 12.6).
* *Theorems 12.1 and 12.2.* Formulated in this book; compare Mimram §4.1.6. Checked in Lean (Exercises 12.2–12.4).
* *Corollary 12.3.* Mimram Theorem 4.1.6.1, uniqueness of typing; TAPL §9.3. Checked in Lean.
