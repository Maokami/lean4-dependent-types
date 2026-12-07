import DTBook.Disclosure
import DTBook.Ch09
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Weakening and Substitution" =>
%%%
tag := "ch10"
file := "chapter-10"
%%%

Chapter 9 built typing derivations in a fixed context. Running a program changes terms, and with them the contexts in which their parts are typed. When the function $`\lambda{:}A.\,b` is applied to an argument $`a`, β-reduction replaces the application by $`b[\sigma_a]`, the body with $`a` substituted for its parameter. The body was typed in the context $`A::\Gamma`, with one more entry than the context $`\Gamma` of the application. The argument was typed in $`\Gamma`. To know that the result still has the type of the application, we need a lemma: from $`A::\Gamma\vdash b:B` and $`\Gamma\vdash a:A`, conclude $`\Gamma\vdash b[\sigma_a]:B`.

A direct proof by induction on the derivation for $`b` fails at the first abstraction inside $`b`. Under that binder the substitution is lifted, and by Definition 8.5 the lifted substitution shifts the inserted term. So the induction needs to know that a shifted term still has its type in a context with one more entry. This fact is *weakening*. Its own proof by induction runs into the same obstacle: under a binder, the shift becomes a lifted renaming, which is no longer a shift.

The way out is to prove more general statements first. Instead of the shift, we consider any renaming that sends each variable of $`\Gamma` to a variable of the same type in $`\Delta`. Instead of $`\sigma_a`, we consider any substitution that sends each variable of $`\Gamma` to a term of the same type in $`\Delta`. Both conditions are preserved by lifting, and so the induction goes through.

By the end of this chapter we will have proved, by induction on typing derivations, that type-respecting renamings and type-respecting substitutions preserve typing. Weakening and the typing of β-reduction follow as special cases. Chapter 11 uses the last of these to prove that a reduction step preserves types.

# Renamings that respect types
%%%
tag := "ch10-s1"
%%%

*Definition 10.1 (Type-respecting renaming).* A renaming $`\rho` *respects types* from $`\Gamma` to $`\Delta` if $`\Gamma(i)=A` implies $`\Delta(\rho(i))=A` for every index $`i` and every type $`A`. In Lean this is `RenOK Γ Δ ρ`.

The condition speaks only about the variables in $`\Gamma`. Indices beyond the length of $`\Gamma` may go anywhere. The successor function respects types from $`\Gamma` to $`B::\Gamma` for every type $`B`, because $`(B::\Gamma)(i+1)=\Gamma(i)`.

*Example 10.1.* In the context $`[\mathsf{bool}]` we have $`\#0:\mathsf{bool}`. Add $`\mathsf{bool}\to\mathsf{bool}` at the front to obtain $`[\mathsf{bool}\to\mathsf{bool},\mathsf{bool}]`. The old variable is now $`\#1`, and $`[\mathsf{bool}\to\mathsf{bool},\mathsf{bool}]\vdash\#1:\mathsf{bool}`. The term $`\#0` in the new context has type $`\mathsf{bool}\to\mathsf{bool}`, so leaving the index unchanged would read the wrong entry.

```lean
namespace STLC

abbrev RenOK (Γ Δ : Ctx) (ρ : Nat → Nat) :=
  ∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A
```

*Lemma 10.1 (Lifting a type-respecting renaming).* If $`\rho` respects types from $`\Gamma` to $`\Delta`, then $`{\Uparrow}\rho` respects types from $`B::\Gamma` to $`B::\Delta`.

*Proof.* By cases on the index. Index $`0` is sent to $`0`, and both contexts have $`B` there. Index $`i+1` is sent to $`\rho(i)+1`, and $`(B::\Delta)(\rho(i)+1)=\Delta(\rho(i))=\Gamma(i)=(B::\Gamma)(i+1)`. $`\square`

```lean
theorem liftRenOK (h : RenOK Γ Δ ρ) :
    RenOK (B :: Γ) (B :: Δ) (liftRen ρ) := by
  intro i A look
  cases i with
  | zero => exact look
  | succ i => exact h look
```

*Theorem 10.2 (Renaming).* If $`\Gamma\vdash t:A` and $`\rho` respects types from $`\Gamma` to $`\Delta`, then $`\Delta\vdash t\langle\rho\rangle:A`.

*Proof.* By induction on the derivation of $`\Gamma\vdash t:A`, for all $`\Delta` and $`\rho` at once. The context $`\Delta` and the renaming $`\rho` are part of the induction property, because in the case T-Abs the premise has different contexts and a different renaming.

*Case T-Var.* Here $`t=\#i` with $`\Gamma(i)=A`. Since $`\rho` respects types, $`\Delta(\rho(i))=A`, and T-Var gives $`\Delta\vdash\#\rho(i):A`.

*Case T-Lit.* A literal is unchanged by renaming and has type $`\mathsf{bool}` in every context.

*Cases T-If and T-App.* Renaming acts componentwise, and the premises have the same contexts as the conclusion. Apply the induction hypotheses with the same $`\Delta` and $`\rho`, then the same rule.

*Case T-Abs.* Here $`t=\lambda{:}B.\,b` and the premise is $`B::\Gamma\vdash b:C`. By Definition 8.4, $`t\langle\rho\rangle=\lambda{:}B.\,b\langle{\Uparrow}\rho\rangle`. Lemma 10.1 says that $`{\Uparrow}\rho` respects types from $`B::\Gamma` to $`B::\Delta`. The induction hypothesis for the premise, applied to this context and this renaming, gives $`B::\Delta\vdash b\langle{\Uparrow}\rho\rangle:C`, and T-Abs concludes. $`\square`

*Corollary 10.3 (Weakening).* If $`\Gamma\vdash t:A`, then $`B::\Gamma\vdash t\langle\mathsf{succ}\rangle:A` for every type $`B`.

*Proof.* The successor function respects types from $`\Gamma` to $`B::\Gamma`. Apply Theorem 10.2. $`\square`

Weakening moves a derivation into a context with one more entry at the front, which is what happens when a term is carried under a binder. The term must be shifted so that its free variables keep pointing at the same entries.

# Substitutions that respect types
%%%
tag := "ch10-s2"
%%%

*Definition 10.2 (Type-respecting substitution).* A substitution $`\sigma` *respects types* from $`\Gamma` to $`\Delta` if $`\Gamma(i)=A` implies $`\Delta\vdash\sigma(i):A` for every index $`i` and every type $`A`. In Lean this is `SubOK Γ Δ σ`.

```lean
abbrev SubOK (Γ Δ : Ctx) (σ : Nat → Tm) :=
  ∀ {i A}, Γ[i]? = some A → HasType Δ (σ i) A
```

The condition asks for a typing derivation for each term $`\sigma(i)`, in the target context $`\Delta`. A renaming that respects types gives a substitution that respects types, by T-Var.

*Lemma 10.4 (Lifting a type-respecting substitution).* If $`\sigma` respects types from $`\Gamma` to $`\Delta`, then $`{\Uparrow}\sigma` respects types from $`B::\Gamma` to $`B::\Delta`.

*Proof.* By cases on the index. Index $`0` is sent to $`\#0`, which has type $`B` in $`B::\Delta` by T-Var. Index $`i+1` with $`(B::\Gamma)(i+1)=\Gamma(i)=A` is sent to $`\sigma(i)\langle\mathsf{succ}\rangle`. By assumption $`\Delta\vdash\sigma(i):A`, and weakening (Corollary 10.3) gives $`B::\Delta\vdash\sigma(i)\langle\mathsf{succ}\rangle:A`. $`\square`

*Theorem 10.5 (Substitution).* If $`\Gamma\vdash t:A` and $`\sigma` respects types from $`\Gamma` to $`\Delta`, then $`\Delta\vdash t[\sigma]:A`.

*Proof.* By induction on the derivation of $`\Gamma\vdash t:A`, for all $`\Delta` and $`\sigma`, exactly as for Theorem 10.2. In the case T-Var the assumption on $`\sigma` gives the derivation directly. In the case T-Abs, Lemma 10.4 provides the lifted substitution for the induction hypothesis of the premise. $`\square`

*Corollary 10.6 (Typing of β-reduction).* If $`A::\Gamma\vdash b:B` and $`\Gamma\vdash a:A`, then $`\Gamma\vdash b[\sigma_a]:B`.

*Proof.* The substitution $`\sigma_a` respects types from $`A::\Gamma` to $`\Gamma`. Index $`0` has type $`A` in $`A::\Gamma` and is sent to $`a`, which has type $`A` in $`\Gamma`. Index $`i+1` has type $`\Gamma(i)` and is sent to $`\#i`, which has this type by T-Var. Apply Theorem 10.5. $`\square`

The corollary is the lemma requested at the start of the chapter. Its proof uses the general substitution theorem only once, but the general form is what allows the induction to pass through abstractions inside $`b`.

# Exercises
%%%
tag := "ch10-s3"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a proof and keep the declaration header as it is.

*10.1.* Prove Theorem 10.2. Use the assumption `RenOK` to send the original lookup to a lookup in the target context.

```lean -keep
theorem renames (t : HasType Γ e A) (h : RenOK Γ Δ ρ) :
    HasType Δ (rename ρ e) A := by
  sorry
```

:::disclosure
Hint

Under an abstraction, the same type is added at the front of both the source and the target context. Generalize the target context and the renaming in the induction, and pass `liftRenOK h` to the induction hypothesis.
:::

*10.2.* Derive Corollary 10.3 from Exercise 10.1.

```lean -keep
theorem weaken (t : HasType Γ e A) :
    HasType (B :: Γ) (rename Nat.succ e) A := by
  sorry
```

*10.3.* Prove Lemma 10.4. Apply `weaken` in the successor case.

```lean -keep
theorem liftSubOK (h : SubOK Γ Δ σ) :
    SubOK (B :: Γ) (B :: Δ) (liftSub σ) := by
  sorry
```

*10.4.* Prove Theorem 10.5.

```lean -keep
theorem substitutes (t : HasType Γ e A) (h : SubOK Γ Δ σ) :
    HasType Δ (subst σ e) A := by
  sorry
```

:::disclosure
Hint

As in Exercise 10.1, generalize the target context and the substitution, and pass `liftSubOK h` in the abstraction case.
:::

*10.5.* Prove Corollary 10.6 by specializing Exercise 10.4 to `plug a`.

```lean -keep
theorem betaType (body : HasType (A :: Γ) b B)
    (arg : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := by
  sorry
```

*10.6.* In Example 10.1, what is the index of the original variable after a function type has been added in front of the context $`[\mathsf{bool}]`? Prove the typing judgment for it.

```lean -keep
theorem weakenBool :
    HasType [.arr .bool .bool, .bool] (.var 1) .bool := by
  sorry
```

*10.7.* Use $`\sigma_{\mathsf{true}}` to move the variable $`\#0` of the context $`[\mathsf{bool}]` into the empty context, as in Corollary 10.6. Which derivation does the condition of Definition 10.2 require?

# Solutions and Further Reading
%%%
tag := "ch10-s4"
number := false
%%%

*10.1.* The induction on the derivation generalizes `Δ` and `ρ`. In the abstraction case the induction hypothesis is applied to the lifted renaming, with `liftRenOK h` as its assumption.

```lean
theorem renames (t : HasType Γ e A) (h : RenOK Γ Δ ρ) :
    HasType Δ (rename ρ e) A := by
  induction t generalizing Δ ρ with
  | var g => exact .var (h g)
  | lit => exact .lit
  | ite _ _ _ ic it ie => exact .ite (ic h) (it h) (ie h)
  | lam _ ih => exact .lam (ih (liftRenOK h))
  | app _ _ ih ik => exact .app (ih h) (ik h)
```

*10.2.* The lookup at index $`i+1` in `B :: Γ` is the lookup at $`i` in `Γ`, so the successor function respects types.

```lean
theorem weaken (t : HasType Γ e A) :
    HasType (B :: Γ) (rename Nat.succ e) A :=
  renames t (by intro i T look; exact look)
```

*10.3.* At index $`0` the lifted substitution returns `.var 0`, typed by T-Var. At index $`i+1` it returns the shifted term, typed by weakening.

```lean
theorem liftSubOK (h : SubOK Γ Δ σ) :
    SubOK (B :: Γ) (B :: Δ) (liftSub σ) := by
  intro i A look
  cases i with
  | zero => exact .var look
  | succ i => exact weaken (h look)
```

*10.4.* The proof has the same structure as Exercise 10.1. The variable case uses the assumption on `σ` directly.

```lean
theorem substitutes (t : HasType Γ e A) (h : SubOK Γ Δ σ) :
    HasType Δ (subst σ e) A := by
  induction t generalizing Δ σ with
  | var g => exact h g
  | lit => exact .lit
  | ite _ _ _ ic it ie => exact .ite (ic h) (it h) (ie h)
  | lam _ ih => exact .lam (ih (liftSubOK h))
  | app _ _ ih ik => exact .app (ih h) (ik h)
```

*10.5.* It remains to show that `plug a` respects types from `A :: Γ` to `Γ`. Lookup at index $`0` gives the type of the argument. Lookup at a successor index returns to the tail of the context.

```lean
theorem betaType (body : HasType (A :: Γ) b B)
    (arg : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := by
  apply substitutes body
  intro i T look
  cases i with
  | zero => simp at look; cases look; exact arg
  | succ i => exact .var look
```

*10.6.* The index is $`1`. Applying `rename Nat.succ` raises every free variable by one, and `weaken` turns the original derivation into a derivation for the renamed term. After the extension, variable $`0` has type $`\mathsf{bool}\to\mathsf{bool}`, and the binding $`\mathsf{bool}` that the original variable referred to is now at position $`1`.

```lean
theorem weakenBool :
    HasType [.arr .bool .bool, .bool] (.var 1) .bool :=
  weaken (HasType.var (i := 0) (by rfl))
```

The lookup can also be checked directly, since entry $`1` of the context is $`\mathsf{bool}`. In contrast, $`\#0` does not have type $`\mathsf{bool}` in the extended context.

```lean
example :
    HasType [.arr .bool .bool, .bool] (.var 1) .bool := by
  exact HasType.var rfl

example :
    ¬ HasType [.arr .bool .bool, .bool] (.var 0) .bool := by
  intro h; cases h with | var h => cases h
```

*10.7.* The lookup at index $`0` determines the type of the argument to be substituted, so the required derivation is $`[]\vdash\mathsf{true}:\mathsf{bool}`, given by T-Lit. A successor index would return to the tail of the context, but $`[\mathsf{bool}]` has no entry there.

```lean
example :
    HasType [] (subst (plug (.lit true)) (.var 0)) .bool :=
  betaType (HasType.var rfl) .lit
```

For reference, here are the two conditions unfolded and the main results of the chapter stated with explicit hypotheses.

```lean
example (Γ Δ : Ctx) (ρ : Nat → Nat) :
    RenOK Γ Δ ρ =
      (∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A) := rfl

example (Γ Δ : Ctx) (σ : Nat → Tm) :
    SubOK Γ Δ σ =
      (∀ {i A}, Γ[i]? = some A → HasType Δ (σ i) A) := rfl

example (h : HasType Γ e A) (k : RenOK Γ Δ ρ) :
    HasType Δ (rename ρ e) A := renames h k

example (h : HasType Γ e A) :
    HasType (B :: Γ) (rename Nat.succ e) A := weaken h

example (h : HasType Γ e A) (k : SubOK Γ Δ σ) :
    HasType Δ (subst σ e) A := substitutes h k

example (h : HasType (A :: Γ) b B) (k : HasType Γ a A) :
    HasType Γ (subst (plug a) b) B := betaType h k

end STLC
```

*Further reading · Why generalize.* Mimram §4.1.5 proves weakening and the substitution lemma for named variables, where weakening needs no renaming of the term. With de Bruijn indices the term itself changes when the context grows, and weakening becomes a statement about renaming. The pattern of this chapter, first a lemma about lifting, then a theorem for all renamings or substitutions by induction on derivations, recurs whenever binders are formalized with indices. Nederpelt and Geuvers §2.10 state the thinning and substitution lemmas for $`\lambda{\to}`. TAPL §9.3 proves permutation, weakening and preservation of types under substitution for named variables.

# Sources and Formalization
%%%
tag := "ch10-s5"
number := false
%%%

The statements correspond to the basic properties of the typing system in Mimram, *Program = Proof* (edition of 2026-12-03), §4.1.5, and Nederpelt–Geuvers §2.10, reformulated for de Bruijn indices with type-respecting renamings and substitutions. [Mimram, §4.1.5, p. 177](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=177) · [Nederpelt–Geuvers, contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definitions 10.1 and 10.2.* Formulated in this book. Checked in Lean.
* *Lemma 10.1.* Formulated in this book. Checked in Lean.
* *Theorem 10.2 and Corollary 10.3.* Mimram Lemma 4.1.5.1 and TAPL §9.3, weakening. Checked in Lean (Exercises 10.1 and 10.2).
* *Lemma 10.4.* Formulated in this book. Checked in Lean (Exercise 10.3).
* *Theorem 10.5 and Corollary 10.6.* Mimram Lemma 4.1.8.1, Nederpelt–Geuvers §2.10 and TAPL §9.3, substitution lemma. Checked in Lean (Exercises 10.4 and 10.5).
* *Example 10.1.* Formulated in this book. Checked in Lean (Exercise 10.6).
