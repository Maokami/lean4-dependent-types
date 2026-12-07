import DTBook.Disclosure
import DTBook.Ch19
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Soundness of the Checker" =>
%%%
tag := "ch20"
file := "chapter-20"
%%%

The checker of [Chapter 19](chapter-19/index.html) answers through two public functions. `inferCore` returns a type and `checkCore` returns only the trivial value `()`. The derivations computed by the inner functions are discarded on the way out. A user who receives `.ok A` from `inferCore` holds a piece of syntax, not a proof. Can the answer be trusted? The checker also does not assume that the context is well formed; it checks the context itself. A trustworthy success should therefore also tell us that the context is well formed.

The precise statement is *soundness*. If `inferCore d k Γ t = .ok A`, then $`\Gamma` is well formed and $`\Gamma\vdash t:A`. If `checkCore d k Γ t A = .ok ()`, then $`\Gamma` is well formed, $`A` lies in some universe, and $`\Gamma\vdash t:A`. Both statements hold for every depth $`d` and fuel $`k`. Because the inner functions return certified answers, the proofs need no induction on the checker: they examine the intermediate results of one run and extract the derivations they carry.

The converse does not hold, and we will be careful about what a rejection means. For four rejected inputs we compute the checker's answer and then ask separately what is true of the judgment. In some cases we can prove that a premise is really underivable, for instance that a context is ill formed or that two types are not joinable. In others the rejection only shows what the checker computed. A `mismatch` in general, and an `exhausted` always, says nothing about derivability.

This chapter builds on the reference solution of Chapter 19, the code in its Solutions section, and the Lean workbook starter of this chapter contains that solution. To study your own checker instead, replace the Chapter 19 solution code in the starter with your answer to the Chapter 19 exercise. The soundness proofs below then still apply, provided your `context`, `synth`, `classify` and `checks` keep the types that the Chapter 19 starter code gave them and your `inferCore` and `checkCore` keep the defining equations of that starter code: the proofs unfold these two definitions and read the derivations off the types of the intermediate results. The computed examples, such as the four rejected inputs, also depend on the bodies of your functions, and a different checker may give different answers there. By the end of the chapter we will have proved both soundness theorems and the facts about the four rejected inputs.

# Soundness of the public interface
%%%
tag := "ch20-s1"
%%%

*Theorem 20.1 (Soundness of inference).* For all $`d`, $`k`, $`\Gamma`, $`t` and $`A`: if `inferCore d k Γ t = .ok A`, then $`\Gamma` is well formed and $`\Gamma\vdash t:A`.

*Proof.* `inferCore` first runs `context d k Γ` and then `synth d k Γ t`. Consider the result of `context`. If it is an error, then `inferCore` returns that error, which contradicts the hypothesis. Otherwise it is a value `wf : PLift (WF Path Γ)`, and `wf.down` is the proof that $`\Gamma` is well formed. In the same way, the result of `synth` is a value `typed : Synth Γ t`, a type with a derivation. The hypothesis now says that `typed.val = A`, so the property of `typed` is a derivation of $`\Gamma\vdash t:A`. $`\square`

*Theorem 20.2 (Soundness of checking).* For all $`d`, $`k`, $`\Gamma`, $`t` and $`A`: if `checkCore d k Γ t A = .ok ()`, then $`\Gamma` is well formed, $`\Gamma\vdash A:\mathsf{U}_i` for some $`i`, and $`\Gamma\vdash t:A`.

The proof is the same case analysis on the three intermediate results of `context`, `classify` and `checks`. The level $`i` is the one computed by `classify`.

*Corollary 20.3.* If `checkCore d k Γ t A = .ok ()`, then $`\Gamma\vdash t:A`.

The proofs are Exercises 20.1, 20.2 and 20.7. Both theorems hold for every depth and fuel because no step of the proofs depends on them: the inductions that justify the derivations are hidden in the types of the inner functions, which Lean checked when it accepted their definitions.

# Reading rejections
%%%
tag := "ch20-s2"
%%%

We examine four inputs that the checker rejects. For each, we compute the answer and state separately what we can prove about the judgment.

*Ill-formed context.* `inferCore 16 2 [.var 0] (.univ 0)` gives `mismatch`. The context checks its only assumption $`\#0` in the empty context, where index $`0` is out of range. Here the rejection is justified: the context is not well formed. The proof needs one lemma.

*Lemma 20.4.* There is no derivation of $`[\,]\vdash\#0:A`, for any $`A`.

*Proof.* By induction on the derivation, with the context and the subject held in separate equations $`\Gamma=[\,]` and $`t=\#0`. In the case `var`, the premise `lookup [] 0 = some A` is false. In the case `conv`, the premise has the same context and subject, and the induction hypothesis applies. In every other case the subject is not a variable. $`\square`

The case `conv` is the reason for the induction: a derivation may end with any number of conversions before it reaches the rule `var`.

```lean
namespace Core

private theorem emptyVarUntyped (h : Has Path Γ t A) (empty : Γ = []) (eq : t = .var 0) : False := by
  induction h with
  | var look => cases eq; cases empty; cases look
  | conv _ _ ih => exact ih empty eq
  | _ => cases eq
```

*Substitution under a binder.* Let the context contain, from the oldest assumption, $`f:\Pi A{:}\mathsf{U}_0.\,\Pi z{:}\mathsf{U}_0.\,A` and $`X:\mathsf{U}_0`. With $`X` at the head, $`X` is $`\#0` and $`f` is $`\#1`, and the application $`f\,X` is $`\#1\,\#0`.

```lean
def familyCtx : List E := [.univ 0, .pi (.univ 0) (.pi (.univ 0) (.var 1))]
def familyUse := E.app (.var 1) (.var 0)
```

The type of $`f\,X` is $`\Pi z{:}\mathsf{U}_0.\,X`. Under the binder of $`z`, the variable $`X` is $`\#1`, so the expected answer is $`\Pi\,\mathsf{U}_0.\,\#1`. The type $`\Pi\,\mathsf{U}_0.\,\#0` would be $`\Pi z{:}\mathsf{U}_0.\,z`, the type of a different function: the binder would have captured the argument. Exercise 20.4 computes the checker's answers for both types, and compares them with the substitution of Exercise 16.5.

*Self-membership.* `checkCore 16 2 [] (.univ 0) (.univ 0)` gives `mismatch`, because $`\mathsf{U}_0` synthesizes $`\mathsf{U}_1` and the two universes differ. Here too the rejection is justified: Theorem 18.7 proves that $`\mathsf{U}_0:\mathsf{U}_0` has no derivation in any context.

*Failed conversion.* `checkCore 16 2 [.name 0] (.var 0) (.univ 1)` gives `mismatch`. The variable has type $`c_0`, whose only step leads to $`\mathsf{U}_0`, and $`\mathsf{U}_0` does not reduce further. The universe $`\mathsf{U}_1` does not reduce at all. So the two types have no common reduct, and Exercise 20.5 proves that they are not joinable. This shows that the conversion the checker tried is impossible. It does not by itself show that $`[c_0]\vdash\#0:\mathsf{U}_1` is underivable; that would need an analysis of all derivations, like Lemma 18.6.

*The scope of this chapter.* The theorems of §20.1 go in one direction: for every depth and fuel, a success implies a derivation. A `mismatch` caused by the restricted comparison of types, or by an abstraction in synthesis mode, does not mean that the term has no type (Example 19.2). An `exhausted` answer says only that the budget was too small. We do not extend the checker to the full calculus of constructions or to a decision procedure for general conversion.

# Exercises
%%%
tag := "ch20-s3"
number := false
%%%

Do the exercises in the Lean editor below or in a local copy of the chapter's code. Each `sorry` marks a proof to complete.

*20.1.* Prove Theorem 20.1.

```lean -keep
theorem inferSound (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := by
  sorry
```

:::disclosure
Hint

Name the intermediate results with `cases hw : context d k Γ` and `cases ht : synth d k Γ t`. In the error branches, unfolding `inferCore` with the result turns the hypothesis into an impossible equation; `simp [inferCore, hw, Bind.bind, Except.bind] at h` does this.
:::

:::disclosure
Hint 2

The property of the second successful value is a derivation for exactly the type that value contains. Rewriting the hypothesis with the two results and destructuring the success equation identifies that type with the $`A` of the goal.
:::

*20.2.* Prove Theorem 20.2.

```lean -keep
theorem checkSound (h : checkCore d k Γ t A = .ok ()) :
    WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := by
  sorry
```

:::disclosure
Hint

There are three intermediate results. The witness of the existential is the level returned by `classify`.
:::

*20.3.* Show that the context $`[\#0]` is not well formed.

```lean -keep
theorem badContext : ¬ WF Path [.var 0] := by
  sorry
```

:::disclosure
Hint

Invert the last rule of the assumed proof of well-formedness. Its premise is a derivation of $`[\,]\vdash\#0:\mathsf{U}_i`, which Lemma 20.4 refutes. Why does that lemma need the case `conv`?
:::

*20.4.* First, independently of the context of §20.2, show that substituting the free variable $`\#2` under a binder does not leave $`\#2` in the body. Then compute the checker's answers for $`f\,X` in `familyCtx`: inference, and checking against $`\Pi\,\mathsf{U}_0.\,\#0`.

```lean -keep
theorem wrongSubstitution : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠
    .pi (.univ 0) (.var 2) := by
  sorry

theorem freeResult : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := by
  sorry

theorem rejectCapture : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) =
    .error .mismatch := by
  sorry
```

:::disclosure
Hint

Exercise 16.5 computed the body $`\#3`; the inequality of syntax trees is decidable. The two answers of the checker are computed by `rfl`.
:::

*20.5.* Show that $`c_0` and $`\mathsf{U}_1` are not joinable.

```lean -keep
theorem badConversion : ¬ Join Path (.name 0) (.univ 1) := by
  sorry
```

:::disclosure
Hint

First fix the common reduct: the right side is a universe, which cannot move (`univNormal`). Then the path from $`c_0` must reach $`\mathsf{U}_1`. Its first step can only be δ, to $`\mathsf{U}_0`, which cannot move either.
:::

*20.6.* Compute the remaining three rejections of §20.2.

```lean -keep
theorem rejectContext : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := by
  sorry

theorem rejectUniverse : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := by
  sorry

theorem rejectConversion : checkCore 16 2 [.name 0] (.var 0) (.univ 1) =
    .error .mismatch := by
  sorry
```

:::disclosure
Hint

All three are computed by `rfl`. Before running them, say which part of the checker produces each `mismatch`.
:::

*20.7.* The conclusion of `checkSound` has three parts. After the well-formedness of the context and the classification of the expected type, what is left? Prove Corollary 20.3.

```lean -keep
theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A := by
  sorry
```

:::disclosure
Hint

Take the last component of `checkSound h`.
:::

# Solutions and Further Reading
%%%
tag := "ch20-s4"
number := false
%%%

*20.1.* The value of `context` has type `PLift (WF Path Γ)`. Its field `down` together with the property of the successful value of `synth` gives the conclusion of `inferSound`. In the error branches no successful answer can arise, so no evidence needs to be built.

```lean
theorem inferSound (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := by
  cases hw : context d k Γ with
  | error e => simp [inferCore, hw, Bind.bind, Except.bind] at h
  | ok wf =>
    cases ht : synth d k Γ t with
    | error e => simp [inferCore, hw, ht, Bind.bind, Except.bind] at h
    | ok typed =>
      change (do let _ ← context d k Γ; let a ← synth d k Γ t; pure a.val) = _ at h
      rw [hw] at h
      change (do let a ← synth d k Γ t; pure a.val) = _ at h
      rw [ht] at h
      cases h
      exact ⟨wf.down, typed.property⟩
```

*20.2.* The middle witness is the level computed by `classify`.

```lean
theorem checkSound (h : checkCore d k Γ t A = .ok ()) :
    WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := by
  cases hw : context d k Γ with
  | error e => simp [checkCore, hw, Bind.bind, Except.bind] at h
  | ok wf =>
    cases hc : classify d k Γ A with
    | error e => simp [checkCore, hw, hc, Bind.bind, Except.bind] at h
    | ok sort =>
      cases ht : checks d k Γ t A with
      | error e => simp [checkCore, hw, hc, ht, Bind.bind, Except.bind] at h
      | ok typed => exact ⟨wf.down, ⟨_,sort.property⟩, typed.down⟩
```

*20.3.* The only rule that concludes the well-formedness of a nonempty context is `cons`. Its second premise is refuted by Lemma 20.4. The lemma handles `conv` because a derivation of $`[\,]\vdash\#0:\mathsf{U}_i` may end with conversions.

```lean
theorem badContext : ¬ WF Path [.var 0] := by
  intro h
  cases h with
  | cons _ ht => exact emptyVarUntyped ht rfl rfl
```

*20.4.* The substitution gives $`\#3`, not $`\#2`. In `familyUse`, the type of $`f` is closed, and the argument $`X=\#0` is sent under the inner product of the codomain; `lift` shifts it by one, so $`\#1` remains. The check against $`\Pi\,\mathsf{U}_0.\,\#0` compares two different heads and fails.

```lean
theorem wrongSubstitution : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠
    .pi (.univ 0) (.var 2) := by decide

theorem freeResult : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := rfl

theorem rejectCapture : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) =
    .error .mismatch := rfl
```

*20.5.* The right path is empty, so the common reduct is $`\mathsf{U}_1`. The left path from $`c_0` is not empty, since $`c_0\neq\mathsf{U}_1`; its first step is δ, and the rest is a path from $`\mathsf{U}_0` to $`\mathsf{U}_1`, which Lemma 18.1 refutes. A lack of fuel would give no such argument of impossibility.

```lean
theorem badConversion : ¬ Join Path (.name 0) (.univ 1) := by
  rintro ⟨w,l,r⟩
  cases univNormal r
  cases l with
  | cons s rest =>
    cases s
    have impossible := univNormal rest
    cases impossible
```

*20.6.* The first `mismatch` comes from `context`, the second from `compareHeads` on $`\mathsf{U}_1` and $`\mathsf{U}_0`, and the third from `compareHeads` on $`c_0` and $`\mathsf{U}_1`.

```lean
theorem rejectContext : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rfl

theorem rejectUniverse : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := rfl

theorem rejectConversion : checkCore 16 2 [.name 0] (.var 0) (.univ 1) =
    .error .mismatch := rfl
```

*20.7.* The first component is the well-formedness of the context. The second is the existence of a universe containing the expected type. The last component is the derivation of $`\Gamma\vdash t:A`. An error answer could not produce the hypothesis `h` at all.

```lean
theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A :=
  (checkSound h).2.2
```

*Public statements of this chapter.*

```lean
example : familyCtx = [.univ 0, .pi (.univ 0) (.pi (.univ 0) (.var 1))] := rfl
example : familyUse = E.app (.var 1) (.var 0) := rfl
example : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rejectContext
example : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠ .pi (.univ 0) (.var 2) := wrongSubstitution
example : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := freeResult
example : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := rejectUniverse
example : checkCore 16 2 [.name 0] (.var 0) (.univ 1) = .error .mismatch := rejectConversion
example (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := inferSound h
example (h : checkCore d k Γ t A = .ok ()) : WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := checkSound h
example : ¬ WF Path [.var 0] := badContext
example : ¬ Has Path [] (.univ 0) (.univ 0) := noSelf 0
example : ¬ Join Path (.name 0) (.univ 1) := badConversion
example : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) = .error .mismatch := rejectCapture

end Core
```

*Further reading · Completeness.* The converse of Theorem 20.1 would say that every derivable judgment is found by the checker for some depth and fuel. It fails for the checker of Chapter 19 for at least two reasons: abstractions cannot be synthesized, and `compareHeads` compares only heads. A complete checker for a dependent type theory needs a complete decision procedure for conversion, which rests on normalization. This is the subject of the metatheory of type theory; Mimram lists admissible rules of his system in §8.1.11.

*Further reading · Rules with definitions.* Nederpelt and Geuvers give the complete rule set of a system with definitions, $`\lambda D_0`, in §9.8 and discuss it in §9.9. Comparing it with Definition 16.5 shows how much our core language leaves out.

# Sources and Formalization
%%%
tag := "ch20-s5"
number := false
%%%

Samuel Mimram, _Program = Proof_, edition of 2026-12-03: §8.1.5 (p. 374) on the judgments of dependent type theory, §8.1.6 (p. 375) on the rules for contexts, §8.1.10 (p. 377) on the rules for Π-types, and §8.1.11 (p. 379) on admissible rules. [§8.1.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) · [§8.1.6](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375) · [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) · [§8.1.11](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=379)

Rob Nederpelt and Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014): §9.7 (p. 202) on the conversion rule, §9.8 (p. 203) on the derivation rules of $`\lambda D_0`, and §9.9 (p. 204) for a closer look at them. [Book DOI](https://doi.org/10.1017/CBO9781139567725) · [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *Theorems 20.1–20.2 and Corollary 20.3.* Formulated in this book. Checked in Lean (`inferSound`, `checkSound`, `checkedTyping`).
* *Lemma 20.4.* Formulated in this book. Checked in Lean (private lemma `emptyVarUntyped`).
* *Rejected inputs of §20.2.* Checked in Lean (`badContext`, `wrongSubstitution`, `freeResult`, `rejectCapture`, `badConversion`, `rejectContext`, `rejectUniverse`, `rejectConversion`; the statement about self-membership is `noSelf` of Chapter 18).
