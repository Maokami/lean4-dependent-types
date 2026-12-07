import DTBook.Disclosure
import DTBook.Ch11
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Normalization by a Logical Relation" =>
%%%
tag := "ch13"
file := "chapter-13"
%%%

Chapter 11 proved type safety: a closed well-typed term never reaches a stuck term. Safety leaves one possibility open. A term might keep taking steps forever, never stuck and never finished. In the untyped lambda calculus this happens: $`\Omega=(\lambda x.\,x\,x)\,(\lambda x.\,x\,x)` reduces to itself in one step. The term $`x\,x` cannot be typed in the simply typed lambda calculus, and the claim of this chapter is that no well-typed closed term runs forever: each one reaches a value in finitely many steps.

The natural first attempt is an induction on the typing derivation, with the induction property "the term reaches a value". It fails at T-App. The induction hypotheses say that the function $`t_1` reaches some value $`\lambda{:}A.\,b` and the argument $`t_2` reaches some value $`v`. The application then reduces to $`b[\sigma_v]`, which is not a subterm of $`t_1\,t_2`, and nothing is known about it. The induction property says that a function value exists, but not that applying it terminates.

The remedy is a stronger property, defined by recursion on the type. A term of type $`\mathsf{bool}` is good if it reaches a literal. A term of type $`A\to B` is good if it reaches a value and, applied to any good value of type $`A`, gives a good term of type $`B`. Such a type-indexed family of predicates is a *logical relation*. Its definition hands the needed fact about applications to the induction, and the work moves into proving that every well-typed term is good.

By the end of this chapter we will have defined this logical relation in Lean, proved its basic closure properties, and proved its fundamental theorem: if $`\Gamma\vdash t:A` and $`\sigma` replaces each variable of $`\Gamma` by a good term of its type, then $`t[\sigma]` is good. Specializing to the empty context gives normalization: every closed term with a type reaches a value.

# Halting terms
%%%
tag := "ch13-s1"
%%%

*Definition 13.1 (Halting).* A term $`t` *halts* if there is a value $`v` with $`t\longrightarrow^* v`.

A path may have length $`0`. A value therefore halts by the empty path. An abstraction is a value whatever its body contains, so it halts in zero steps even if its body contains a redex. The value reached is not necessarily a normal form in the sense of full β-reduction. Halting is weak normalization for the call-by-value strategy of Chapter 11, which is deterministic. For this strategy weak and strong normalization coincide.

*Example 13.1.* $`\mathsf{true}` halts by the empty path. $`(\lambda{:}\mathsf{bool}.\,\#0)\,\mathsf{true}` halts after one step, by Example 11.1.

*Example 13.2.* The open term $`\#0` does not halt. It is not a value, and no rule reduces it, so the only path from it is the empty one, which does not end at a value. This is why normalization, like progress, is stated for closed terms.

```lean
namespace STLC

def Halts (t : Tm) := ∃ v, Steps t v ∧ Value v
```

# A logical relation
%%%
tag := "ch13-s2"
%%%

*Definition 13.2 (Good terms).* The predicate $`\mathrm{Good}_A` on terms is defined by recursion on the type $`A`:

$$`\begin{aligned}
\mathrm{Good}_{\mathsf{bool}}(t)&\iff t\longrightarrow^* b\ \text{for some literal}\ b\\
\mathrm{Good}_{A\to B}(t)&\iff t\ \text{halts, and}\ \mathrm{Good}_B(t\,a)\ \text{for every value}\ a\ \text{with}\ \mathrm{Good}_A(a).
\end{aligned}`

The recursion is on the type, not on the term. The term $`t\,a` in the second clause is larger than $`t`, but its predicate is $`\mathrm{Good}_B`, and $`B` is a smaller type than $`A\to B`. The arrow clause quantifies only over good *values* $`a`. Under call by value a function receives its argument only after the argument has reached a value, so this is the only case the proof will need.

```lean
def Good : Ty → Tm → Prop
  | .bool, t => ∃ b, Steps t (.lit b)
  | .arr A B, t =>
    Halts t ∧ ∀ a, Value a → Good A a → Good B (.app t a)
```

*Lemma 13.1 (Good terms halt).* If $`\mathrm{Good}_A(t)`, then $`t` halts.

*Proof.* By cases on $`A`. For $`\mathsf{bool}`, a literal is a value. For an arrow type, halting is the first component of the definition. $`\square`

```lean
private theorem halts_of_good (h : Good A t) : Halts t := by
  cases A with
  | bool => obtain ⟨b, ss⟩ := h; exact ⟨_, ss, .lit⟩
  | arr => exact h.1
```

Paths can be joined, and a congruence rule lifts a path of a subterm to a path of the whole term. For instance, E-App1 lifts $`t\longrightarrow^* u` to $`t\,a\longrightarrow^* u\,a`.

```lean
private theorem appendSteps (h : Steps t u) (k : Steps u v) :
    Steps t v := by
  induction h with
  | refl => exact k
  | next s _ ih => exact .next s (ih k)

private theorem mapSteps {F : Tm → Tm}
    (rule : ∀ {x y}, Step x y → Step (F x) (F y))
    (h : Steps t u) : Steps (F t) (F u) := by
  induction h with
  | refl => exact .refl
  | next s _ ih => exact .next (rule s) ih
```

*Lemma 13.2 (Backward closure).* If $`t\longrightarrow^* u` and $`\mathrm{Good}_A(u)`, then $`\mathrm{Good}_A(t)`.

*Proof.* By induction on $`A`, for all $`t` and $`u`. For $`\mathsf{bool}`, prepend the path $`t\longrightarrow^* u` to the path from $`u` to a literal. For $`A\to B`, the same prepending shows that $`t` halts. For a good value $`a`, E-App1 lifts the path to $`t\,a\longrightarrow^* u\,a`, and the induction hypothesis for $`B` carries $`\mathrm{Good}_B(u\,a)` back to $`t\,a`. $`\square`

```lean
private theorem backward (h : Steps t u) (g : Good A u) :
    Good A t := by
  induction A generalizing t u with
  | bool => obtain ⟨b, k⟩ := g; exact ⟨b, appendSteps h k⟩
  | arr A B _ ih =>
    obtain ⟨⟨v, k, hv⟩, app⟩ := g
    exact ⟨⟨v, appendSteps h k, hv⟩, fun a va ga =>
      ih (mapSteps (F := fun x => .app x a) Step.fn h)
        (app a va ga)⟩
```

The converse direction needs determinism. If $`t` reaches a value along some path and $`t\longrightarrow u`, the path must pass through $`u`, because $`u` is the only next term of $`t`. The proof of determinism for the full relation is the one of Theorem 7.3, with three more rules. A value does not step, which plays the role of Lemma 7.1.

```lean
private theorem valueStops (v : Value t) (s : Step t u) :
    False := by
  cases v <;> cases s

private theorem step_unique (s : Step t u) (k : Step t v) :
    u = v := by
  induction s generalizing v <;> cases k <;> first
    | rfl
    | solve_by_elim [congrArg, valueStops, False.elim,
        Value.lam, Value.lit]
    | grind [valueStops, Value.lam, Value.lit]
```

*Lemma 13.3 (Forward closure).* If $`\mathrm{Good}_A(t)` and $`t\longrightarrow^* u`, then $`\mathrm{Good}_A(u)`.

*Proof.* It suffices to treat one step $`t\longrightarrow u` and then induct on the path. If $`t\longrightarrow^* v` with $`v` a value, the path is not empty, since a value does not step, and by determinism its first step goes to $`u`. So $`u\longrightarrow^* v`. Now induct on $`A`. For $`\mathsf{bool}` this gives the path from $`u` to the literal. For $`A\to B` it shows that $`u` halts, and for a good value $`a`, the step $`t\,a\longrightarrow u\,a` by E-App1 and the induction hypothesis for $`B` carry $`\mathrm{Good}_B(t\,a)` to $`u\,a`. $`\square`

```lean
private theorem afterStep (g : Good A t) (s : Step t u) :
    Good A u := by
  have tail : ∀ {t u v}, Step t u → Steps t v → Value v →
      Steps u v := by
    intro t u v h k vval; cases k with
    | refl => exact (valueStops vval h).elim
    | next first rest => cases step_unique h first; exact rest
  induction A generalizing t u with
  | bool => obtain ⟨b,k⟩ := g; exact ⟨b, tail s k .lit⟩
  | arr A B _ ih =>
    obtain ⟨⟨v,k,vv⟩, app⟩ := g
    exact ⟨⟨v, tail s k vv, vv⟩,
      fun a va ga => ih (app a va ga) (.fn s)⟩

private theorem afterSteps (g : Good A t) (s : Steps t u) :
    Good A u := by
  induction s with
  | refl => exact g
  | next k _ ih => exact ih (afterStep g k)
```

# Substitution lemmas
%%%
tag := "ch13-s3"
%%%

The fundamental theorem applies a substitution $`\sigma` to a whole term. In the case of an abstraction $`\lambda{:}A.\,b`, the result is $`\lambda{:}A.\,b[{\Uparrow}\sigma]`, and applying it to a value $`a` reduces by β to $`b[{\Uparrow}\sigma][\sigma_a]`. The induction hypothesis for the body speaks about one substitution applied to $`b`. We need to see the two substitutions as one.

*Definition 13.3 (Extension).* For a term $`a` and a substitution $`\sigma`, the substitution $`a\cdot\sigma` sends $`0` to $`a` and $`i+1` to $`\sigma(i)`.

*Lemma 13.4 (Substitution under a binder).* For all terms $`b,a` and every substitution $`\sigma`,

$$`b[{\Uparrow}\sigma][\sigma_a]=b[a\cdot\sigma].`

The proof uses the composition laws of renaming and substitution mentioned at the end of Chapter 8. Each is proved by structural induction on the term, after a lemma about the lifted operations. Composing two renamings gives a renaming, a substitution after a renaming is a substitution, a renaming after a substitution is a substitution, two substitutions compose, and the identity substitution $`\#i\mapsto\#i` changes nothing. With these laws, Lemma 13.4 reduces to a computation at each index. At index $`0` both sides give $`a`. At index $`i+1` the left side gives $`\sigma(i)\langle\mathsf{succ}\rangle[\sigma_a]`, and the shift followed by $`\sigma_a` is the identity substitution, so this is $`\sigma(i)`.

```lean
private theorem liftRen_comp (ρ τ : Nat → Nat) :
    liftRen τ ∘ liftRen ρ = liftRen (τ ∘ ρ) := by
  funext i; cases i <;> rfl

private theorem rename_comp (t : Tm) (ρ τ : Nat → Nat) :
    rename τ (rename ρ t) = rename (τ ∘ ρ) t := by
  induction t generalizing ρ τ <;>
    simp_all [rename, liftRen_comp]

private theorem subst_rename (t : Tm) (ρ : Nat → Nat)
    (σ : Nat → Tm) :
    subst σ (rename ρ t) = subst (σ ∘ ρ) t := by
  have lift : ∀ ρ σ,
      liftSub σ ∘ liftRen ρ = liftSub (σ ∘ ρ) := by
    intro r s; funext i; cases i <;> rfl
  induction t generalizing ρ σ <;> simp_all [subst, rename]

private theorem rename_subst (t : Tm) (σ : Nat → Tm)
    (ρ : Nat → Nat) :
    rename ρ (subst σ t) = subst (rename ρ ∘ σ) t := by
  have lift : ∀ r s, rename (liftRen r) ∘ liftSub s =
      liftSub (rename r ∘ s) := by
    intro r s; funext i; cases i with
    | zero => rfl
    | succ i =>
      change rename _ (rename _ _) = rename _ (rename _ _)
      simp only [rename_comp]; rfl
  induction t generalizing ρ σ <;> simp_all [subst, rename]

private theorem subst_comp (t : Tm) (σ τ : Nat → Tm) :
    subst τ (subst σ t) = subst (subst τ ∘ σ) t := by
  have lift : ∀ s r, subst (liftSub r) ∘ liftSub s =
      liftSub (subst r ∘ s) := by
    intro s r; funext i; cases i with
    | zero => rfl
    | succ i =>
      change subst _ (rename _ _) = rename _ (subst _ _)
      rw [subst_rename, rename_subst]; rfl
  induction t generalizing σ τ <;> simp_all [subst]

private theorem subst_id (t : Tm) : subst Tm.var t = t := by
  have lift : liftSub Tm.var = Tm.var := by
    funext i; cases i <;> rfl
  induction t <;> simp_all [subst]
```

```lean
private def extend (a : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => a
  | i+1 => σ i

private theorem plug_lift (b a : Tm) (σ : Nat → Tm) :
    subst (plug a) (subst (liftSub σ) b)
      = subst (extend a σ) b := by
  rw [subst_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change subst (plug a) (rename Nat.succ (σ i)) = σ i
    rw [subst_rename]
    exact subst_id _
```

# The fundamental theorem
%%%
tag := "ch13-s4"
%%%

*Theorem 13.5 (Fundamental theorem).* Suppose $`\Gamma\vdash t:A`, and let $`\sigma` be a substitution with $`\mathrm{Good}_T(\sigma(i))` whenever $`\Gamma(i)=T`. Then $`\mathrm{Good}_A(t[\sigma])`.

*Proof.* By induction on the derivation of $`\Gamma\vdash t:A`, for all $`\sigma`. The substitution is part of the induction property, because the case T-Abs uses the hypothesis for the body with an extended substitution.

*Case T-Var.* $`t[\sigma]=\sigma(i)`, which is good by the assumption on $`\sigma`.

*Case T-Lit.* A literal reaches itself by the empty path.

*Case T-If.* By the induction hypothesis the condition $`t_1[\sigma]` reaches a literal $`b`. E-If lifts this path to the whole conditional, which then takes one more step by E-IfTrue or E-IfFalse to the branch selected by $`b`. That branch is good by its induction hypothesis, and backward closure (Lemma 13.2) carries goodness back along the whole path.

*Case T-App.* By the induction hypotheses $`t_1[\sigma]` is good at $`A\to B` and $`t_2[\sigma]` is good at $`A`. By Lemma 13.1 the argument reaches a value $`v`, and by forward closure (Lemma 13.3) $`v` is good. The function reaches a value $`f`, which is also good. The definition of $`\mathrm{Good}_{A\to B}` applied to $`f` and $`v` gives $`\mathrm{Good}_B(f\,v)`. Finally $`t_1[\sigma]\,t_2[\sigma]\longrightarrow^* f\,t_2[\sigma]\longrightarrow^* f\,v` by E-App1 and E-App2, and backward closure gives $`\mathrm{Good}_B(t_1[\sigma]\,t_2[\sigma])`.

*Case T-Abs.* Here $`t[\sigma]=\lambda{:}A.\,b[{\Uparrow}\sigma]` is a value, so it halts by the empty path. Let $`a` be a good value of type $`A`. By E-AppAbs, $`(\lambda{:}A.\,b[{\Uparrow}\sigma])\,a\longrightarrow b[{\Uparrow}\sigma][\sigma_a]`, which equals $`b[a\cdot\sigma]` by Lemma 13.4. The substitution $`a\cdot\sigma` satisfies the assumption for the context $`A::\Gamma`: index $`0` goes to the good term $`a`, and index $`i+1` to $`\sigma(i)`. The induction hypothesis for the premise $`A::\Gamma\vdash b:B` gives $`\mathrm{Good}_B(b[a\cdot\sigma])`, and backward closure gives $`\mathrm{Good}_B((\lambda{:}A.\,b[{\Uparrow}\sigma])\,a)`. $`\square`

The application case is where the strengthened induction property pays off. The induction hypothesis for the function is no longer only "it reaches a value", but includes what happens when that value is applied to a good argument.

*Corollary 13.6 (Normalization).* If $`[]\vdash t:A`, then $`t` halts.

*Proof.* Apply Theorem 13.5 with the identity substitution $`\#i\mapsto\#i`. The condition on $`\sigma` is vacuous in the empty context. The theorem gives $`\mathrm{Good}_A(t[\mathrm{id}])`, and $`t[\mathrm{id}]=t`. Lemma 13.1 concludes. $`\square`

# Exercises
%%%
tag := "ch13-s5"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a proof and keep the declaration header as it is. All definitions and lemmas of §§13.1–13.3 are available.

*13.1.* Prove Theorem 13.5. The substitution `σ` fills an arbitrary context with good terms. In the conditional case, follow the literal that the condition reaches. In the application case, first join the paths of the function and of the argument. In the abstraction case, use `extend` to put the argument just received at index $`0`, and `plug_lift` to match the result of β-reduction.

```lean -keep
theorem fundamental (h : HasType Γ t A) (σ : Nat → Tm)
    (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) :
    Good A (subst σ t) := by
  sorry
```

:::disclosure
Hint

`afterSteps` carries `Good` forward along a path, and `backward` carries it backward. In the application case you need both: forward to the values of the function and the argument, backward to the original application.
:::

*13.2.* Prove Corollary 13.6 by specializing Exercise 13.1 to the empty context.

```lean -keep
theorem normalize (h : HasType [] t A) :
    ∃ v, Steps t v ∧ Value v := by
  sorry
```

*13.3.* The literal $`\mathsf{true}` is already a value. Does the conclusion of normalization still require a path? Specialize normalization to this literal.

```lean -keep
theorem literalHalts : ∃ v, Steps (.lit true) v ∧ Value v := by
  sorry
```

*13.4.* How many steps does an abstraction need to reach a value when its body contains a redex?

:::disclosure
Hint

Take `Steps.refl`, so that the start and the end of the path coincide, and look up in `Value.lam` which premise is required about the body.
:::

# Solutions and Further Reading
%%%
tag := "ch13-s6"
number := false
%%%

*13.1.* The cases follow the proof of Theorem 13.5. In the conditional case, `mapSteps` lifts the path of the condition with `Step.ifCond`, and one more step selects the branch. In the application case, the argument's path and the function's path are lifted with `Step.arg` and `Step.fn`. In the abstraction case, `plug_lift` rewrites the result of β-reduction to `subst (extend a σ) b`.

```lean
theorem fundamental (h : HasType Γ t A) (σ : Nat → Tm)
    (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) :
    Good A (subst σ t) := by
  induction h generalizing σ with
  | var look => exact env look
  | lit => exact ⟨_, .refl⟩
  | ite _ _ _ ic iy ineg =>
    obtain ⟨b,k⟩ := ic σ env
    apply backward
      (mapSteps (F := fun c => .ite c _ _) Step.ifCond k)
    cases b with
    | true => exact backward (.next .ifTrue .refl) (iy σ env)
    | false => exact backward (.next .ifFalse .refl) (ineg σ env)
  | app _ _ ih ik =>
    have arg := ik σ env
    obtain ⟨v,k,vv⟩ := halts_of_good arg
    obtain ⟨⟨f,j,vf⟩,_⟩ := ih σ env
    have gf := afterSteps (ih σ env) j
    exact backward (mapSteps (F := fun x => .app x _) Step.fn j)
      (backward (mapSteps (F := fun x => .app f x) (Step.arg vf) k)
        (gf.2 v vv (afterSteps arg k)))
  | lam body ih =>
    refine ⟨⟨_, .refl, .lam⟩, ?_⟩
    intro a va ga
    apply backward (.next (.beta va) .refl)
    rw [plug_lift]
    apply ih
    intro i T look
    cases i with
    | zero => simp at look; cases look; exact ga
    | succ i => exact env look
```

*13.2.* In the empty context every lookup fails, so the condition on the identity substitution `Tm.var` holds vacuously. `subst_id` removes the substitution, and Lemma 13.1 turns goodness into halting.

```lean
theorem normalize (h : HasType [] t A) :
    ∃ v, Steps t v ∧ Value v := by
  have g := fundamental h Tm.var (by intro i T look; simp at look)
  rw [subst_id] at g
  exact halts_of_good g
```

*13.3.* A path of length $`0` is allowed. The witness is the literal $`\mathsf{true}` itself, by `Steps.refl` and `Value.lit`.

```lean
theorem literalHalts : ∃ v, Steps (.lit true) v ∧ Value v :=
  normalize (HasType.lit (b := true))
```

The path of length $`0` can also be given directly.

```lean
example : ∃ v, Steps (.lit true) v ∧ Value v := by
  exact ⟨_, Steps.refl, Value.lit⟩
```

*13.4.* Zero steps. `Value.lam` has no premise about the body, so an abstraction is a value at the start of the empty path. The goal of this chapter is weak normalization for the value-first strategy, not full normalization of bodies. Chapter 14 adds one more kind of abstraction, over types.

The open variable of Example 13.2 does not halt. The main results read as follows.

```lean
example : ¬ Halts (.var 0) := by
  rintro ⟨_, ss, v⟩
  cases ss with
  | refl => cases v
  | next s _ => cases s

example (h : HasType [] t A) : ∃ v, Steps t v ∧ Value v :=
  normalize h

example (h : HasType Γ t A) (σ : Nat → Tm)
    (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) :
    Good A (subst σ t) :=
  fundamental h σ env

end STLC
```

*Further reading · Two versions of the relation.* Mimram §4.2.5 proves weak normalization for call by value with sets $`R_A` of closed terms. A term belongs to $`R_A` only if it has type $`A` in the empty context, and the arrow clause quantifies over all terms of $`R_A`. Here typing is not part of $`\mathrm{Good}_A`; it is a hypothesis of the fundamental theorem. The arrow clause quantifies only over good values, because under call by value an argument is used only after it has reached a value. The substitution $`\sigma` that fills the context requires $`\mathrm{Good}_T(\sigma(i))` for each entry $`\Gamma(i)=T`. TAPL §12.1 proves the same theorem for the simply typed lambda calculus with a relation $`R_T` and closing substitutions.

*Further reading · Strong normalization.* Mimram §4.2 first proves strong normalization for full β-reduction with reducibility candidates, a more elaborate version of the same idea. Every reduction sequence from a typed term is finite, whatever redex is chosen at each step. For the deterministic strategy of this chapter there is only one reduction sequence, and halting suffices.

# Sources and Formalization
%%%
tag := "ch13-s7"
number := false
%%%

The logical relation and the fundamental theorem follow the proof of weak normalization for call by value in Mimram, *Program = Proof* (edition of 2026-12-03), §4.2.5, and in TAPL §12.1, adapted to the value-first strategy of Chapter 11 and to de Bruijn substitutions. [Mimram, §4.2.5, p. 193](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf)

* *Definitions 13.1 and 13.2.* Mimram §4.2.5 and TAPL §12.1, reformulated without typing in the relation. Checked in Lean.
* *Lemmas 13.1–13.3.* Mimram Lemmas 4.2.5.4–4.2.5.6 and TAPL §12.1, for this relation. Checked in Lean.
* *Definition 13.3 and Lemma 13.4.* Formulated in this book. Checked in Lean.
* *Theorem 13.5.* Mimram Lemma 4.2.5.7 (adequacy); TAPL §12.1. Checked in Lean (Exercise 13.1).
* *Corollary 13.6.* Mimram Theorem 4.2.5.8; TAPL §12.1. Checked in Lean (Exercises 13.2 and 13.3).
* *Examples 13.1 and 13.2.* Formulated in this book. Checked in Lean.
