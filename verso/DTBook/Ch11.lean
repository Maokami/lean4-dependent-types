import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch10
import DTBook.Demo.Ch11Safety
import DTBook.Demo.Ch11Comparison

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Confluence and Safety for the Dependent Language" =>

%%%
tag := "ch11"
file := "chapter-11"
number := false
%%%

:::chapterGuide
*In this chapter.* Prove confluence of conversion via Takahashi's parallel reduction and complete development, derive head separation and constructor injectivity, establish progress and preservation for the full dependent language, and connect successful type checking to runtime safety and certified non-convertibility.

*Prerequisites.* [Conversion](chapter-04/index.html), [checker soundness](chapter-09/index.html), and [natural number elimination](chapter-10/index.html).

*Next.* Consult the [bilingual glossary](glossary/index.html), [sources and licenses](sources/index.html), and [complete Lean 4 proof modules](lean/index.html).
:::

*Lean 4* · [DTBook.Demo.Ch11](lean/Ch11.html) · [DTBook.Demo.Ch11Safety](lean/Ch11Safety.html) · [DTBook.Demo.Ch11Comparison](lean/Ch11Comparison.html) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [parallel reduction](glossary/index.html#term-parallel-reduction)
  * `Par t u` ($`t \Rightarrow u`)
  * Relation contracting any subset of visible redexes across subterms and binders in one step
  * [§11.3](chapter-11/index.html#ch11-v2-s3)
*
  * [complete development](glossary/index.html#term-complete-development)
  * `cd t`
  * Total function contracting every visible redex of $`t` at once to close the diamond in one step
  * [§11.4](chapter-11/index.html#ch11-v2-s4)
*
  * [confluence](glossary/index.html#term-confluence)
  * `conv_iff_join`
  * Church–Rosser theorem equating symmetric conversion $`a \equiv b` with joinability $`a \Rightarrow^* w \Leftarrow^* b`
  * [§11.5](chapter-11/index.html#ch11-v2-s5)
*
  * [injectivity](glossary/index.html#term-injectivity)
  * `Conv.pi_inj`
  * Consequence of confluence recovering component conversions ($`A \equiv C \land B \equiv D`) from $`\Pi x{:}A.\,B \equiv \Pi x{:}C.\,D`
  * [§11.5](chapter-11/index.html#ch11-v2-s5)
*
  * [progress](glossary/index.html#term-progress)
  * `Dep.progress`
  * Every closed well-typed dependent expression is already a value or takes a call-by-value step
  * [§11.6](chapter-11/index.html#ch11-v2-s6)
*
  * [preservation](glossary/index.html#term-preservation)
  * `Dep.preservation`
  * Every call-by-value step in a well-formed context preserves the original dependent type
  * [§11.7](chapter-11/index.html#ch11-v2-s7)
:::

What stops a Boolean reply from being used as a function after its type computes? Because a conditional type such as $`T(b)` changes its outer constructor as $`b` reduces, comparing outermost constructors before reduction is unsound, while symmetric conversion $`A \equiv B` permits equations to be read *backwards* and chained through arbitrary detours. In Chapters 4–10 every negative claim—that $`\mathsf{Bool} \not\equiv \mathsf{Bool} \to \mathsf{Bool}`, that $`\mathsf{Bool} \not\equiv \mathsf{U}_0`, that convertible products have convertible domains and codomains—pointed forward to one missing keystone. Here we place that keystone: we join arbitrary parallel reductions at a common reduct, derive constructor separation and injectivity, prove dependent progress and preservation, and close the book's guarantee chain from `check fuel [] t A = .ok ()` to runtime execution safety.

# 11.1 Why Head Constructors Need a Proof
%%%
tag := "ch11-v2-s1"
number := false
%%%

In Chapter 5, an immediate-mode reply at $`T(\mathsf{true})` has type $`\mathsf{Bool}` by conversion, whereas a query-mode reply at $`T(\mathsf{false})` has type $`\mathsf{Bool} \to \mathsf{Bool}`. If $`\mathsf{Bool}` and $`\mathsf{Bool} \to \mathsf{Bool}` were convertible, `Has.conv` would place the literal $`\mathsf{true}` in function position and $`\mathsf{true}\ \mathsf{true}` would get stuck at runtime. Why is it nontrivial to prove $`\mathsf{Bool} \not\equiv \mathsf{Bool} \to \mathsf{Bool}`? Because `Conv` includes `Conv.symm` and `Conv.trans`: a hypothetical derivation could expand $`\mathsf{Bool}` backwards into a towering nest of β-redexes, conditionals, projections, and `natrec` calls before contracting forward again.

To rule out every such zigzag chain at once, we replace bidirectional equations with *forward* multi-step paths $`a \Rightarrow^* w` and $`b \Rightarrow^* w` meeting at a common expression $`w`. Once we prove that $`a \equiv b` holds if and only if $`a` and $`b` join at some $`w`, any two visible type constructors (`Bool`, `Π`, `Σ`, `Id`, `Nat`, `Unit`, `Empty`, `Uᵢ`) can never be convertible unless they are the same head constructor—because forward reduction never changes a visible type head!

Readers following the older chapter address for progress and preservation in the simple language can find those results in [Section 3.4](chapter-03/index.html#ch03-v2-s4) and [Section 3.5](chapter-03/index.html#ch03-v2-s5).

# 11.2 Forward Reduction and Execution
%%%
tag := "ch11-v2-s2"
number := false
%%%

Why not prove confluence directly for call-by-value execution `Step` ($`\to_v`)? Because `Conv` computes in places where `Step` refuses to move: under `λ` and `Π` binders, inside branches of an open conditional, and at non-value arguments. Even on closed terms without binders, conversion equations fire earlier than call-by-value steps.

Consider a predecessor eliminator `delayedPred = natrec[z. Nat] 0 (k r. k) (S (0 : Nat))` applied to the successor of an annotated zero. In `Conv`, `Conv.natrecSucc` immediately extracts the annotated predecessor `(0 : Nat)` without waiting for the annotation to vanish. In call-by-value `Step`, however, `Step.natrecSucc` requires the predecessor inside `S` to be a `Value`, and `(0 : Nat)` is *not* a value! Execution must first erase the inner annotation via `Step.natrecArg (Step.succArg Step.annErase)`:

```lean
namespace Dep.Ch11Text
open Check NatExamples

def delayedPred : E :=
  .natrec .nat .zero (.var 1) (.succ (.ann .zero .nat))

example : Conv delayedPred (.ann .zero .nat) := .natrecSucc

example : Step delayedPred
    (.natrec .nat .zero (.var 1) (.succ .zero)) :=
  .natrecArg (.succArg .annErase)

example : ¬ Step delayedPred (.ann .zero .nat) := by
  intro h
  cases h with
  | natrecSucc v => cases v
```

The first declaration needs neither typing nor a value premise. The third proof inverts `Step`: the only root rule is `natrecSucc v`, and `cases v` closes the goal because `Value` has no constructor for `E.ann`. Conversely, every execution step `Step t u` *is* a valid forward conversion step (`Step.conv`), so proving confluence for unrestricted forward reduction covers both type-level computation and runtime steps.

# 11.3 Parallel Reduction and Substitution
%%%
tag := "ch11-v2-s3"
number := false
%%%

Even unrestricted *single-step* reduction fails the one-step diamond property when a β-step duplicates its argument: if $`a \to a'`, contracting $`(\lambda x.\,\langle x, x\rangle)\,a` at the root yields $`\langle a, a\rangle`, which then needs *two* steps rather than one to reach $`\langle a', a'\rangle`. Tait and Martin-Löf solved this by introducing *parallel reduction*, written $`t \Rightarrow u` (`Par t u`), which contracts any number of non-overlapping redexes simultaneously in a single step.

Every constructor has a congruence rule in `Par` that reduces all of its children in parallel—including under binders—and every computation equation has a root rule that contracts the redex while reducing its surviving parts in parallel. Because every congruence rule allows zero redexes to be contracted, reflexivity `Par.rfl` ($`t \Rightarrow t`) holds for every expression, and `Par.conv` turns every parallel step into a `Conv` derivation.

*Proof strategy (`Par.sub`).* For the β overlap where $`b \Rightarrow b'` and $`a \Rightarrow a'`, contracting the outer application together with those inner reductions produces $`b'[a'/x]`, whereas contracting only the outer β produces $`b[a/x]`. Joining them requires the parallel substitution lemma: if $`b \Rightarrow b'` and $`\sigma(i) \Rightarrow \sigma'(i)` for every index $`i`, then $`b[\sigma] \Rightarrow b'[\sigma']`. Prove this by structural induction on $`b \Rightarrow b'`, generalizing over $`\sigma` and $`\sigma'`; when crossing a binder, `lift` keeps `#0` fixed (`#0 ⇒ #0`) and shifts each `σ(i) ⇒ σ'(i)` by `ren Nat.succ`. Crossing the two-binder `natrec` step applies `lift` twice so that both `#0` (recursive result) and `#1` (predecessor) remain protected:

```lean
example (b : Par t u) (a : Par x y) :
    Par (inst t x) (inst u y) := b.inst a

example : lift (single .zero) 1 = .zero := rfl

example : lift (lift (single .zero)) 1 = .var 1 := rfl
```

In the two-binder step, index `1` names the bound predecessor `k`. Lifting only once would erroneously replace `k` with `.zero`; lifting twice preserves `.var 1`.

*Table 11.1 (Four reduction and conversion relations in Part 4).*

:::table +header
*
  * Relation
  * Notation & Lean name
  * Direction & scope
  * Key structural theorem
*
  * Call-by-value step
  * $`t \to_v u` (`Step t u`)
  * Forward, outer evaluation positions, value-guarded
  * `progress` & `preservation`
*
  * Parallel reduction
  * $`t \Rightarrow u` (`Par t u`)
  * Forward, simultaneous anywhere (under binders, open terms)
  * `Par.triangle` ($`u \Rightarrow \mathrm{cd}(t)`)
*
  * Multi-step parallel path
  * $`t \Rightarrow^* u` (`ParStar t u`)
  * Reflexive-transitive closure of `Par`
  * `ParStar.confluent`
*
  * Definitional conversion
  * $`a \equiv b` (`Conv a b`)
  * Symmetric equivalence closure of equations + congruences
  * `conv_iff_join` ($`a \equiv b \iff \mathrm{Join}\ a\ b`)
:::

# 11.4 Complete Development and the Diamond
%%%
tag := "ch11-v2-s4"
number := false
%%%

Trace a concrete overlap on `call = (λx. x) (0 : Nat)`. From `call`, parallel reduction can make two different partial choices:
1. `callRoot` contracts only the outer β-redex and leaves the argument untouched, stepping `call ⇒ (0 : Nat)`.
2. `callInside` keeps the outer application and erases the inner annotation, stepping `call ⇒ (λx. x) 0`.

One more parallel step reunites both branches at `0`: erasing the remaining annotation sends `(0 : Nat) ⇒ 0`, while firing β sends `(λx. x) 0 ⇒ 0`:

```lean
def call : E := .app (.lam (.var 0)) (.ann .zero .nat)
def onlyArg : E := .app (.lam (.var 0)) .zero

theorem callRoot : Par call (.ann .zero .nat) :=
  .beta .var (Par.rfl _)

theorem callInside : Par call onlyArg :=
  .app (.lam .var) (.annErase .zero)

example : Par (.ann .zero .nat) .zero ∧ Par onlyArg .zero :=
  ⟨.annErase .zero, .beta .var .zero⟩

example : cd call = .zero := rfl
```

*Worked trace: why a duplicating β-overlap breaks the single-step diamond and how `Par` + `cd` close it in one step.* In `call` above, the body `#0` used its parameter linearly. Now consider `dupCall = (λx. ⟨x, x⟩) ((λy. y) true)`, where the outer λ duplicates its argument into both components of a pair. Contracting only the outer β-redex steps `dupCall ⇒ ⟨(λy. y) true, (λy. y) true⟩`, duplicating the uncontracted inner redex so that single-step reduction needs *two* sequential steps to reach `⟨true, true⟩`, whereas contracting only the inner β-redex steps `dupCall ⇒ (λx. ⟨x, x⟩) true`. Complete development `cd dupCall` contracts *both* visible β-redexes simultaneously to `⟨true, true⟩`, and `Par.pair` reunites the duplicated branch in a *single* parallel step by firing `.beta` in both components at once:

```lean -keep
def idTrue : E := .app (.lam (.var 0)) (.lit true)
def dupCall : E :=
  .app (.lam (.pair (.var 0) (.var 0))) idTrue

example : cd dupCall = .pair (.lit true) (.lit true) := rfl

example :
    Par dupCall (.pair idTrue idTrue) ∧
    Par (.pair idTrue idTrue) (cd dupCall) ∧
    Par dupCall
      (.app (.lam (.pair (.var 0) (.var 0))) (.lit true)) ∧
    Par (.app (.lam (.pair (.var 0) (.var 0))) (.lit true))
      (cd dupCall) :=
  ⟨.beta (.pair .var .var) (Par.rfl _),
   .pair (.beta .var .lit) (.beta .var .lit),
   .app (.lam (.pair .var .var)) (.beta .var .lit),
   .beta (.pair .var .var) .lit⟩
```

Masako Takahashi observed that the common destination need not merely *exist*—it can be computed deterministically from the source expression $`t` alone! Define the *complete development* `cd t` by structural recursion on $`t`: whenever $`t` has a visible redex at its root (such as `(λx. b) a`, `if true then t else e`, `fst ⟨a, b⟩`, `transport[P] (refl a) r`, `(t : A)`, or `natrec` on `0` or `S k`), `cd` contracts that root redex using the recursively computed `cd` of its subterms; otherwise `cd` maps over the children of $`t`.

*Proof strategy (`Par.triangle` and `Par.diamond`).* Instead of proving $`\forall u\ v,\ t \Rightarrow u \to t \Rightarrow v \to \exists w,\ u \Rightarrow w \land v \Rightarrow w` by quadratic case analysis on pairs of reductions, prove Takahashi's single-argument *triangle theorem*: for every $`t \Rightarrow u`, we have $`u \Rightarrow \mathrm{cd}(t)`. Induct on $`t` (inspecting two levels for root redexes like `.app (.lam b) a`) and apply `Par.inst` / `Par.inst2` when a root redex fires in `cd t` while `t ⇒ u` used congruence. Applying `triangle` twice—once to $`t \Rightarrow u` and once to $`t \Rightarrow v`—closes the one-step diamond at the single deterministic target $`w = \mathrm{cd}(t)`! Note that `cd` contracts only *currently visible* redexes, not newly created ones:

```lean
example : cd (.natrec .nat .zero (.var 0) (.succ .zero)) =
    .natrec .nat .zero (.var 0) .zero := rfl

example (p : Par t u) : Par u (cd t) := p.triangle
```

:::figureDiagram "ch11-confluence-diamond"
Interactive Takahashi diamond on `call = (λx. x) (0 : Nat)`: step through `callRoot`, `callInside`, and the `cd(t)` triangle closing `Conv ↔ Join` and `Π`-injectivity.
:::

# 11.5 Confluence, Separation and Injectivity
%%%
tag := "ch11-v2-s5"
number := false
%%%

*Theorem 11.1 (Confluence).* Write $`t \Rightarrow^* u` (`ParStar t u`) for a finite sequence of parallel reduction steps.
1. Any two parallel paths $`t \Rightarrow^* u` and $`t \Rightarrow^* v` from a common source meet at some $`w` with $`u \Rightarrow^* w` and $`v \Rightarrow^* w` (`ParStar.confluent`).
2. Two expressions are definitionally convertible ($`a \equiv b`) if and only if they have a common parallel reduct ($`\exists w,\ a \Rightarrow^* w \land b \Rightarrow^* w`, `conv_iff_join`).

*Proof strategy.* Tile the one-step diamond into a strip lemma (`Par.strip`: one step $`t \Rightarrow u` against a path $`t \Rightarrow^* v` meets at $`w` in $`u \Rightarrow^* w` and one step $`v \Rightarrow w`), then induct on the first path to get `ParStar.confluent`. Confluence makes `Join a b` ($`\exists w,\ a \Rightarrow^* w \land b \Rightarrow^* w`) transitive (`Join.trans`), so structural induction on `Conv a b` maps every computation equation, congruence, symmetry, and transitivity step into `Join` (`Conv.join`), while `Join.conv` reads the two forward paths back as `Conv.trans ha.conv (.symm hb.conv)`.

```lean
example (p : ParStar t u) (q : ParStar t v) :
    ∃ w, ParStar u w ∧ ParStar v w := p.confluent q

example : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w :=
  conv_iff_join
```

:::disclosure
Lean 4 formalization · `Dep.conv_iff_join`

The companion module `DTBook.Demo.Ch11` proves `Par.strip`, `ParStar.confluent`, `conv_iff_join`, head separation `Conv.separation`, and constructor injectivity (`Conv.pi_inj`, `Conv.sigma_inj`, `Conv.id_inj`). [View full proof](lean/Ch11.html#conv_iff_join).
:::

*Corollary 11.2 (Separation and injectivity).*
1. Distinct visible type heads (`Uᵢ`, `Bool`, `Π`, `Σ`, `Id`, `Nat`, `Unit`, `Empty`) are never convertible (`Conv.separation`), and $`\mathsf{U}_i \equiv \mathsf{U}_j \implies i = j` (`Conv.univ_inj`).
2. Type constructors with components are injective under conversion: $`\Pi x{:}A.\,B \equiv \Pi x{:}C.\,D \implies A \equiv C \land B \equiv D` (`Conv.pi_inj`), and analogously for `Σ`, `Id`, and `S`.

*Proof strategy.* No rule of `Par` contracts a visible type constructor at the root, so `ParStar.form_eq` preserves its `Form` tag along every forward path. If `Conv a b` holds for two visible type heads, `conv_iff_join` yields a common reduct `w` carrying *both* tags, forcing the tags (and universe levels) to coincide. For two products `.pi A B` and `.pi C D`, path inversion `ParStar.pi_inv` forces `w = .pi W₁ W₂` with component paths joining `A` to `C` at `W₁` and `B` to `D` at `W₂`.

```lean
example (h : Conv .bool (.univ i)) : False := by
  cases h.separation (k := .bool) (l := .univ i) rfl rfl

example (h : Conv (.pi A B) (.pi C D)) : Conv A C ∧ Conv B D :=
  h.pi_inj
```

# 11.6 Canonical Forms and Progress
%%%
tag := "ch11-v2-s6"
number := false
%%%

With head separation in hand, canonical forms finally extend from Part 1 to dependent types where derivations may end in arbitrarily many `Has.conv` rules!

*Theorem 11.3 (Progress).* For every closed well-typed expression (`Has [] t A`), either `Value t` holds or there exists `u` such that `Step t u`.

*Proof strategy.* First prove `Has.value_form`: by induction on `Has Γ t A`, any `Value t` has a natural type `X` convertible to `A` whose visible `Form` matches `Canonical k t` (a type value for `Uᵢ`, a literal for `Bool`, a `λ` for `Π`, a value pair for `Σ`, `refl v` for `Id`, `0` or `S v` for `Nat`, `tt` for `Unit`, and *no* value for `Empty`). Combining `value_form` with `Conv.separation` gives `Has.canonical`. Then prove `progress` by induction on `Has Γ t A` with `Γ = []`: variables are impossible in `[]`, formations and introductions (once subterms step to values) are values, and every elimination on canonical values fires its computation rule (`Step.beta`, `Step.iteTrue`/`False`, `Step.elimTrue`/`False`, `Step.fstPair`/`sndPair`, `Step.transportRefl`, `Step.natrecZero`/`Succ`, while `absurd` on a value is vacuously closed because `Empty` has no canonical value!).

```lean
example (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    Canonical .pi t := h.canonical v c rfl

example (h : Has [] t A) : Value t ∨ ∃ u, Step t u :=
  progress h
```

# 11.7 Preservation at Dependent Types
%%%
tag := "ch11-v2-s7"
number := false
%%%

*Theorem 11.4 (Preservation).* If `WF Γ`, `Has Γ t A`, and `Step t u`, then `Has Γ u A`.

*Proof strategy.* Induct on the typing derivation `Has Γ t A` while analyzing `Step t u`, relying on three metatheoretic pillars unavailable in Part 1:
1. *Type validity (`Has.valid`):* in any `WF Γ`, `Has Γ t A` implies $`\exists i,\ \Gamma \vdash A : \mathsf{U}_i`, supplying the universe guard `Has.conv` needs whenever a reduct's natural type must be converted back to `A` (`Has.castTo`).
2. *Constructor injectivity at β-steps:* in `Step.beta`, `Has.lam_inv_typed` yields some $`\Pi x{:}A'.\,B' \equiv \Pi x{:}A.\,B` with $`\Gamma, x{:}A' \vdash b : B'`. `Conv.pi_inj` splits this into $`A' \equiv A` (converting argument $`a : A` to $`A'` before `Has.inst`) and $`B' \equiv B` (converting $`B'[a/x]` back to $`B[a/x]`). Analogously, `Step.fstPair`/`sndPair` use `Conv.sigma_inj`, and `Step.transportRefl` uses `Conv.id_inj` to equate the two endpoints $`a \equiv b` so $`P[a/x] \equiv P[b/x]`.
3. *Dependent argument steps:* when an argument or scrutinee steps ($`t \to_v u` in `appArg`, `elimCond`, `pairL`, `sndArg`, `reflArg`, or `natrecArg`), the result type itself changes from $`P[t/z]` to $`P[u/z]`, and `Step.conv` + `Conv.inst_arg` bridge them!

:::annotatedFormula
Anatomy of Dependent Preservation Across a Scrutinee Step (`natrecArg`)

$$`\dfrac{\overbrace{\Gamma \vdash \mathsf{natrec}[z.P]\ z_0\ s\ u : P[u/z]}^{\text{1. IH re-types at new scrutinee } u} \qquad \overbrace{P[u/z] \equiv P[t/z]}^{\text{2. } u \equiv t \text{ via \texttt{d.conv.symm.inst\_arg}}} \qquad \overbrace{\Gamma \vdash P[t/z] : \mathsf{U}_i}^{\text{3. validity at old } t}}{\Gamma \vdash \mathsf{natrec}[z.P]\ z_0\ s\ u : P[t/z]}\;\textsf{Conv}`

* *1. Step at the new index:* By the induction hypothesis `preservation wf tT d`, the stepped scrutinee retains `Has Γ u .nat`, so `Has.natrec` gives the stepped eliminator type `inst P u` ($`P[u/z]`).
* *2. Lift runtime step into type conversion:* Every execution step `d : Step t u` implies `d.conv : Conv t u`; reversing it and instantiating `P` (`d.conv.symm.inst_arg P`) yields `Conv (inst P u) (inst P t)`.
* *3. Universe guard at the original index:* `tT.inst_type p` certifies that the *original* type `inst P t` ($`P[t/z]`) still inhabits `Uᵢ`, completing `Has.conv`.
:::

For `natrecArg`, the explicit Lean derivation below exhibits all three premises of that `Has.conv` bridge; in `natrecSucc`, the predecessor is inverted via `Has.succ_inv` and substituted alongside the unevaluated recursive call via `Has.instantiateStep`:

```lean
theorem recArgTyped (wf : WF Γ) (d : Step t u)
    (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero))
    (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (tT : Has Γ t .nat) :
    Has Γ (.natrec P z s u) (inst P t) :=
  .conv (.natrec p zT sT (preservation wf tT d))
    (d.conv.symm.inst_arg _) (tT.inst_type p)
```

*Worked derivation & common pitfall: why one-step inversion fails at `Step.beta` and how `Conv.pi_inj` + `Has.valid` close the gap.* Suppose `WF Γ`, `Has Γ (.app (.lam b) v) T`, and `Value v`, so `Step.beta` steps `(.app (.lam b) v) →ᵥ inst b v`. In Chapter 3's simply typed calculus, `cases` on the application derivation immediately exposed `HasType.lam` with the exact same domain `A` and codomain `B`. In `Dep.Has`, naive `cases` fails because *both* the outer application and the inner function derivation `Has Γ (.lam b) (.pi A B)` may end in arbitrarily long chains of `Has.conv` steps (recall `flip` typed at `T(false)` and converted to `Bool → Bool`!). Rebuilding `Has Γ (inst b v) (inst B v)` takes five coordinated steps:

1. *Conversion-aware λ-inversion (`lam_inv_typed`):* Induct across trailing `Has.conv` steps on `Has Γ (.lam b) (.pi A B)` to recover the original introduction product $`\Pi x{:}A'.\,B'` satisfying $`\Gamma \vdash \Pi x{:}A'.\,B' : \mathsf{U}_k`, $`\Gamma, x{:}A' \vdash b : B'`, and $`\Pi x{:}A'.\,B' \equiv \Pi x{:}A.\,B`.
2. *Product injectivity (`Conv.pi_inj`):* Apply Corollary 11.2—our payoff from confluence—to split $`\Pi x{:}A'.\,B' \equiv \Pi x{:}A.\,B` into domain conversion $`A' \equiv A` and codomain conversion $`B' \equiv B`.
3. *Argument domain coercion (`Has.conv`):* Invert $`\Gamma \vdash \Pi x{:}A'.\,B' : \mathsf{U}_k` to obtain the universe guard $`\Gamma \vdash A' : \mathsf{U}_i`, then convert the call's argument from $`\Gamma \vdash v : A` along $`A \equiv A'` to $`\Gamma \vdash v : A'`.
4. *Dependent substitution (`Has.inst`):* Substitute $`v : A'` into $`\Gamma, x{:}A' \vdash b : B'` (Lemma 5.4) to obtain $`\Gamma \vdash b[v/x] : B'[v/x]`.
5. *Substituted codomain coercion (`Conv.inst_fn` + `Has.valid`):* Lift $`B' \equiv B` across substitution to $`B'[v/x] \equiv B[v/x]`, extract the target universe guard $`\Gamma \vdash B[v/x] : \mathsf{U}_j` via `Has.valid` in `WF Γ`, and apply `Has.conv` to conclude $`\Gamma \vdash b[v/x] : B[v/x]`.

*Table 11.2 (Simple type safety in Chapter 3 vs dependent type safety in Chapter 11).*

:::table +header
*
  * Proof obligation
  * Simply typed language (Chapter 3)
  * Dependently typed language (Chapter 11)
*
  * Inversion on `λ` / values
  * Direct one-step `cases` on `HasType`
  * Induction across trailing `Has.conv` (`lam_inv_typed`, `value_form`)
*
  * Disjointness of `Bool` & `→`/`Π`
  * Syntactic inequality `Ty.bool ≠ Ty.arr A B`
  * Confluence + head invariance (`conv_iff_join`, `Conv.separation`)
*
  * Matching `λ` & `app` domains
  * Syntactic equality from `HasType.app`
  * Product injectivity `Conv.pi_inj` + argument `Has.conv`
*
  * Stepping an argument `a →ᵥ a'`
  * Outer application type `B` never mentions `a`
  * `B[a'/x] ≡ B[a/x]` via `Step.conv` + `Conv.inst_arg` + `Has.valid`
:::

# 11.8 From Successful Checking to Safe Execution
%%%
tag := "ch11-v2-s8"
number := false
%%%

We can now connect Parts 2, 3, and 4 into a single end-to-end theorem: whenever the executable bidirectional checker accepts a closed program, that program can never get stuck after any finite number of call-by-value execution steps!

*Corollary 11.5 (Safety after success).* If `infer fuel [] t = .ok A` or `check fuel [] t A = .ok ()`, and `Steps t u` is any finite execution from `t`, then `Value u ∨ ∃ w, Step u w`.

*Proof strategy.* Apply Chapter 9's soundness (`infer_sound` or `check_sound`) to recover a declarative derivation `Has [] t A`. Fold Theorem 11.4 (`Steps.preservation`) along the finite path `Steps t u` in the well-formed empty context `WF.nil` to obtain `Has [] u A`, then apply Theorem 11.3 (`progress`) at `u`. Note that `fuel` bounds only static type checking—runtime safety holds for arbitrarily long finite executions `Steps t u` with no step bound!

```lean
theorem annotatedDoublePath :
    Steps (.app (.ann double (arr .nat .nat)) (num 2)) (num 4) :=
  .head (.appFun .annErase) double_two_runs

example : Value (num 4) ∨ ∃ w, Step (num 4) w :=
  infer_safe double_two_inferred annotatedDoublePath

example (h : check fuel [] t A = .ok ()) (run : Steps t u) :
    Value u ∨ ∃ w, Step u w := check_safe h run
```

:::disclosure
Lean 4 formalization · `Dep.Check.check_safe`

The companion module `DTBook.Demo.Ch11Safety` proves `Has.valid`, `progress`, `preservation`, `safety`, and the end-to-end checker corollaries `infer_safe` and `check_safe`. [View full proof](lean/Ch11Safety.html#Check.check_safe).
:::

An open variable in a well-formed non-empty context may synthesize a type without having a next execution step. That is why `infer_safe` and `check_safe` specify the empty context `[]`, whereas `preservation` holds in every well-formed context `WF Γ`.

# 11.9 What a Comparison or a Stopped Run Tells Us
%%%
tag := "ch11-v2-s9"
number := false
%%%

Confluence gives us one final payoff: in Chapter 9, soundness said nothing when the checker returned `.mismatch`. Now we can prove that whenever `compare fuel A B` finishes its deep reductions and reports `.mismatch`, the two expressions are *provably non-convertible* (`¬ Conv A B`)!

Head search `whnf` stops at a `λ`, whereas deep search (`reduce true`) continues under binders and erases inner annotations. When `next true r = none`, the expression `r` satisfies the syntactic predicate `Normal r` (no redex anywhere in the tree). By `Normal.par_eq`, a normal expression reduces in `Par` only to itself, so by `conv_iff_join` two convertible normal forms must be *syntactically identical* (`Normal.unique`)!

*Theorem 11.6 (Comparison mismatch).* If `compare fuel A B = .mismatch`, then `¬ Conv A B`. Conversely, whenever `compare fuel A B` does not return `.exhausted`, `¬ Conv A B` implies `compare fuel A B = .mismatch`.

*Proof strategy.* Unfold `compare`: `.mismatch` is returned only when both `reduce true fuel A` and `reduce true fuel B` succeed with `.ok ⟨a, ha⟩` and `.ok ⟨b, hb⟩` such that `a ≠ b`. By `reduce_outcome`, both `a` and `b` are `Normal`. If `Conv A B` held, transitivity with `ha.symm` and `hb` would give `Conv a b`, forcing `a = b` by `Normal.unique`—contradiction!

At budget `0`, comparing `T true` and `T false` exhausts before reducing either conditional; at budget `1`, both reduce to their normal forms `Bool` and `Bool → Bool`, and `compare 1` certifies `¬ Conv (T (.lit true)) (T (.lit false))`:

```lean
example : compare 0 (T (.lit true)) (T (.lit false)) =
    .exhausted := rfl

example : compare 1 (T (.lit true)) (T (.lit false)) =
    .mismatch := rfl

example : ¬ Conv (T (.lit true)) (T (.lit false)) :=
  compare_mismatch_correct (fuel := 1) rfl

example : compare 0 (.lam (.ann .zero .nat)) (.lam .zero) =
    .exhausted := rfl

def bareCall : E := .app (.lam (.var 0)) (.lit true)

example : Has [] bareCall .bool :=
  .app (.lam (.pi .bool .bool) (.var .here)) .lit

example (n : Nat) : infer (n + 2) [] bareCall = .mismatch := rfl
```

:::disclosure
Lean 4 formalization · `Dep.Check.compare_mismatch_correct`

The companion module `DTBook.Demo.Ch11Comparison` characterizes deep normal forms (`Normal.unique`) and proves `compare_mismatch_correct : compare fuel A B = .mismatch → ¬ Conv A B`. [View full proof](lean/Ch11Comparison.html#compare_mismatch_correct).
:::

Keep the two sources of `.mismatch` distinct: `compare` returning `.mismatch` refutes `Conv A B`, whereas `infer` returning `.mismatch` on `bareCall = (λx. x) true` comes from the missing synthesis rule on bare lambdas even though `Has [] bareCall .bool` is derivable. Exhaustion (`.exhausted`) in either procedure settles neither conversion nor typing; optional Homework 11.7 proves monotonicity of `reduce` once it has succeeded (`reduce deep n t = .ok r → reduce deep (n + 1) t = .ok r`), without claiming termination on arbitrary terms.

Likewise, progress and preservation guarantee *partial* safety—execution never gets stuck—without proving normalization or logical consistency (that no closed term inhabits `Empty`). Note via `empty_never_value` that if a closed term `Has [] t .empty` existed, it could never reach a value and would have to step forever; proving normalization of our dependent language (for instance via dependent logical relations / reducibility candidates across universes) would rule out closed inhabitants of `Empty` and decide `Conv` without fuel.

Notice too how our syntactic deep reducer `compare` (Chapters 8–11) compares with Normalization by Evaluation ([Section 8.8](chapter-08/index.html#ch08-v2-s8)): `compare` reduces de Bruijn trees directly and emits a self-contained `Conv` certificate at every step (deciding β/ι-convertibility without η-rules whenever fuel suffices, by Theorem 11.6), whereas NbE evaluates into semantic closures and quotes back under fresh de Bruijn levels (avoiding repeated index shifting and naturally incorporating type-directed η-expansion for `Π` and `Σ`, recall Section 6.6). Removing the fuel bound from *either* conversion checker rests on the very same normalization metatheorem for well-typed dependent expressions.

```lean
end Dep.Ch11Text
```

::::proofExercise
*Board Exercise 11.1 (Proving `Bool ≢ Πx:A. B` from `conv_iff_join`).* Using `conv_iff_join : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w` and one-step head preservation (`Par .bool u → u = .bool` and `Par (.pi A B) u → ∃ A' B', u = .pi A' B'`), give a self-contained board proof that $`\mathsf{Bool} \not\equiv \Pi x{:}A.\,B`.

:::disclosure
Proof outline

1. By induction on the finite path `ParStar t w`, show two invariants: if `ParStar .bool w` then `w = .bool` (since the only `Par` constructor from `.bool` is `Par.bool`), and if `ParStar (.pi A B) w` then `∃ C D, w = .pi C D` (since the only `Par` constructor from `.pi _ _` is `Par.pi`).
2. Suppose for contradiction that `Conv .bool (.pi A B)` holds. By `conv_iff_join`, there exists a common expression `w` with `ParStar .bool w` and `ParStar (.pi A B) w`.
3. Step 1 forces both `w = .bool` and `w = .pi C D`, giving `.bool = .pi C D` in `Dep.E`—impossible because `E.bool` and `E.pi` are distinct constructors!
:::
::::

The book began by asking whether we can check a program before execution when its result type depends on runtime values. Starting from a two-line Boolean circuit, we built types that compute across universes, dependent functions (`Π`), dependent packets (`Σ`), identity transport (`Id`), length-indexed tuples and induction (`natrec`), a fueled bidirectional checker (`infer`/`check`), its soundness proof, and finally confluence and dependent execution safety. Every theorem in that chain is mechanized in Lean 4 without external axioms or `sorry`.

# 11.10 Definitions, Theorems and Lean Reference
%%%
tag := "ch11-v2-s10"
number := false
%%%

In the Part 4 proof modules, `Par` and `ParStar` formalize parallel reduction for type-level conversion, while `Step` and `Steps` formalize call-by-value program execution.

:::table +header
*
  * Module
  * Core definitions & theorems
  * Sections
*
  * [`DTBook.Demo.Ch11Parallel`](lean/Ch11Parallel.html)
  * `Par`, `Par.sub`, `Par.inst`, complete development `cd`, Takahashi's `Par.triangle`, and `Par.diamond`.
  * 11.3–11.4
*
  * [`DTBook.Demo.Ch11`](lean/Ch11.html)
  * `ParStar`, `Par.strip`, `ParStar.confluent`, `conv_iff_join`, `Conv.separation`, `Conv.univ_inj`, `Conv.pi_inj`, `Conv.sigma_inj`, `Conv.id_inj`.
  * 11.5
*
  * [`DTBook.Demo.Ch11Safety`](lean/Ch11Safety.html)
  * Inversion lemmas, `Has.valid`, `Canonical`, `progress`, `preservation`, `safety`, `Check.infer_safe`, `Check.check_safe`.
  * 11.6–11.8
*
  * [`DTBook.Demo.Ch11Comparison`](lean/Ch11Comparison.html)
  * Syntactic `Normal`, `Normal.unique`, `reduce_normal`, `compare_mismatch_correct`.
  * 11.9
:::

The exercise and homework sheets below build smaller derivations using these constructors and lemmas. Takahashi's complete-development method follows Masako Takahashi, “Parallel Reductions in λ-Calculus” (_Information and Computation_ 118(1):120–127, 1995), adapted here to dependent eliminators and type annotations; see also Samuel Mimram's _Program = Proof_, [§4.2.3](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=174) and [§8.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375).
