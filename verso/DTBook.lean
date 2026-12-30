import DTBook.Disclosure
import DTBook.Glossary
import DTBook.Sources
import DTBook.Part1Intro
import DTBook.Part2Intro
import DTBook.Part3Intro
import DTBook.Part4Intro
import DTBook.Ch01
import DTBook.Ch02
import DTBook.Ch03
import DTBook.Ch04
import DTBook.Ch05
import DTBook.Ch06
import DTBook.Ch07
import DTBook.Ch08
import DTBook.Ch09
import DTBook.Ch10
import DTBook.Ch11

open Verso.Genre Manual

#doc (Manual) "Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4" =>
%%%
shortTitle := "Dependent Types by Construction"
tag := "dt-book"
%%%

Consider a hardware or protocol signal reader that operates in two modes. When its mode bit is `true` (*immediate mode*), it returns a single `Bool` reading; when its mode bit is `false` (*query mode*), it returns a transformation function `Bool → Bool`:

$$`T(b) = \mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool} \to \mathsf{Bool}), \qquad \mathsf{read}\ b : T(b)`

Can a compiler verify calls such as `read true` (a `Bool`) and `read false true` (applying the returned function to a bit) *before* the program runs, when the return type itself computes from a runtime value? In a simply typed language, no single type classifies `read`. In this book we construct a dependently typed language from scratch in Lean 4, build a fuel-bounded bidirectional type checker for it, and mechanically prove what a successful check guarantees at compile time and at runtime.

:::firstExercise
*Open the sheet.* Install [elan](https://lean-lang.org/install/). Download `chapter-01-exercise.lean` (or start directly in the browser workbook inside each chapter) and open it in a Lean editor or a text editor. From the download directory, run `elan run leanprover/lean4:v4.36.0 lean chapter-01-exercise.lean`. Elan fetches the pinned toolchain automatically on first use.

*Try Exercise 1.1.* Find `composeTerm`. Given `a : A`, `f : A → B` and `g : B → C`, what argument does `g` need? Follow [Section 1.4](chapter-01/index.html#ch01-v2-s10), replace that declaration’s `sorry` with a proof term, and run the command again.

*Read the result.* Lean stops warning that `composeTerm` uses `sorry` while unfinished exercises keep their warnings. For a deliberate type error, try `g a`: Lean reports that `a` has type `A` where `g` expects `B`. Restore your proof when done.
:::

*Table P.1 · The Dependent Type Guarantee Ladder.* Each part climbs one rung higher in both expressiveness and mechanized guarantees, keeping the running signal reader concrete at every step.

:::table +header
*
  * Rung & chapters
  * Signal-reader milestone
  * Core judgments & algorithms
  * Mechanized guarantee (& explicit limit)
*
  * 1 · Simple Types ([Part 1](part-1/index.html), Ch 1–3)
  * Switch `m` & inverter `flip : Bool → Bool`
  * $`t \to_v u`, `ren`/`sub`, $`\Gamma \vdash t : A`, $`\mathrm{Good}_A(t)`
  * Determinism, `¬ Stuck` (`type_safety`), & `Halts` (`normalize`); cannot type `read`
*
  * 2 · Computing Types & $`\Pi` ([Part 2](part-2/index.html), Ch 4–5)
  * $`T(m) \equiv \mathsf{Bool}` & `read : Π(b : Bool), T(b)`
  * Unified `Dep.E`, $`\mathsf{U}_i`, `WF Γ`, $`A \equiv B`, `Has.conv`, dependent `if`
  * Part 1 embedding (`embed_typed`) & term/type substitution (`Has.subst`); non-algorithmic `Conv`
*
  * 3 · Dependent Data & Equality ([Part 2](part-2/index.html), Ch 6–7)
  * `Packet = Σ(b : Bool), T(b)`, `consume`, `moveReply`
  * $`\Sigma x{:}A.\,B`, `fst`/`snd`, $`\mathrm{Id}_A(a,b)`, `refl`, `transport`
  * Self-describing pairs & transport across open equations where $`\equiv` is stuck
*
  * 4 · Bidirectional Checker ([Part 3](part-3/index.html), Ch 8–9)
  * Automated check of `(read : Πb:Bool. T(b)) false true`
  * $`\Gamma \vdash t \Rightarrow A`, $`\Gamma \vdash t \Leftarrow B`, `whnf`, `Certificate`, 3-way `Result`
  * Soundness at any fuel (`infer_ok`, `check_ok`); bare-`λ` & fuel-exhaustion limits mapped
*
  * 5 · Induction & Confluence ([Part 4](part-4/index.html), Ch 10–11)
  * `Tuple : Nat → U₀`, `zeroPlus`, & runtime safety of `read`
  * `Nat`, `natrec`, parallel reduction `Par` ($`\Rightarrow`), complete development `cd`
  * Church–Rosser (`conv_iff_join`), $`\Pi`-injectivity, `check_safe` (`¬ Stuck`), & `compare_mismatch_correct`
:::

*Four Reading Paths.* Choose the route that matches your background and goal:

* *Path A — Quick Checker Tour (6 chapters: Ch 1 → Ch 2 §§2.1–2.5 → Ch 4 → Ch 5 → Ch 8 → Ch 9).* Reach the executable bidirectional type checker and its soundness theorem as directly as possible along the `read : Π(b : Bool), T(b)` thread.
* *Path B — Dependent Type Theory Core (8 chapters: Ch 1 → Ch 2 → Ch 3 §§3.1–3.6 → Ch 4 → Ch 5 → Ch 6 → Ch 7 → Ch 10).* Master universes, conversion, $`\Pi`, $`\Sigma`, $`\mathsf{Id}`/`transport`, large elimination, and propositions-as-types induction over natural numbers.
* *Path C — Full Mechanized Verification (all 11 chapters: Ch 1–11).* Complete every metatheoretic proof in Lean 4, including logical-relation normalization (Ch 3), simultaneous dependent substitution (Ch 5), certificate soundness (Ch 9), Takahashi parallel-reduction confluence, and dependent execution safety (Ch 11).
* *Path D — Bridge from Programming Languages (Ch 4–11).* Readers who already covered small-step semantics, de Bruijn substitution, and STLC safety in the companion textbook *Programming Languages* can review the `Key terms` cards of Chapters 1–3 and enter directly at [Part 2 · Chapter 4](chapter-04/index.html).

*Table P.2 · Four Parts and Central Questions.*

:::table +header
*
  * Part
  * Chapters
  * Central engineering & metatheoretic question
*
  * [Part 1 · Simple Language & Safety](part-1/index.html)
  * Chapters 1–3
  * How do inference rules, capture-avoiding de Bruijn substitution, and logical relations establish determinism, type safety, and termination—and where do simple types hit their wall?
*
  * [Part 2 · Dependent Types](part-2/index.html)
  * Chapters 4–7
  * When terms and types share one grammar stratified by universes $`\mathsf{U}_i`, how do conversion $`\equiv`, $`\Pi`, $`\Sigma`, and $`\mathsf{Id}`/`transport` specify value-dependent programs and proofs?
*
  * [Part 3 · Verified Type Checker](part-3/index.html)
  * Chapters 8–9
  * How do synthesis ($`\Rightarrow`), checking ($`\Leftarrow`), fuel-bounded `whnf`, and conversion certificates turn declarative rules into a sound checker with honest failure modes?
*
  * [Part 4 · Induction & Confluence](part-4/index.html)
  * Chapters 10–11
  * How does `natrec` unify type computation with induction, and how does parallel-reduction confluence prove head separation, $`\Pi`-injectivity, and runtime safety (`check_safe`)?
:::

Every chapter opens with a three-line guide, a one-line Lean 4 module index, and a four-column *New terms & notation* card linked to the [Glossary](glossary/index.html). In Codespaces the project opens `learn/DTBook/Sheets/Ch01/Exercise.lean` (Korean: `learn/DTBook/Translations/Sheets/Ch01/Exercise.lean`); every chapter also provides downloadable `exercise`, `homework`, and `solutions` Lean files plus an in-browser workbook. See [Sources and licences](sources/index.html) for companion texts and terms of use, or [ask a question and suggest a correction from Chapter 1](chapter-01/index.html#study-together).

{include 1 DTBook.Part1Intro}

{include 1 DTBook.Ch01}

{include 1 DTBook.Ch02}

{include 1 DTBook.Ch03}

{include 1 DTBook.Part2Intro}

{include 1 DTBook.Ch04}

{include 1 DTBook.Ch05}

{include 1 DTBook.Ch06}

{include 1 DTBook.Ch07}

{include 1 DTBook.Part3Intro}

{include 1 DTBook.Ch08}

{include 1 DTBook.Ch09}

{include 1 DTBook.Part4Intro}

{include 1 DTBook.Ch10}

{include 1 DTBook.Ch11}

{include 1 DTBook.Glossary}

{include 1 DTBook.Sources}
