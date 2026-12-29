import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 4 · Induction, Confluence, and Execution Safety" =>
%%%
tag := "part-4"
file := "part-4"
number := false
%%%

:::chapterGuide
*In this part.* We extend the dependent language and checker with natural numbers and dependent induction (`Nat`, `natrec`, `Unit`, `Empty`), prove the Church–Rosser confluence theorem via Takahashi's parallel reduction and complete development (`Par`, `cd`), and close the book's guarantee chain with dependent progress, preservation, `check_safe`, and `compare_mismatch_correct`.

*Limit of Part 3.* Soundness in Chapter 9 proves that `.ok` implies `Has [] t A`, yet without confluence we still could not rule out `Bool ≡ (A → B)` or prove that a `Has`-typed dependent program never gets stuck at runtime.

*Next.* Completing Chapters 10 and 11 finishes the full mechanized arc from simple switches to verified dependent execution safety; use the [Glossary](glossary/index.html), [Sources](sources/index.html), and [Lean Source Index](lean/index.html) for reference and further exploration.
:::

Part 4 brings together both halves of dependent type theory: programming with inductive families and proving the metatheoretic bedrock that justifies conversion. In [Chapter 10](chapter-10/index.html), one eliminator `natrec[z.P] b (k r. s) t` computes length-indexed reply tuples when its motive is $`\mathsf{U}_0` and proves open arithmetic equations like $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(0+n,n)` when its motive is an identity type. In [Chapter 11](chapter-11/index.html), parallel reduction and complete development prove that conversion $`\equiv` never confuses distinct type constructors and that $`\Pi`/$`\Sigma`/$`\mathrm{Id}` are injective, unlocking dependent progress, preservation, end-to-end checker execution safety (`check_safe`), and the refutation soundness of `.mismatch` (`compare_mismatch_correct`).

# Central Questions of Part 4
%%%
tag := "part-4-questions"
number := false
%%%

1. *Recursion and induction in one rule ([Chapter 10](chapter-10/index.html)).* How does a single `natrec` eliminator with a 1-binder motive `z.P` and a 2-binder step `k r. s` express ordinary recursion (`add`), large elimination (`Tuple : Nat → U₀`), and dependent induction (`zeroPlus`)?
2. *Confluence without termination ([Chapter 11](chapter-11/index.html)).* Since `Conv` includes symmetry and transitivity, how do we prove that $`A \equiv B` implies a common forward reduct $`A \Rightarrow^* D \,{}^*\!\Leftarrow B`—and thereby prove $`\mathsf{Bool} \not\equiv \Pi x{:}A.\,B` and $`\Pi`-injectivity—without assuming normalization?
3. *Closing the Guarantee Map ([Chapter 11](chapter-11/index.html)).* How do head separation and $`\Pi`/$`\Sigma`/$`\mathrm{Id}` injectivity complete dependent progress and preservation so that every closed program accepted by `Check.check` runs safely (`check_safe`) and every rigid `.mismatch` truly witnesses `¬ Conv A B`?

# Chapter Dependency Matrix and Final Guarantees
%%%
tag := "part-4-map"
number := false
%%%

:::table +header
*
  * Chapter
  * Syntax, relations & algorithms
  * Final mechanized theorems
  * Depends on
*
  * [Chapter 10](chapter-10/index.html)
  * `Nat`, `zero`, `succ`, `natrec`, `Unit`, `Empty` (rules + bidirectional checker clauses)
  * `Tuple`, `add`, `zeroPlus_typed`, checker soundness extended to `Nat`/`Unit`/`Empty`
  * ● Ch 5–9
*
  * [Chapter 11](chapter-11/index.html)
  * Parallel reduction `Par` ($`\Rightarrow`), `ParStar` ($`\Rightarrow^*`), complete development `cd`
  * `triangle`, `confluent`, `conv_iff_join`, `pi_inj`, `progress`, `preservation`, `check_safe`, `compare_mismatch_correct`
  * ● Ch 3, ● Ch 8–10
:::

# Simple Safety (Part 1) Versus Dependent Safety (Part 4)
%%%
tag := "part-4-techniques"
number := false
%%%

:::table +header
*
  * Proof step in the safety chain
  * Part 1 (STLC, Chapter 3)
  * Part 4 (Dependent Language, Chapter 11)
  * Why Part 4 needs confluence (`Par` & `cd`)
*
  * Disjointness of types
  * Immediate by constructor clash on `Simple.Ty` (`bool ≠ arr A B`)
  * Proved by head separation across `conv_iff_join` (`bool ≢ pi A B`)
  * `Has.conv` could otherwise equate `Bool` with `Πx:A. B` via zigzag `Conv` steps
*
  * Domain/codomain inversion at $`\beta`
  * Syntactic injection `arr A₁ B₁ = arr A₂ B₂`
  * Up-to-conversion injectivity `pi_inj` (`A₁ ≡ A₂` and `B₁ ≡ B₂`)
  * A `λ` typed via `Has.conv` only matches the application's `Π` up to `Conv`
*
  * Stepping inside dependent scrutinees
  * Scrutinee step in `if` leaves result type `A` syntactically unchanged
  * Stepping `t →ᵥ u` in `natrec` / `ite` shifts result type `P[u]` back to `P[t]` via `Step.conv` + `Conv.inst_arg`
  * Result types mention the runtime scrutinee term itself!
*
  * Algorithmic connection
  * Direct typing relation `HasType [] t A`
  * `check fuel [] t A = .ok ()` $`\Longrightarrow` `Has [] t A` $`\Longrightarrow` `¬ Stuck u` (`check_safe`)
  * Connects the executable bidirectional checker of Part 3 to runtime execution
:::
