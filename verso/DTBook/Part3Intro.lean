import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 3 · A Verified Bidirectional Type Checker" =>
%%%
tag := "part-3"
file := "part-3"
number := false
%%%

:::chapterGuide
*In this part.* We turn the declarative rules of Part 2 into an executable, fuel-bounded bidirectional type checker (`Check.infer`, `Check.check`, `whnf`, certificate-producing `compare`) and prove its soundness theorem (`infer_ok`, `check_ok`) together with an explicit Guarantee Map of its three responses.

*Limit of Part 2.* Declarative `Has` allows `Has.conv` at any node with any intermediate expression and leaves domain types off `λ`, so a program cannot search for derivations by naive recursion on syntax.

*Next.* Part 3 proves that every `.ok` answer recovers a valid `Has` derivation, while leaving two questions open—whether accepted programs can get stuck at runtime and whether `.mismatch` truly refutes `Conv`—both of which [Part 4](part-4/index.html) resolves via confluence.
:::

Part 3 bridges paper rules and working implementation. Instead of guessing where to apply `Has.conv` or what domain an unannotated $`\lambda` intends, [Chapter 8](chapter-08/index.html) splits typing into two mutually recursive modes—synthesis ($`\Gamma \vdash t \Rightarrow A`) and checking ($`\Gamma \vdash t \Leftarrow B`)—mediated by weak-head reduction `whnf` and a conversion checker `compare` that emits an auditable `Certificate`. [Chapter 9](chapter-09/index.html) then proves that every `.ok` outcome reconstructs `WF Γ` and `Has Γ t A` in Lean 4 without trusting fuel arithmetic.

# Central Questions of Part 3
%%%
tag := "part-3-questions"
number := false
%%%

1. *Eliminating rule-guessing ([Chapter 8](chapter-08/index.html)).* Which term forms synthesize their type upward ($`\Rightarrow`), which check against an expected type downward ($`\Leftarrow`), where are type annotations $`(t : A)` required, and why does fuel-bounded evaluation need a three-way result (`ok` / `mismatch` / `exhausted`) rather than `Bool`?
2. *Certificate-guided soundness ([Chapter 9](chapter-09/index.html)).* Why does emitting a `Certificate` from `compare` separate termination budget from proof reconstruction (`compare_sound`), and why must `check` validate that its expected target $`B` is a bona fide type ($`\Gamma \vdash B : \mathsf{U}_i`) before delegating?
3. *Honest boundaries ([Chapter 9](chapter-09/index.html)).* Exactly what does each of the checker's three responses guarantee, why is `(λx. x) true` rejected without an annotation, and why does `.exhausted` never mean “ill-typed”?

# Chapter Dependency Matrix and Algorithmic Judgments
%%%
tag := "part-3-map"
number := false
%%%

:::table +header
*
  * Chapter
  * Algorithmic functions & judgments
  * Core mechanized theorems
  * Depends on
*
  * [Chapter 8](chapter-08/index.html)
  * `Result α`, `whnf`, `Certificate`, `compare`, `infer` ($`\Rightarrow`), `check` ($`\Leftarrow`)
  * Executable checks on `(read : Πb:Bool. T(b)) false true` and `consume`
  * ● Ch 4–7
*
  * [Chapter 9](chapter-09/index.html)
  * `checkUniverse`, `checkCtx`, Guarantee Map across `ok` / `mismatch` / `exhausted`
  * `whnf_conv`, `compare_sound`, `infer_ok`, `check_ok`, `infer_wellTyped`, `checkCtx_ok`
  * ● Ch 5–8
:::

# Declarative Rules Versus Algorithmic Checking
%%%
tag := "part-3-techniques"
number := false
%%%

:::table +header
*
  * Aspect
  * Declarative system (`Has`, `Conv`, `WF`)
  * Bidirectional checker (`infer`, `check`, `compare`)
  * Theorem connecting them
*
  * Direction of type flow
  * Undirected relation $`\Gamma \vdash t : A`
  * Synthesis $`\Gamma \vdash t \Rightarrow A` (output) vs checking $`\Gamma \vdash t \Leftarrow B` (input)
  * `infer_ok` & `check_ok` (Ch 9)
*
  * Conversion placement
  * `Has.conv` may appear anywhere in a tree
  * Localized to `whnf` at eliminators/introductions and `compare` at the `Check-Synth` switch
  * `whnf_conv` & `compare_sound` (Ch 9)
*
  * Context & target validity
  * Checked repeatedly at variable/conversion leaves
  * Established once by `checkCtx` / `checkUniverse` and threaded as an invariant
  * `checkCtx_ok` & `infer_wellTyped` (Ch 9)
*
  * Non-termination handling
  * Infinite or long chains exist mathematically
  * Explicit `fuel : Nat` with distinct `.exhausted` vs `.mismatch` outcomes
  * Soundness holds at *every* fuel; `.mismatch` correctness proved in Ch 11
:::
