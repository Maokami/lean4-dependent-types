import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 1 · A Simple Language and Its Safety" =>
%%%
tag := "part-1"
file := "part-1"
number := false
%%%

:::chapterGuide
*In this part.* We build a small language of Booleans and call-by-value functions (`Simple.Tm`), formalize capture-avoiding de Bruijn substitution (`ren`, `lift`, `sub`), and prove that every closed well-typed program is deterministic, never gets stuck, and terminates (`progress`, `preservation`, `type_safety`, `normalize`).

*Prerequisites.* No prior type theory or Lean 4 experience is assumed; Chapter 1 introduces inference rules, inductive predicates, and Lean proof tactics from scratch.

*Next.* Part 1 hits a deliberate expressiveness wall at the end of Chapter 3—no single simple type can classify a branch whose two arms return `Bool` and `Bool → Bool`—motivating computing types in [Part 2](part-2/index.html).
:::

Part 1 establishes every proof technique we will generalize when types begin to depend on terms. On the running signal-reader thread, we start with a fixed switch circuit $`m = \mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` ([Chapter 1](chapter-01/index.html)), abstract it into the reusable bit inverter $`\mathsf{flip} = \lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` ([Chapter 2](chapter-02/index.html)), and prove both runtime safety and weak normalization for all simply typed programs ([Chapter 3](chapter-03/index.html)).

# Central Questions of Part 1
%%%
tag := "part-1-questions"
number := false
%%%

1. *Specification versus execution ([Chapter 1](chapter-01/index.html)).* How do inference rules on paper correspond to an `inductive` relation in Lean 4, and how do we prove that a recursive step function agrees with that relation in both directions?
2. *Binding without variable capture ([Chapter 2](chapter-02/index.html)).* How do de Bruijn indices, renaming `ren`, and lifted simultaneous substitution `sub` (`lift`) execute call-by-value $`\beta`-reduction deterministically while preserving types?
3. *Safety, termination, and the simple-type wall ([Chapter 3](chapter-03/index.html)).* How do canonical forms, progress, and preservation rule out stuck states, why does termination require a type-indexed logical relation `Good`, and why can simple types still not type a mode-dependent signal reader?

# Chapter Dependency Matrix and Judgment Evolution
%%%
tag := "part-1-map"
number := false
%%%

Each row below marks direct prerequisites with `●` and background context with `○`.

:::table +header
*
  * Chapter
  * Core syntax & judgments introduced
  * Key mechanized results
  * Depends on
*
  * [Chapter 1](chapter-01/index.html)
  * Boolean switches, $`t \to u`, `step : Tm → Option Tm`
  * Soundness, completeness, determinism; `If-Then` fork counterexample
  * — (entry point)
*
  * [Chapter 2](chapter-02/index.html)
  * `Simple.Ty`, `Simple.Tm` (`#i`, `λ`, app), `Value`, $`t \to_v u`, $`\Gamma \vdash t : A`
  * `HasType.rename`, `HasType.weaken`, `HasType.subst`, `step_deterministic`
  * ● Ch 1
*
  * [Chapter 3](chapter-03/index.html)
  * Multi-step $`t \to_v^* u`, `Stuck`, `Halts`, logical relation $`\mathrm{Good}_A(t)`
  * `progress`, `preservation`, `type_safety`, `fundamental`, `normalize`
  * ○ Ch 1, ● Ch 2
:::

# Proof Techniques Established in Part 1
%%%
tag := "part-1-techniques"
number := false
%%%

:::table +header
*
  * Proof technique
  * First proved in Part 1
  * Why naive induction fails & how we generalize
  * Reused in Parts 2–4
*
  * Derivation inversion
  * Ch 1 (`no_step_lit`), Ch 3 (`canonical_arr`)
  * Reads the last rule backward from a fixed conclusion shape
  * Typing & conversion inversion across Ch 4–11
*
  * Context-morphism generalization
  * Ch 2 (`HasType.rename`, `HasType.subst`)
  * Going under `λ` extends $`\Gamma` to $`A :: \Gamma`, so single-variable substitution is generalized to all context-respecting maps `RenOK` / `SubOK`
  * Dependent `Has.rename` & `Has.subst` acting on both term and type (Ch 5)
*
  * Progress + Preservation
  * Ch 3 (`progress`, `preservation`)
  * Separates “well-typed terms are not stuck now” from “one step keeps the same type”
  * Dependent `progress`, `preservation`, and `check_safe` via confluence (Ch 11)
*
  * Logical relations (`Good`)
  * Ch 3 (`fundamental`, `normalize`)
  * Syntax/derivation induction alone says nothing about $`b[v/x]` after $`\beta`; recursion on the *type* $`A \to B` builds closure under application into the hypothesis
  * Explains why dependent normalization requires universe-level reducibility (Ch 5, Ch 9)
:::
