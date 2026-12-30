import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "Part 2 · Dependent Types" =>
%%%
tag := "part-2"
file := "part-2"
number := false
%%%

:::chapterGuide
*In this part.* We collapse terms and types into a single expression grammar `Dep.E` stratified by universes $`\mathsf{U}_i`, add definitional conversion $`A \equiv B`, and construct the three core dependent type formers: dependent functions $`\Pi x{:}A.\,B`, dependent pairs $`\Sigma x{:}A.\,B`, and propositional identity $`\mathrm{Id}_A(a,b)` with `transport`.

*Limit of Part 1.* Simple types keep types in a separate static grammar `Simple.Ty` that cannot mention program variables or reduce `if`, making a single mode-dependent signal reader untypable.

*Next.* Part 2 specifies *what* derivations exist declaratively (`Has`, `Conv`, `WF`), including non-syntax-directed conversion steps; [Part 3](part-3/index.html) turns these rules into a finite bidirectional type-checking algorithm and proves it sound.
:::

In Part 2 the signal reader comes alive. Chapter 4 defines the mode-indexed specification $`T(b) = \mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool}) : \mathsf{U}_0` and equates $`T(m)` with $`\mathsf{Bool}` by conversion. Chapter 5 writes a single reader $`\mathsf{read} : \Pi b{:}\mathsf{Bool}.\,T(b)`. Chapter 6 packages a mode tag and its payload into a self-describing packet $`\mathsf{Packet} = \Sigma b{:}\mathsf{Bool}.\,T(b)`. Chapter 7 transports a reply across an open mode equation $`h : \mathrm{Id}_{\mathsf{Bool}}(b,c)` where computation alone is stuck.

# Central Questions of Part 2
%%%
tag := "part-2-questions"
number := false
%%%

1. *Types that compute ([Chapter 4](chapter-04/index.html)).* When terms and types share one grammar `Dep.E`, how do stratified universes $`\mathsf{U}_0 : \mathsf{U}_1 : \cdots` avoid `Type : Type`, and why must the conversion rule `Has.conv` check that its target $`B` itself inhabits some universe $`\mathsf{U}_i`?
2. *Dependent functions and contexts ([Chapter 5](chapter-05/index.html)).* How do dependent contexts `WF Γ` order assumptions telescope-style, how does dependent `if ... return z.P` specialize its motive to `true` and `false` in each branch, and how does substitution `Has.subst` transform both term and type simultaneously?
3. *Dependent pairs and propositional equality ([Chapter 6](chapter-06/index.html), [Chapter 7](chapter-07/index.html)).* How does $`\mathsf{snd}\ p : B[\mathsf{fst}\ p/x]` recover the dependency between a pair's tag and payload, and how does `transport` move values along equality evidence $`h : \mathrm{Id}_A(a,b)` when open variables block definitional conversion $`\equiv`?

# Chapter Dependency Matrix and Judgment Evolution
%%%
tag := "part-2-map"
number := false
%%%

:::table +header
*
  * Chapter
  * New expressions & rules in `Dep.E`
  * Signal-reader milestone & metatheory
  * Depends on
*
  * [Chapter 4](chapter-04/index.html)
  * $`\mathsf{U}_i`, `WF Γ`, `Conv` ($`A \equiv B`), `Has.conv`, embedding $`\ulcorner\cdot\urcorner`
  * $`T(m) \equiv \mathsf{Bool}`; Part 1 embedding theorem (`embed_typed`)
  * ● Ch 2, ○ Ch 3
*
  * [Chapter 5](chapter-05/index.html)
  * $`\Pi x{:}A.\,B`, dependent `ite P c t e`, `Has.app` ($`B[a/x]`)
  * $`\mathsf{read} : \Pi b{:}\mathsf{Bool}.\,T(b)`; `Has.rename`, `Has.subst`, `App-Shortcut` refutation
  * ● Ch 4
*
  * [Chapter 6](chapter-06/index.html)
  * $`\Sigma x{:}A.\,B`, $`\langle a,b\rangle`, `fst`, `snd` ($`B[\mathsf{fst}\ p/x]`)
  * `Packet` & `consume : Packet → Bool`; `Snd-Shortcut` refutation; $`\eta` comparison
  * ● Ch 4, ● Ch 5
*
  * [Chapter 7](chapter-07/index.html)
  * $`\mathrm{Id}_A(a,b)`, `refl`, `transport[z.P] h r`, `Transport-Refl`
  * `moveReply`; 4 notions of sameness ($`=`, Lean `=`, $`\equiv`, `Id`); `Refl-Shortcut` refutation
  * ● Ch 4, ● Ch 5, ○ Ch 6
:::

# Comparing the Four Notions of Sameness and Substitution
%%%
tag := "part-2-techniques"
number := false
%%%

:::table +header
*
  * Mechanism
  * Judgment / syntax
  * When it applies
  * Runtime cost & proof obligation
*
  * Syntactic identity
  * Same de Bruijn tree `t = u`
  * Identical ASTs up to binder depth
  * Zero; reflexive immediately
*
  * Definitional conversion
  * `Conv A B` ($`A \equiv B`) via `Has.conv`
  * Closed or reducible computations such as $`T(\mathsf{false}) \equiv \mathsf{Bool}\to\mathsf{Bool}`
  * Zero runtime witness; requires target classification $`\Gamma \vdash B : \mathsf{U}_i`
*
  * Propositional identity
  * $`h : \mathrm{Id}_A(a,b)` with `transport[z.P] h r`
  * Open equations such as $`b, c : \mathsf{Bool}` or $`0 + n` vs $`n` where $`\equiv` is stuck
  * Explicit term `transport` that reduces to `r` once `h` evaluates to `refl`
*
  * Simultaneous substitution
  * `Has.subst` (`SubOK Δ σ Γ`)
  * Instantiating codomains $`B[a/x]`, motives $`P[c/z]`, and second projections $`B[\mathsf{fst}\ p/x]`
  * Acts on *both* term $`t[\sigma]` and type $`A[\sigma]` in a single inductive theorem
:::
