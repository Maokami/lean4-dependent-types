import VersoManual

open Verso.Genre Manual

#doc (Manual) "Sources and Licences" =>
%%%
tag := "sources"
file := "sources"
number := false
%%%

The chapter numbers of this book are independent of the numbering in the works below. The exercises and their Lean code were written for this book. The book does not translate or reproduce the code or exercises of these works. Each chapter cites its sources where it uses them; this page collects them by work.

# Main text · Samuel Mimram, Program = Proof
%%%
tag := "sources-mimram"
number := false
%%%

The author provides the full PDF and a route to order a printed copy on the course page. The file compared on 2026-12-07 identifies itself in §0.10 as the edition of 2026-12-03. It has 527 pages and SHA-256 `65a2e7e065e4150dfb56f7c7bc3e0219b0bb31a87623537b4d08c5b446fa5d7e`. Free reading is offered; neither the course page nor this edition grants a general permission to translate or redistribute the text. The page links below refer to this edition. [Course page](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/) · [Author's PDF](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf)

* Chapter 3 · [§4.2.5 “Weak normalization”, p. 193](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=193)
* Chapter 4 · [§8.1.4, p. 374](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374), [§8.1.5, p. 374](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374), [§§8.1.6–8.1.7, p. 375](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375), [§8.2.1, p. 380](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=380) and [§8.2.4, p. 388](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=388)
* Chapter 5 · [§8.1.10 “Rules for Π-types”, p. 377](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) and [§8.3.6 “Booleans”, p. 398](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=398)
* Chapter 6 · [§6.5.8 “Σ-types”, p. 312](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=312) and [§8.3.4 “Dependent sums”, p. 395](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=395)
* Chapter 7 · [§9.1.6 “Uniqueness of identity proofs”, p. 438](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=438)
* Chapter 10 · [§8.3.7 “Natural numbers”, p. 399](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=399)
* Chapter 11 · [§3.3.2 “Confluence by parallel reduction”, p. 151](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=151) and [§8.2.2 “Subject reduction”, p. 382](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=382)

# Main text · The Hitchhiker's Guide to Logical Verification
%%%
tag := "sources-hitchhiker"
number := false
%%%

The book of Anne Baanen, Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl and others, in its 2026 edition; the links below point to a course copy of that edition. It sets the plan that each chapter here follows: rules on paper, then their Lean encoding, then proofs about them.

* Chapter 1 · §6.3 and §§9.5–9.6 (the presentation that the chapter follows)
* Chapter 2 · [§1.3, pp. 6–7](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=16) and [§9.5, pp. 137–138](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=147)
* Chapter 3 · §6.7 (induction on a derivation whose index is not a variable, through an equation) and §9.6 (final configurations of WHILE)
* Chapter 4 · §4.6 (the single grammar of terms and types) and §§12.1–12.2 (Lean's universes and `Prop`)
* Chapter 5 · §4.6, rules App′ and Fun′
* Chapter 6 · §5.10 (`Vec α n`, a type that depends on a term)
* Chapter 8 · §10.6, pp. 148–150 (a verification condition generator guided by annotations)
* Chapter 9 · §10.3, p. 144 (soundness of a Hoare logic with respect to the big-step semantics)
* Chapter 10 · §5.6 (inductive proofs over natural numbers and `Nat.rec`)

# Further works cited
%%%
tag := "sources-further"
number := false
%%%

* *Benjamin C. Pierce, Types and Programming Languages (TAPL).* MIT Press, 2002. [Book page](https://www.cis.upenn.edu/~bcpierce/tapl/). Chapter 1 follows §3.5 “Evaluation”, Chapter 2 §§5.1, 5.3, 6.1–6.3 and 9.1–9.3, Chapter 3 §8.3 “Safety = Progress + Preservation”.
* *Arthur Charguéraud, “The Locally Nameless Representation”.* Journal of Automated Reasoning, 2012. [§§2–3](https://www.chargueraud.org/research/2009/ln/main.pdf), read in Chapter 2 as an alternative to de Bruijn indices.
* *Masako Takahashi, “Parallel Reductions in λ-Calculus”.* Information and Computation, 1995. Named in Chapter 5 and formalized in Chapter 11 via complete development (`cd`) to prove confluence, head separation, and injectivity.
* *The Univalent Foundations Program, Homotopy Type Theory.* [Book page](https://homotopytypetheory.org/book/). Chapter 7 reads §1.12 “Identity types”, §2.3 “Type families are fibrations” and Lemma 2.3.1.
* *Andres Löh, Conor McBride and Wouter Swierstra, “A Tutorial Implementation of a Dependently Typed Lambda Calculus”.* Fundamenta Informaticae, 2010. Chapter 8 follows [§§2.3–2.4, pp. 1004–1007](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=4); Chapter 9 cites [§5, p. 1029](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=29) and [§6, p. 1030](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=30).
* *David Thrane Christiansen, “Checking Dependent Types with Normalization by Evaluation: A Tutorial”.* Chapter 8 points to [§5, pp. 21–25](https://davidchristiansen.dk/tutorials/implementing-types-hs.pdf#page=21) for comparison by normalization.
* *Jana Dunfield and Neel Krishnaswami, “Bidirectional Typing”.* ACM Computing Surveys, 2021. Chapter 9 cites [§3.2, p. 5](https://arxiv.org/pdf/1908.05839v2#page=5) and [§4.5.3, p. 12](https://arxiv.org/pdf/1908.05839v2#page=12) on annotatability.

# Licence of this book
%%%
tag := "sources-licence"
number := false
%%%

The text of this book, in English and in Korean, including the glossary and the maintainer documents in `docs/`, is licensed under the [Creative Commons Attribution 4.0 International licence (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/); the full text is in the repository file `LICENSE-CONTENT`. The code, including every Lean code block of the manuscript, the Lean exercise, homework and solution files that the site publishes, the Python, TypeScript and JavaScript tooling and the GitHub workflows, is licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0); the full text is in `LICENSE`. When you reuse the text, credit “Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4” and link to the source.

The works cited above are not part of this book and keep their own terms; the book links to them and cites chapters and pages. The third-party components listed below keep their own licences. The KaTeX fonts in the site are licensed under the SIL Open Font License 1.1 (copyright Design Science, Inc. and Khan Academy, Reserved Font Names `KaTeX_AMS`, `KaTeX_Main` and the other `KaTeX_` families); their notice and the full licence are in [OFL-1.1-KaTeX-fonts.txt](OFL-1.1-KaTeX-fonts.txt). The SVG diagram fonts `PretendardVariable.woff2` (Copyright 2021 Kil Hyung-jin, Reserved Font Name `Pretendard`) and `JuliaMono-Regular.woff2` / `JuliaMono-Bold.woff2` (Copyright 2020–2023 cormullion, Reserved Font Name `JuliaMono`) are likewise licensed under the SIL Open Font License 1.1. The full copyright notices of every component, including Pretendard, JuliaMono, and elasticlunr.js (Copyright 2013 Oliver Nightingale, 2015 and 2017 Wei Song, 2017 Oliver Nightingale), are in [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt), which supplements the list below. That file also carries the complete W3C Software and Document License 2023, including its disclaimers, for the search box code derived from the W3C ARIA Authoring Practices combobox example.

By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.

# Open-Source Components
%%%
tag := "sources-software"
number := false
%%%

The book is built with [Lean](https://lean-lang.org) and [Verso](https://github.com/leanprover/verso), both under the Apache License 2.0. The generated site contains the following open-source libraries, or code derived from them:

{licenseInfo}

The search box also uses `@leanprover/unicode-input` from [vscode-lean4](https://github.com/leanprover/vscode-lean4), licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
