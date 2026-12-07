import VersoManual

open Verso.Genre Manual

#doc (Manual) "Sources and Licences" =>
%%%
tag := "sources"
file := "sources"
number := false
%%%

The chapter numbers of this book are independent of the numbering in the works below. The exercises and their Lean code were written for this book. The book does not translate or reproduce the code or exercises of these works. Each chapter's *Sources and Formalization* section names the passages that correspond to its definitions and exercises.

# Main text · Samuel Mimram, Program = Proof
%%%
tag := "sources-mimram"
number := false
%%%

The author provides the full PDF and a route to order a printed copy on the course page. The file compared on 2026-12-07 identifies itself in §0.10 as the edition of 2026-12-03. It has 527 pages and SHA-256 `65a2e7e065e4150dfb56f7c7bc3e0219b0bb31a87623537b4d08c5b446fa5d7e`. Free reading is offered; neither the course page nor this edition grants a general permission to translate or redistribute the text. The page links below refer to this edition. [Course page](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/) · [Author's PDF](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf)

* [§0.2, p. 11](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=11) and [§2.2, p. 47](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=47). Read types as propositions; §2.2.4 gives the rules that build a conclusion from hypotheses. [Chapter 1](chapter-01/index.html#ch01) states a shipping specification and [Chapter 2](chapter-02/index.html#ch02) exhausts the two intake routes.
* [§4.1.4, p. 176](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=176) and [§4.1.7, p. 180](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=180). Compare abstraction and application in the simply typed lambda calculus with implication introduction and elimination. Trace which hypotheses the terms and tactics of Chapter 1 use.
* [§6.6.1–2, p. 316](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=316) and [§8.1.4, p. 374](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374). Distinguish using evidence of an equality from treating terms that compute to the same value. [Chapter 3](chapter-03/index.html#ch03) looks for the hypothesis that links two variables.
* [§6.4.3, p. 300](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=300) and [§6.4.5, p. 303](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303). In Agda's induction principle, find where the result for a smaller argument is rewritten. [Chapter 4](chapter-04/index.html#ch04) proves an equation for a whole list from the induction hypothesis for its tail.
* [§6.4.6–8, pp. 303–305](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=303) and [§8.1.10, p. 377](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377). Agda's finite sets and length-indexed vectors, and where the first argument of a Π type appears in the type of the second. [Chapter 5](chapter-05/index.html#ch05) explores the bounds and [Chapter 6](chapter-06/index.html#ch06) proves a safe conversion of an external number.

# Three books to consult when needed
%%%
tag := "sources-books"
number := false
%%%

* *Daniel P. Friedman and David Thrane Christiansen, The Little Typer.* Read chapter 5 (p. 108) and chapter 6 (p. 128) for lists and lengths, chapter 7 for the shape of goals in induction, and chapters 8 and 16 for equality. Read chapter 14 (p. 294) with the finite-position experiments of Chapters 5 and 6. The authors' site provides Pie installation instructions and errata, and MIT Press provides the book and its contents. The pages checked grant no general permission to reuse the whole book; the publisher describes how to request translation and reprint rights. [Authors' site](https://thelittletyper.com/) · [Publisher's contents](https://mitpress.ublish.com/book/the-little-typer) · [Contents PDF of the same edition · ETH Library](https://toc.library.ethz.ch/objects/pdf03/e01_978-0-262-53643-1_01.pdf#page=2) · [MIT Press permissions](https://mitpress.mit.edu/rights-permissions/)
* *Benjamin C. Pierce, Types and Programming Languages (TAPL).* MIT Press, 2002. Read it when an object language is defined and progress and preservation are argued for its evaluation and typing rules. The object of study differs from showing that a single Lean function meets its specification. MIT Press sells printed and electronic copies; the pages checked grant no permission to redistribute the full text. [Publisher's page](https://mitpress.mit.edu/9780262303828/types-and-programming-languages/) · [Rights and permissions](https://mitpress.mit.edu/rights-permissions/)
* *Rob Nederpelt and Herman Geuvers, Type Theory and Formal Proof: An Introduction (TTFP).* Cambridge University Press, 2014. To reread the function types of Chapter 1 as formal rules, consult §2.4 (p. 39); for types that depend on values, as in Chapter 5, consult §5.2 (p. 105). The publisher's front matter PDF shows the contents and the copyright page. The copyright page states that reproducing any part of the book outside statutory exceptions and relevant collective licensing agreements requires the written permission of Cambridge University Press. [Book DOI](https://doi.org/10.1017/CBO9781139567725) · [Publisher's contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7) · [Copyright page](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=4)

# Additional source for the rules of Chapter 2
%%%
tag := "sources-thompson"
number := false
%%%

*Simon Thompson, Type Theory and Functional Programming.* Addison-Wesley, 1991. Compare chapter 4, printed pages 72 (conjunction elimination) and 76 (the two branches of disjunction elimination), and the table of rules at the end of the book when writing context, introduction and elimination judgments on paper. The author offers the PDF and PostScript of the out-of-print original free of charge. The title page of that PDF reads “© Simon Thompson, 1999. Not to be reproduced”, so this book only cites chapters and page numbers and links to the author's copy. [Author's distribution page](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/) · [Chapter 4, disjunction elimination](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/ttfp.pdf#page=89) · [Author's preface](https://www.cs.kent.ac.uk/people/staff/sjt/TTFP/ttfp.html)

# Licence of this book
%%%
tag := "sources-licence"
number := false
%%%

The text of this book, in English and in Korean, including the glossary and the maintainer documents in `docs/`, is licensed under the [Creative Commons Attribution 4.0 International licence (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/); the full text is in the repository file `LICENSE-CONTENT`. The code, including every Lean code block of the manuscript, the Lean starter files that the site publishes, the Python and JavaScript tooling and the GitHub workflows, is licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0); the full text is in `LICENSE`. When you reuse the text, credit “Lean 4 Workbook: From Specifications to Proofs” and link to the source.

The works cited above are not part of this book and keep their own terms; the book links to them and cites chapters and pages. The third-party components listed below keep their own licences. The KaTeX fonts in the site are licensed under the SIL Open Font License 1.1 (copyright Design Science, Inc. and Khan Academy, Reserved Font Names `KaTeX_AMS`, `KaTeX_Main` and the other `KaTeX_` families); their notice and the full licence are in [OFL-1.1-KaTeX-fonts.txt](OFL-1.1-KaTeX-fonts.txt). The full copyright notices of every component, including elasticlunr.js (Copyright 2013 Oliver Nightingale, 2015 and 2017 Wei Song, 2017 Oliver Nightingale), are in [THIRD-PARTY-NOTICES.txt](THIRD-PARTY-NOTICES.txt), which supplements the list below. That file also carries the complete W3C Software and Document License 2023, including its disclaimers, for the search box code derived from the W3C ARIA Authoring Practices combobox example.

By submitting a contribution (a pull request, a correction issue, or a message from the site's feedback form), you agree that it may be used under this repository's terms: CC BY 4.0 for textbook content and Apache-2.0 for code.

# Open-Source Components
%%%
tag := "sources-software"
number := false
%%%

The book is built with [Lean](https://lean-lang.org) and [Verso](https://github.com/leanprover/verso), both under the Apache License 2.0. The generated site contains the following open-source libraries, or code derived from them:

{licenseInfo}

The search box also uses `@leanprover/unicode-input` from [vscode-lean4](https://github.com/leanprover/vscode-lean4), licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).

