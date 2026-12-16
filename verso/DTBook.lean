import DTBook.Glossary
import DTBook.Sources
import DTBook.Ch01
import DTBook.Ch02
import DTBook.Ch03
import DTBook.Ch04
import DTBook.Ch05
import DTBook.Ch06
import DTBook.Ch07
import DTBook.Ch08
import DTBook.Ch09

open Verso.Genre Manual

#doc (Manual) "Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4" =>
%%%
shortTitle := "Dependent Types by Construction"
tag := "dt-book"
%%%

A program can promise a result whose type depends on its input: a reader that answers a Boolean in one mode and a function in another, or a packet that carries its own mode. This book asks how a small language can check such a program before it runs, and how a successful check can be justified by rules. We answer by building the language in Lean, stating its rules as inductive definitions and proving what the rules guarantee.

The book has three parts and nine chapters, and one running example, a signal reader, grows through all of them. Part 1 (Chapters 1–3) executes and types a simple language: one-step semantics and determinism, functions and capture-avoiding substitution, and type safety. Part 2 (Chapters 4–7) lets types depend on values: computation inside types and universes, dependent functions, dependent pairs, and identity with transport. Part 3 (Chapters 8–9) turns the rules into a bidirectional checker and proves that each of its successful answers is a derivation.

The book assumes some programming experience and no prior proofs. It introduces Lean from Chapter 1, uses only the Lean core library, and explains each Lean construct where a chapter first uses it. The main texts to read alongside are Samuel Mimram's _Program = Proof_ and _The Hitchhiker's Guide to Logical Verification_; [Sources and licences](sources/index.html) lists every work a chapter cites, with section and page links, and the terms of use. The text of this book is licensed under CC BY 4.0 and its code, including every Lean block and exercise file, under the Apache License 2.0.

*How to read this book.* Read the chapters in order; each one builds on the definitions and results of the chapters before it. A chapter ends with *New Lean Constructs in This Chapter*, which collects the Lean features it introduced. Its exercise sheet, homework sheet and solutions are separate Lean files, offered in the panel below the chapter: the exercises practise the chapter's computations and proofs, the homework extends the language, and the solutions prove the same statements. The [glossary](glossary/index.html) gives the Korean equivalents of the technical terms.

To work offline, install Lean with [elan](https://lean-lang.org/install/) and use the toolchain `leanprover/lean4:v4.36.0`. Each sheet is a standalone file that already contains the definitions it needs, so `lean` can check it directly. Each statement left for you to prove is a `sorry`, so `lean` succeeds with a warning “declaration uses 'sorry'” at each of them. When no such warning remains and there is no error, the sheet is complete.

We begin in [Chapter 1](chapter-01/index.html) with a circuit that reads a signal, and ask why its next step is always determined.

{include 1 DTBook.Ch01}

{include 1 DTBook.Ch02}

{include 1 DTBook.Ch03}

{include 1 DTBook.Ch04}

{include 1 DTBook.Ch05}

{include 1 DTBook.Ch06}

{include 1 DTBook.Ch07}

{include 1 DTBook.Ch08}

{include 1 DTBook.Ch09}

{include 1 DTBook.Glossary}

{include 1 DTBook.Sources}
