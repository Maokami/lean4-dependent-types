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
import DTBook.Ch12
import DTBook.Ch13
import DTBook.Ch14
import DTBook.Ch15
import DTBook.Ch16
import DTBook.Ch17
import DTBook.Ch18
import DTBook.Ch19
import DTBook.Ch20
import DTBook.Ch21
import DTBook.Glossary
import DTBook.Sources

open Verso.Genre Manual

#doc (Manual) "Lean 4 Workbook: From Specifications to Proofs" =>
%%%
shortTitle := "From Specifications to Proofs"
tag := "dt-book"
%%%

A program that reads a parcel scan and decides whether the parcel may ship makes a promise. In Lean we can write that promise as the type of the function and then build a term of that type: the term is a proof that the promise holds. By [Chapter 6](chapter-06/index.html) you will write a checker that reads a stamp at a position supplied from outside, and prove for every input that an in-range request always succeeds, that a successful answer is the requested position, and exactly when the checker fails.

The second half of the book uses Lean as a language for describing other languages. We define the syntax and rules of a small object language and prove properties of its evaluation, binding and typing: Chapters 7–14 cover evaluation, substitution, type safety, annotated type inference, normalization and polymorphism. Chapters 15–20 add dependent products and universes and end with a small core type checker whose successful answers we prove sound. Chapter 21 is a supplement on values.

The book assumes some programming experience, preferably in a typed functional language. It introduces proofs and Lean from the beginning and uses only the Lean core library. The main text to read alongside is Samuel Mimram's _Program = Proof_; Pierce's _Types and Programming Languages_, Nederpelt and Geuvers's _Type Theory and Formal Proof_ and _The Little Typer_ are consulted where a chapter says so. [Sources and licences](sources/index.html) lists editions, page links and terms of use.

*How to read this book.* Chapters 1–6 form one sequence and should be read in order. Each chapter ends with three sections. *Exercises* states problems in prose and in Lean, with folded hints, and opens a Lean editor in the browser whose starter file already contains the definitions of this chapter and of the chapters it builds on. *Solutions and Further Reading* gives complete proofs with the same statements, so try the exercises first. *Sources and Formalization* names the source of each definition and exercise and says what the book build checks in Lean. The [glossary](glossary/index.html) gives the Korean equivalents of the technical terms.

To work offline, install Lean with [elan](https://lean-lang.org/install/) and use the toolchain `leanprover/lean4:v4.36.0`. Every chapter's starter file can be downloaded from its exercises and checked with `lean`; the first error marks the first statement left for you to prove.

We begin in [Chapter 1](chapter-01/index.html) by writing a shipping rule as a Lean proposition and proving it twice, once as a term and once with tactics.

{include 1 DTBook.Ch01}

{include 1 DTBook.Ch02}

{include 1 DTBook.Ch03}

{include 1 DTBook.Ch04}

{include 1 DTBook.Ch05}

{include 1 DTBook.Ch06}

{include 1 DTBook.Ch07}

{include 1 DTBook.Ch08}

{include 1 DTBook.Ch09}

{include 1 DTBook.Ch10}

{include 1 DTBook.Ch11}

{include 1 DTBook.Ch12}

{include 1 DTBook.Ch13}

{include 1 DTBook.Ch14}

{include 1 DTBook.Ch15}

{include 1 DTBook.Ch16}

{include 1 DTBook.Ch17}

{include 1 DTBook.Ch18}

{include 1 DTBook.Ch19}

{include 1 DTBook.Ch20}

{include 1 DTBook.Ch21}

{include 1 DTBook.Glossary}

{include 1 DTBook.Sources}
