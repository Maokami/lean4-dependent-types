import DTBook.Disclosure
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
import DTBook.Ch10
import DTBook.Ch11

open Verso.Genre Manual

#doc (Manual) "Dependent Types by Construction: From a Simple Language to a Verified Type Checker in Lean 4" =>
%%%
shortTitle := "Dependent Types by Construction"
tag := "dt-book"
%%%

A signal reader returns a Boolean in one mode and a function in another. Can we check a call before it runs, when the type of its reply depends on the input? We build the reader’s language in Lean and prove what a successful check tells us.

:::firstExercise
*Open the sheet.* Install [elan](https://lean-lang.org/install/). Download `chapter-01-exercise.lean` and open it in a Lean editor or a text editor. From the download directory, run `elan run leanprover/lean4:v4.36.0 lean chapter-01-exercise.lean`. Elan can fetch the toolchain on first use.

*Try Exercise 1.1.* Find `composeTerm`. Given `a : A`, `f : A → B` and `g : B → C`, what argument does `g` need? Follow [Section 1.4](chapter-01/index.html#ch01-v2-s10), replace that declaration’s `sorry` with a proof term, and run the command again.

*Read the result.* Lean should stop warning that `composeTerm` uses `sorry`. The other unfinished proofs still warn. For a deliberate error, try `g a`. Lean reports that `a` has type `A` where `g` expects `B`. Put your proof back.
:::

The book assumes programming experience and introduces proofs as they are needed. If Lean is new to you, start with [the two switches of Chapter 1](chapter-01/index.html#ch01-v2-s1), then read [how the rules become an inductive predicate](chapter-01/index.html#ch01-v2-s4) and [how to build a proof](chapter-01/index.html#ch01-v2-s5). If you already use Lean, [follow the two steps by hand](chapter-01/index.html#ch01-v2-s3) and skim the simple language in Chapters 1–3 before [types that compute in Chapter 4](chapter-04/index.html#ch04-v2-s1).

The same reader grows from a Boolean circuit into a function whose result type depends on its mode. We then package the mode with its reply and use equality evidence to move a reply between names for the same mode. Chapters 8 and 9 build a checker and recover derivations from its successful runs. [Chapter 10](chapter-10/index.html) adds counts, length-indexed replies and induction.

The simple language has progress, preservation, type safety and weak normalization for closed typed terms. [Chapter 11](chapter-11/index.html) proves confluence and execution safety for the dependent language. A successful check of a closed term rules out getting stuck after any finite execution prefix. A completed comparison can establish non-convertibility. The [guarantee guide](chapter-09/index.html#ch09-v2-s7) lists the evidence and the remaining questions, including termination of well-typed dependent programs.

In Codespaces the project opens the English `learn/DTBook/Sheets/Ch01/Exercise.lean`. The Korean sheet is at `learn/DTBook/Translations/Sheets/Ch01/Exercise.lean`. See [Sources and licences](sources/index.html) for the companion texts and terms of use. [Ask a question or suggest a correction from Chapter 1](chapter-01/index.html#study-together).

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

{include 1 DTBook.Glossary}

{include 1 DTBook.Sources}
