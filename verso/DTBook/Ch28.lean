import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "Identity and Transport" =>
%%%
tag := "ch28"
file := "chapter-28"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch28-s1"
number := false
%%%

When a program receives evidence that two modes are equal, how does it pass a reply for one mode to the other?

The chapter adds the identity type, reflexivity, and transport along a family with its computation rule. Evidence of equality becomes a value that programs pass around, unlike conversion, which the checker recognises by computation.

It proves that a stored reply can be moved to a mode with another name, writes the rules in Lean, and compares them with equality and rewriting in Lean. A section separates four kinds of sameness by who establishes them.

Every judgment so far was made by hand. Part 3 lets a program make them.
