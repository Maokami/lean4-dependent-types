import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "Computation in Types" =>
%%%
tag := "ch25"
file := "chapter-25"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch25-s1"
number := false
%%%

Can we write down the type of the value that the reader returns before we know its mode?

The chapter puts terms and types in one grammar, adds universes and well-formed contexts, and defines conversion: the least congruence and equivalence that contains the computation rules. With conversion a conditional can choose between two types.

It proves that the family of reply types is a type for every condition of type Bool and computes it on the two literals. It also proves that every derivation of Part 1 translates into a derivation of the new grammar, so the earlier examples are not discarded. A section separates three kinds of sameness: Lean equality of syntax trees, conversion, and definitional equality in Lean.

Types can now be chosen, but no term yet returns a value of the chosen type. Chapter 5 builds that term.
