import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "Bidirectional Type Checking" =>
%%%
tag := "ch29"
file := "chapter-29"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch29-s1"
number := false
%%%

In which order must the rules be applied so that a machine can make a judgment without a person choosing the derivation?

The chapter splits typing into synthesis, which returns a type, and checking against an expected type, and adds type annotations. It reduces a type until its head shows a product and compares two types while recording evidence of their conversion.

The checker is a Lean function with a budget and three answers: success, mismatch, and an exhausted budget. The chapter follows it on the reader and proves that a successful comparison yields conversion evidence.

Nothing yet guarantees that a success of the checker gives a derivation by the rules of Chapters 4 to 7. Chapter 9 proves it.
