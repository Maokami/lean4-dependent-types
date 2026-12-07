import VersoManual
import DTBook.Lang.SimpleMeta
open Verso.Genre Manual

#doc (Manual) "One-Step Semantics" =>
%%%
tag := "ch22"
file := "chapter-22"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch22-s1"
number := false
%%%

When a nested circuit takes one step, why is the next expression determined?

The chapter reads the first circuit of the signal reader, a conditional whose condition is itself a conditional, and gives three rules for one step of computation: take the selected branch when the condition is a literal, and lift a step of the condition to the whole conditional.

It draws the derivation of each step, writes the rules as an inductive predicate in Lean, and proves that one step is deterministic by induction on the first derivation. Lean is taught from the start: inductive types, theorems, and the first tactics.

The chapter ends where its rules stop: an application of a function to an input has no rule yet, which is where Chapter 2 begins.
