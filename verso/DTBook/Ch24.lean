import VersoManual
import DTBook.Lang.SimpleMeta
open Verso.Genre Manual

#doc (Manual) "Type Safety" =>
%%%
tag := "ch24"
file := "chapter-24"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch24-s1"
number := false
%%%

Does a closed program that passes the type checker never get stuck while it runs?

The chapter separates stuck terms from values, introduces local names as an abbreviation for an applied abstraction, and follows the types of every intermediate expression along an execution path.

It proves the canonical forms lemma, progress and preservation, and their corollary: no term reached from a closed well-typed term is stuck. The Lean section explains the elimination of disjunctions and existentials and the tactics that the proofs need.

Safety says nothing about reaching a value, and the rule that both branches have the same type forbids the two modes of the reader. That restriction opens Part 2.
