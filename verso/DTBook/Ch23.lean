import VersoManual
import DTBook.Lang.SimpleMeta
open Verso.Genre Manual

#doc (Manual) "Functions and Substitution" =>
%%%
tag := "ch23"
file := "chapter-23"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch23-s1"
number := false
%%%

When a function is called, how do we keep an inner function from capturing the outer input, and what type does the function get?

The chapter gives the circuit an input by naming it: variables as de Bruijn indices, abstraction and application, and call-by-value β, which replaces the bound variable by a value. It defines renaming and simultaneous substitution by structural recursion and shows the capture that happens when a substitution is not lifted under a binder.

It then gives simple types to functions and proves that substitution preserves types, first for renaming and then for any substitution whose terms have the right types. Determinism of Chapter 1 is extended to the new rules.

Typing and execution are still separate judgments. Whether a type survives execution is the question of Chapter 3.
