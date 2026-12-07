import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "Dependent Pairs" =>
%%%
tag := "ch27"
file := "chapter-27"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch27-s1"
number := false
%%%

When we take out a reply without knowing which call produced it, where does its type come from?

The chapter stores the mode together with the reply in a dependent pair, whose first component determines the type of the second, and gives the rules for pairs and the two projections with their computation rules.

It proves that a packet consumer has a type from packets to Bool, writes the rules in Lean, and compares them with the dependent pairs of Lean. An application with vectors and bounded indices shows tags with more than two values.

A reply can be moved only to the same mode under the same name. Chapter 7 moves it along evidence that two modes are equal.
