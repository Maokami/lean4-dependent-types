import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "Soundness of the Checker" =>
%%%
tag := "ch30"
file := "chapter-30"
number := false
%%%

This chapter of the new edition is being written. Until it replaces this page, the outline below states what it will contain.

# Plan of the Chapter
%%%
tag := "ch30-s1"
number := false
%%%

If the checker succeeds on a term, can a person derive the same type with the rules alone?

The chapter states soundness for synthesis and for checking: a success gives a well-formed context, a derivation, and in checking a classified expected type. It assembles the application case, where the checker must also establish that the target product is a type.

The proofs follow the definition of the checker by induction on its budget. From the success of the checker on the reader the chapter recovers the derivations that Chapter 5 drew by hand.

Soundness goes one way. A rejection does not prove that no derivation exists, and completeness is outside the scope of this book.
