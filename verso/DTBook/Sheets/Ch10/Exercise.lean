import DTBook.Ch10

/-! # Chapter 10 · Exercises

Fill in each unfinished declaration. -/

namespace Dep.Ch10Sheets
open NatExamples Check

/-! ## 10.1

Reduce double 3 on paper. Write the β step and every elimination step, including the congruence that lets you work under successors. Then give the conversion derivation. -/

theorem doubleThree : Conv (.app double (num 3)) (num 6) := sorry

/-! ## 10.2

Define the predecessor by elimination. It returns zero at zero. In the successor case choose the predecessor itself, and justify both equations for the definition you supplied. -/

def pred10 (t : E) : E := sorry

theorem predZero10 : Conv (pred10 .zero) .zero := sorry

theorem predSucc10 (t : E) : Conv (pred10 (.succ t)) t := sorry

/-! ## 10.3

Write a value for a single true reply and derive its type. First calculate Tuple 1. Then use Σ-Intro and conversion, or check it and recover a derivation by soundness. -/

def trueReply10 : E := sorry

theorem trueReplyShape10 : trueReply10 = .pair (.lit true) .tt := sorry

theorem trueReplyTyped10 : Has [] trueReply10 (Tuple (num 1)) := sorry

/-! ## 10.4

Compute IsTrue false. In a function that assumes evidence of this type, use Empty elimination to return a Boolean. Specify the body and verify the result with the checker. -/

def fromFalse10 : E := sorry

theorem fromFalseChecked10 :
    check 16 [] fromFalse10 (arr (IsTrue (.lit false)) .bool) = .ok () := sorry

end Dep.Ch10Sheets
