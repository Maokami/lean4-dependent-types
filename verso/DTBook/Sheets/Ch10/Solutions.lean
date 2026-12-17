import DTBook.Ch10

/-! # Chapter 10 · Solutions

A proof or definition for every declaration. -/

namespace Dep.Ch10Sheets
open NatExamples Check

/-! ## 10.1

The three successor equations each add two successors. The zero equation accounts for the final zero. -/

theorem doubleThree : Conv (.app double (num 3)) (num 6) := by
  refine .trans .beta (.trans .natrecSucc (.succ (.succ ?_)))
  refine .trans .natrecSucc (.succ (.succ ?_))
  exact .trans .natrecSucc (.succ (.succ .natrecZero))

/-! ## 10.2

The step ignores the recursive result, so it reads index #1. -/

def pred10 (t : E) : E := .natrec .nat .zero (.var 1) t

theorem predZero10 : Conv (pred10 .zero) .zero := .natrecZero

theorem predSucc10 (t : E) : Conv (pred10 (.succ t)) t := .natrecSucc

/-! ## 10.3

The checker equates Tuple 1 with Bool × Unit when it checks the two components. -/

def trueReply10 : E := .pair (.lit true) .tt

theorem trueReplyShape10 : trueReply10 = .pair (.lit true) .tt := rfl

theorem trueReplyTyped10 : Has [] trueReply10 (Tuple (num 1)) := (check_sound (fuel := 16) rfl).2.2

/-! ## 10.4

If-False exposes Empty, giving the premise of Empty elimination. -/

def fromFalse10 : E := .lam (.absurd .bool (.var 0))

theorem fromFalseChecked10 :
    check 16 [] fromFalse10 (arr (IsTrue (.lit false)) .bool) = .ok () := rfl

/-! ## 10.5

The second operand selects the rule. A variable in that position leaves the head unchanged; the motive states the identity at that variable. -/

theorem rightZero10 (n : E) : Conv (plus n .zero) n := .natrecZero

def leftZeroProof10 : E := .lam (.natrec motive (.refl .zero) zstep (.var 0))

theorem leftZeroChecked10 : check 17 [] leftZeroProof10 (.pi .nat motive) = .ok () := rfl

def predForCancel (t : E) : E := .natrec .nat .zero (.var 1) t

def cancelSuccType : E :=
  .pi .nat (.pi .nat (.pi (.id .nat (.succ (.var 1)) (.succ (.var 0)))
    (.id .nat (.var 2) (.var 1))))

/-! ## 10.6

Inside the family, z is #0 and a is #3. The predecessor equation converts both endpoint types to the required endpoints. -/

def cancelSucc10 : E := .lam (.lam (.lam (.transport
    (.id .nat (predForCancel (.succ (.var 3))) (predForCancel (.var 0)))
    (.var 0) (.refl (predForCancel (.succ (.var 2)))))))

theorem cancelSuccChecked10 : check 64 [] cancelSucc10 cancelSuccType = .ok () := rfl

theorem cancelSuccTyped10 : Has [] cancelSucc10 cancelSuccType := (check_sound cancelSuccChecked10).2.2

/-! ## 10.7

The first run exhausts its budget. The last run reaches a failed comparison after entering the lambda with a Boolean assumption. -/

theorem doubleBudgetNine10 : check 9 [] double (arr .nat .nat) = .exhausted := rfl

theorem doubleBudgetTen10 : check 10 [] double (arr .nat .nat) = .ok () := rfl

theorem doubleWrongDomain10 : check 10 [] double (arr .bool .nat) = .mismatch := rfl

end Dep.Ch10Sheets
