import DTBook.Demo.Ch09

namespace Dep.Regression
open Check

-- The two substituted terms both contain free variables. Under the lambda
-- the lambda variable stays put, and older indices lose exactly two places.
example : inst2 (.lam (.pair (.var 0) (.pair (.var 1) (.pair (.var 2) (.var 3)))))
    (.succ (.var 0)) (.var 1) =
    .lam (.pair (.var 0) (.pair (.var 2) (.pair (.succ (.var 1)) (.var 1)))) := rfl

example : stepTy (.id .nat (.var 0) (.var 1)) =
    .id .nat (.succ (.var 1)) (.var 2) := rfl

example : sub (single .tt) (.natrec (.id .unit (.var 1) (.var 1)) (.refl (.var 0))
    (.pair (.var 1) (.pair (.var 0) (.var 2))) (.var 0)) =
    .natrec (.id .unit .tt .tt) (.refl .tt) (.pair (.var 1) (.pair (.var 0) .tt)) .tt := rfl
example : ren Nat.succ (.natrec (.var 1) (.var 0) (.pair (.var 1) (.var 2)) (.var 0)) =
    .natrec (.var 2) (.var 1) (.pair (.var 1) (.var 3)) (.var 1) := rfl

def recUnit (s n : E) := E.natrec .unit .tt s n
def reduct (deep : Bool) (t : E) := (next deep t).map Subtype.val
example : infer 16 [] (recUnit (.var 0) (.succ .zero)) = .ok .unit := rfl
example : infer 16 [] (recUnit (.var 1) (.succ .zero)) = .mismatch := rfl
example : reduct false (recUnit (.var 0) (.succ .zero)) = some (recUnit (.var 0) .zero) := rfl
example : reduct true (recUnit (.var 1) (.succ .zero)) = some .zero := rfl
example : infer 16 [.nat] (.natrec (.univ 0) .unit (.sigma .bool (.var 1)) (.var 0)) =
    .ok (.univ 0) := rfl
example : infer 16 [.nat] (.natrec (.univ 0) .unit (.sigma .bool (.var 2)) (.var 0)) =
    .mismatch := rfl
example : infer 16 [.unit, .nat] (recUnit (.var 2) (.var 1)) = .ok .unit := rfl
example : infer 16 [.tt] .zero = .mismatch := rfl
example : infer 16 [] (.natrec .zero .zero (.var 0) .zero) = .mismatch := rfl
example : infer 16 [] (.natrec .nat .tt (.var 0) .zero) = .mismatch := rfl
example : infer 16 [] (recUnit (.var 0) .tt) = .mismatch := rfl
example : infer 16 [] (.succ .tt) = .mismatch := rfl
example : infer 16 [.empty] (.absurd .tt (.var 0)) = .mismatch := rfl
example : infer 16 [] (.absurd .unit .tt) = .mismatch := rfl
example : infer 3 [.empty] (.absurd .unit (.var 0)) = .exhausted := rfl
example : infer 4 [.empty] (.absurd .unit (.var 0)) = .ok .unit := rfl
example : infer 16 [.empty] (.absurd (.univ 0) (.var 0)) = .ok (.univ 0) := rfl
example : check 16 [.empty] (.absurd .unit (.var 0)) .nat = .mismatch := rfl
example : (reduce true 1 (recUnit (.var 0) (.succ .zero))).bind (fun u => .ok u.val) =
    .exhausted := rfl
example : (reduce true 2 (recUnit (.var 0) (.succ .zero))).bind (fun u => .ok u.val) =
    .ok .tt := rfl

def delayed : E := .ann .zero .nat
example : reduct false (recUnit (.var 1) (.succ delayed)) = some delayed := rfl
example : Step (recUnit (.var 1) (.succ delayed)) (recUnit (.var 1) (.succ .zero)) :=
  .natrecArg (.succArg .annErase)
example : ¬ Step (recUnit (.var 1) (.succ delayed)) delayed := by
  intro h
  cases h with
  | natrecSucc hv => cases hv
example : Step (.absurd .unit (.ann (.var 0) .empty)) (.absurd .unit (.var 0)) :=
  .absurdArg .annErase

-- The demanded argument comes first. The remaining traversal is deep only.
example : reduct false (.succ delayed) = none := rfl
example : reduct true (.succ delayed) = some (.succ .zero) := rfl
example : reduct false (E.natrec delayed delayed delayed delayed) =
    some (E.natrec delayed delayed delayed .zero) := rfl
example : reduct false (E.natrec delayed delayed delayed (.var 0)) = none := rfl
example : reduct true (E.natrec delayed delayed delayed (.var 0)) =
    some (E.natrec .zero delayed delayed (.var 0)) := rfl
example : reduct true (E.natrec .zero delayed delayed (.var 0)) =
    some (E.natrec .zero .zero delayed (.var 0)) := rfl
example : reduct true (E.natrec .zero .zero delayed (.var 0)) =
    some (E.natrec .zero .zero .zero (.var 0)) := rfl
example : reduct true (E.natrec .zero .zero .zero (.var 0)) = none := rfl
example : reduct false (.absurd delayed delayed) = some (.absurd delayed .zero) := rfl
example : reduct false (.absurd delayed (.var 0)) = none := rfl
example : reduct true (.absurd delayed (.var 0)) = some (.absurd .zero (.var 0)) := rfl
example : reduct true (.absurd .unit (.var 0)) = none := rfl

end Dep.Regression
