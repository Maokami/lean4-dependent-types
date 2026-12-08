import DTBook.Ch09

/-!
# Chapter 9 · Homework sheet

Problems that separate a rejection by the checker from a claim about derivations. For
each rejection, prove the response, then prove the corresponding declarative claim when
it can be proved, or reduce it as far as the rules of this book allow. Replace each
`sorry` by a proof.
-/

namespace Dep.Check

def homeworkReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

/-! ## Homework 9.5 (A rejected term with a type)

Synthesis rejects the application `(λx. x) true`. Find the failed test. Derive the type
`Bool` with the rules of Chapter 5. Then add one annotation so that synthesis accepts the
term, and recover the derivation of the annotated term from the success. -/

theorem identityCall_rejected :
    infer 32 [] (.app (.lam (.var 0)) (.lit true)) = .mismatch := sorry

theorem identityCall_typed :
    Has [] (.app (.lam (.var 0)) (.lit true)) .bool := sorry

theorem identityCall_annotated :
    Has [] (.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)) .bool := sorry

/-! ## Homework 9.6 (A budget that runs out)

Find the smallest budget at which the reader checks at `Πb:Bool. T(b)`. Prove that one
less gives `exhausted`. What does Theorem 9.2 say about the smaller run? -/

theorem homeworkReader_budget :
    check 9 [] homeworkReader (.pi .bool (T (.var 0))) = .exhausted ∧
      check 10 [] homeworkReader (.pi .bool (T (.var 0))) = .ok () := sorry

/-! ## Homework 9.7 (A rejection that the rules do not settle)

The checker rejects `U₀ : U₀`. Prove the rejection. Then show, by induction on the
derivation, that every type derived for `U₀` is convertible from `U₁`, and conclude that a
derivation of `U₀ : U₀` would make `U₁` and `U₀` convertible. Which theorem would finish
the argument, and why is it beyond this book? -/

theorem selfMember_rejected : check 32 [] (.univ 0) (.univ 0) = .mismatch := sorry

theorem univ_types {Γ : List E} {l : Nat} {X : E} (h : Has Γ (.univ l) X) :
    Conv (.univ (l+1)) X := sorry

theorem selfMember_reduces (h : Has [] (.univ 0) (.univ 0)) :
    Conv (.univ 1) (.univ 0) := sorry

end Dep.Check
