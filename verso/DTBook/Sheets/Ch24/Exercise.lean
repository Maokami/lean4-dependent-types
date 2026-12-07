import DTBook.Ch24

/-!
# Chapter 3 · Exercise sheet

Counterexamples and short proofs about type safety. Replace each `sorry` by a proof. The
declarations of the chapter are available: `Stuck`, `letIn`, `canonical_bool`, `canonical_arr`,
`progress`, `preservation`, `reachableType`, `safety`, the examples `m`, `flipBit`, `flipLet` and
the shared lemmas `HasType.inst` and `Steps.trans`.
-/

namespace Simple

/-! ## Exercise 3.1 (Where progress fails)

Theorem 3.2 asks for a closed term that has a type. Drop each condition in turn and find a
counterexample.

(a) The variable `f : Bool → Bool` of the context `[Bool → Bool]` applied to `true` has a type
and is stuck. Which of the six step rules would have to apply, and what does each one need?

(b) The conditional whose condition is the abstraction `λx. x` is closed and stuck. Show that it
has no type, in agreement with Corollary 3.4. -/

theorem open_counterexample :
    HasType [.arr .bool .bool] (.app (.var 0) (.lit true)) .bool ∧
      Stuck (.app (.var 0) (.lit true)) := sorry

theorem closed_counterexample :
    (¬ ∃ A, HasType [] (.ite (.lam (.var 0)) (.lit true) (.lit false)) A) ∧
      Stuck (.ite (.lam (.var 0)) (.lit true) (.lit false)) := sorry

/-! ## Exercise 3.2 (Safe, but not typed)

A term can run without getting stuck and still have no type. The conditional `if true then true
else flip` selects its first branch, but the rule If asks for one type for both branches. Show
both facts. This is why Corollary 3.4 is an implication and not an equivalence. -/

theorem safe_but_untyped :
    (¬ ∃ A, HasType [] (.ite (.lit true) (.lit true) flipBit) A) ∧
      Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) := sorry

/-! ## Exercise 3.3 (Preservation along a concrete path)

Run `flip (flip true)` by hand, one step per line, and write the type of every intermediate term.
Then prove the three statements below: the type of the start, the whole path, and the type of the
term after the first step, which you should obtain from the first step with `preservation` and not
by a new derivation. -/

def flipTwice : Tm := .app flipBit (.app flipBit (.lit true))

theorem flipTwice_typed : HasType [] flipTwice .bool := sorry

theorem flipTwice_runs : Steps flipTwice (.lit true) := sorry

theorem flipTwice_middle :
    HasType [] (.app flipBit (.ite (.lit true) (.lit false) (.lit true))) .bool := sorry

/-! ## Exercise 3.4 (Taking a conjunction and a disjunction apart)

From `A ∧ (B ∨ C)` and a rule `B → C` we get `A ∧ C`. Before writing tactics, write down the type
of each component of `h` and draw the two cases: the one where the disjunction was made with
`Or.inl` and the one where it was made with `Or.inr`. In which case is `f` unnecessary? This is
the pattern of the proof of progress: a pair is taken apart by `obtain`, a disjunction by
`rcases`. -/

theorem collapseOr {A B C : Prop} (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := sorry

/-! ## Exercise 3.5 (Stuck is the negation of progress)

A term is stuck exactly when neither alternative of progress holds. Prove the equivalence by hand
with `rcases` and `obtain`, then see which `simp` call proves it in one line. -/

theorem stuck_iff (t : Tm) : Stuck t ↔ ¬ (Value t ∨ ∃ u, Step t u) := sorry

/-! ## Exercise 3.6 (A value that still contains a redex)

Under call by value the abstraction `λy. m` is a value although its body `m` takes a step. Run
`(λx. x) (λy. m)`. The path ends at a term that is a value, and that term is not free of
redexes. Does the execution have to continue? Prove the four facts together: the path, that the result is
a value, that its body takes a step, and that the result takes no step itself. -/

def idLam : Tm := .lam (.var 0)

theorem body_redex_path :
    Steps (.app idLam (.lam m)) (.lam m) ∧ Value (.lam m) ∧ (∃ u, Step m u) ∧
      ∀ u, ¬ Step (.lam m) u := sorry

end Simple
