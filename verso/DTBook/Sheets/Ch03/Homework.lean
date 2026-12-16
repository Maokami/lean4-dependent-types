import DTBook.Ch03

/-!
# Chapter 3 · Homework sheet

Problems that extend the language and the proofs of the chapter. Replace each `sorry` by a
definition or a proof.
-/

namespace Simple

/-! ## Homework 3.7 (Sequential local names)

The declaration `let x = a, y = b in t` binds two names one after the other. Fix its scope: the
expression `b` may mention `x`, and the body `t` may mention both `x` and `y`. In de Bruijn
indices, `t` lives in the context `B :: A :: Γ`, where `y` is `#0` and `x` is `#1`. Define it as an
abbreviation for two `letIn`s, and prove the typing rule that this scope gives. -/

def letSeq (a b t : Tm) : Tm := sorry

theorem letSeq_typed (ha : HasType Γ a A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) : HasType Γ (letSeq a b t) C := sorry

/-! ## Homework 3.8 (The first step of a sequential `let`)

When `a` is a value `v`, the first step of `let x = v, y = b in t` is β. Write the term that this
step produces: the substitution `[v/x]` goes into `b` directly and into `t` under the binder of
`y`, which is why `t` meets `lift (single v)` and not `single v`. Prove that β gives exactly this
term. -/

theorem letSeq_step (hv : Value v) :
    Step (letSeq v b t) (letIn (inst b v) (sub (lift (single v)) t)) := sorry

/-! ## Homework 3.9 (Preservation by two substitutions)

The term after the first step is typed by two uses of Theorem 2.3: the single substitution `inst`
for `b`, and the lifted substitution `lift (single v)` for `t`, which sends the context
`B :: A :: Γ` to `B :: Γ`. Prove that the term after the step keeps the type `C`. For the second
substitution use `HasType.subst` with `SubOK.lift`; `SubOK Γ (single v) (A :: Γ)` is the same
fact as in the proof of `HasType.inst`. -/

theorem letSeq_preserves (hv : HasType Γ v A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) :
    HasType Γ (letIn (inst b v) (sub (lift (single v)) t)) C := sorry

/-! ## Homework 3.10 (β preservation for an arbitrary body)

In the case β of preservation the body `b` is arbitrary. Prove the case on its own, without
calling `preservation`: invert the typing of the application, then the typing of the abstraction,
and use Theorem 2.3. Why would a proof that only handles the body `#0` hide the real work? -/

theorem beta_preserves (h : HasType Γ (.app (.lam b) v) B) :
    HasType Γ (inst b v) B := sorry

/-! ## Homework 3.11 (optional) (Deepening: why "halts" is not enough)

The attempt to prove weak normalization by induction on the typing derivation with the property
"halts" fails at App. The failure is real: in the untyped syntax of Part 1 there is a term that
has a value as its function and a value as its argument and still does not halt. Let `omegaTm`
be `(λx. x x) (λx. x x)`. Show that it steps to itself and nowhere else, and that it does not
halt. Hint: as in Section 3.6, do not induct on `Steps omegaTm u` directly. Prove a statement about
`Steps a w` for a variable start `a` with the hypothesis `a = omegaTm`. Why can Theorem 3.9 not be applied
to this term? -/

def omegaTm : Tm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

theorem omega_step : Step omegaTm omegaTm := sorry

theorem omega_only_step (h : Step omegaTm u) : u = omegaTm := sorry

theorem omega_diverges : ¬ Halts omegaTm := sorry

/-! ## Homework 3.12 (optional) (Deepening: good terms)

Compute with the logical relation of Section 3.8. Show that `flip` is good at `Bool → Bool`:
it halts, because it is a value, and it maps every good value of type `Bool` to a good term. Show
that the open term `#0` is not good at `Bool`. Which clause of the definition does each proof
use, and why does the first one need a case split on the literal that the argument reaches? -/

theorem good_flip : Good (.arr .bool .bool) flipBit := sorry

theorem not_good_var : ¬ Good .bool (.var 0) := sorry

end Simple
