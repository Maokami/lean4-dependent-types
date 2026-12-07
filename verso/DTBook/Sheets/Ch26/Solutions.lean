import DTBook.Ch26

/-!
# Chapter 5 · Solutions

Every declaration of the exercise sheet and the homework sheet, with the same header, proved.
-/

namespace Dep

/-! ## Exercise 5.1 -/

-- The argument `m` is not a value, so App-Arg runs it inside the call; `read` is a λ, hence
-- a value, which is the premise of App-Arg.
theorem readM_first_step : Step (.app read m) (.app read (.lit true)) :=
  .appArg .lam .iteFalse

-- Three steps: the step inside `m`, then β and Case-True as in Example 5.1.
theorem readM_runs : Steps (.app read m) (.lit true) :=
  .head readM_first_step (.head (.beta .lit) (.head .elimTrue .refl))

-- The type is never executed: `T(m) ≡ T(true) ≡ Bool` is a chain of conversions.
theorem T_m_bool : Conv (T m) .bool := .trans T_m T_true

-- Theorem 5.3 at `q = m`, then the conversion above; `.bool` is `Bool : U₀`.
theorem readM_bool : Has [] (.app read m) .bool :=
  .conv (readerAt m_typed) T_m_bool .bool

/-! ## Exercise 5.2 -/

def readSwap : E := .lam (.elim (T (.var 0)) (.var 0) flipBit (.lit true))

-- The true branch is checked against `T(true) ≡ Bool`, but `flip : Bool → Bool`; the false
-- branch against `T(false) ≡ Bool → Bool`, but `true : Bool`. Premises (3) and (4) of
-- Bool-Elim would need `Bool → Bool ≡ Bool` and `Bool ≡ Bool → Bool`. The instances are computed
-- by `inst`:
theorem readSwap_expected :
    inst (T (.var 0)) (.lit true) = T (.lit true) ∧
      inst (T (.var 0)) (.lit false) = T (.lit false) :=
  ⟨rfl, rfl⟩

-- Exactly the derivation of `(read false) true : Bool` in Section 5.6, with `readSwap`.
theorem readSwap_would_type (h : Has [] readSwap (.pi .bool (T (.var 0)))) :
    Has [] (.app (.app readSwap (.lit false)) (.lit true)) .bool :=
  .app (B := .bool) (.conv (.app h .lit) T_false arr_bool_typed) .lit

-- β inside the function position, then Case-False selects the literal `true`.
theorem readSwap_runs :
    Steps (.app (.app readSwap (.lit false)) (.lit true)) (.app (.lit true) (.lit true)) :=
  .head (.appFun (.beta .lit)) (.head (.appFun .elimFalse) .refl)

-- Same argument as `BadApp.stuck_not_value` and `BadApp.stuck_no_step` in Section 5.7.
theorem readSwap_stuck (u : E) :
    ¬ Value (.app (.lit true) (.lit true)) ∧ ¬ Step (.app (.lit true) (.lit true)) u :=
  ⟨BadApp.stuck_not_value, BadApp.stuck_no_step⟩

/-! ## Exercise 5.3 -/

-- `Bool : U₀` and `b : Bool ⊢ T(b) : U₀`, so the level is `max 0 0 = 0`.
theorem readType_level : Has [] (.pi .bool (T (.var 0))) (.univ 0) :=
  Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))

-- The family as a function lands in `Bool → U₀`, a type of level `max 0 1 = 1`; the body
-- `T(z)` is checked at `U₀` under `z : Bool`.
theorem family_typed : Has [] (.lam (T (.var 0))) (.pi .bool (.univ 0)) :=
  .lam (Has.pi (i := 0) (j := 1) .bool .univ) (T_typed (.var .here))

-- `arr (.var 0) (.var 0)` is `.pi (.var 0) (.var 1)`. In `[U₀]`, `#0 : U₀`; in `[#0, U₀]`,
-- `#1 : U₀` as well, since lookup raises the stored `U₀`, which has no variables. The inner
-- product is in `U₀`; the domain `U₀` is in `U₁`; the level is `max 1 0 = 1`.
theorem polyId_level : Has [] (.pi (.univ 0) (arr (.var 0) (.var 0))) (.univ 1) :=
  Has.pi (i := 1) (j := 0) .univ
    (Has.pi (i := 0) (j := 0) (.var .here) (.var (.there .here)))

/-! ## Homework 5.4 -/

def R (b : E) : E := .ite b (arr .bool .bool) .bool

theorem R_true : Conv (R (.lit true)) (arr .bool .bool) := .iteTrue

theorem R_false : Conv (R (.lit false)) .bool := .iteFalse

theorem R_typed (h : Has Γ b .bool) : Has Γ (R b) (.univ 0) :=
  .ite h arr_bool_typed .bool

def readRev : E := .lam (.elim (R (.var 0)) (.var 0) flipBit (.lit true))

-- The same four parts as Theorem 5.3, with the conversions of `R` in place of those of `T`.
theorem readRev_typed : Has Γ readRev (.pi .bool (R (.var 0))) := by
  have piTyped : Has Γ (.pi .bool (R (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (R_typed (.var .here))
  have onBranch : Has (.bool :: Γ) flipBit (inst (R (.var 0)) (.lit true)) :=
    .conv flipBit_typed (.symm R_true) (R_typed .lit)
  have offBranch : Has (.bool :: Γ) (.lit true) (inst (R (.var 0)) (.lit false)) :=
    .conv .lit (.symm R_false) (R_typed .lit)
  exact .lam piTyped (.elim (R_typed (.var .here)) (.var .here) onBranch offBranch)

-- In this device `true` is query mode, so `readRev true` is converted to an arrow and applied.
theorem readRev_call : Has [] (.app (.app readRev (.lit true)) (.lit false)) .bool :=
  .app (B := .bool) (.conv (.app readRev_typed .lit) R_true arr_bool_typed) .lit

-- β, Case-True, then `flip false`: β and the conditional step.
theorem readRev_runs : Steps (.app (.app readRev (.lit true)) (.lit false)) (.lit true) :=
  .head (.appFun (.beta .lit))
    (.head (.appFun .elimTrue) (.head (.beta .lit) (.head .iteFalse .refl)))

/-! ## Homework 5.5 -/

-- `arr A B = .pi A (ren Nat.succ B)`, so this is `.pi (T (.var 0)) (T (.var 1))`: inside
-- the codomain the mode is `#1`.
def postFamily : E := arr (T (.var 0)) (T (.var 0))

theorem postFamily_true :
    inst postFamily (.lit true) = arr (T (.lit true)) (T (.lit true)) := rfl

-- Both sides compute to `.pi (T q) (T (ren Nat.succ q))`: the lifted substitution raises `q`
-- under the answer's binder, and so does `arr`. Lean checks this by computation, with `q`
-- left as it is.
theorem postFamily_at (q : E) : inst postFamily q = arr (T q) (T q) := rfl

-- Π-Form in `z : Bool`: the domain `T(#0)` looks up the mode at position 0, the codomain
-- `T(#1)` at position 1 of the context extended by the answer.
theorem postFamily_typed : Has (.bool :: Γ) postFamily (.univ 0) :=
  Has.pi (i := 0) (j := 0) (T_typed (.var .here)) (T_typed (.var (.there .here)))

-- The naive tree: the codomain's `#0` is the answer's binder, and instantiation leaves it.
theorem wrongFamily_true :
    inst (.pi (T (.var 0)) (T (.var 0))) (.lit true) = .pi (T (.lit true)) (T (.var 0)) :=
  rfl

/-! ## Homework 5.6 -/

def post : E :=
  .lam (.elim postFamily (.var 0) flipBit
    (.lam (.lam (.app flipBit (.app (.var 1) (.var 0))))))

-- True branch: `flip : Bool → Bool` converted to `T(true) → T(true)` by congruence of Π.
-- False branch: in `g : T(false), x : Bool`, `g` is converted to `Bool → Bool` and applied;
-- the inner λ is typed at `Bool → Bool` and converted to `T(false)`, the codomain that the
-- outer λ expects.
theorem post_typed : Has Γ post (.pi .bool postFamily) := by
  have piTyped : Has Γ (.pi .bool postFamily) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool postFamily_typed
  have trueType : Has (.bool :: Γ) (arr (T (.lit true)) (T (.lit true))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) (T_typed .lit) (T_typed .lit)
  have falseType : Has (.bool :: Γ) (arr (T (.lit false)) (T (.lit false))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) (T_typed .lit) (T_typed .lit)
  have onBranch : Has (.bool :: Γ) flipBit (inst postFamily (.lit true)) :=
    .conv flipBit_typed (.pi (.symm T_true) (.symm T_true)) trueType
  have gx : Has (.bool :: T (.lit false) :: .bool :: Γ) (.app (.var 1) (.var 0)) .bool :=
    .app (B := .bool) (.conv (.var (.there .here)) T_false arr_bool_typed) (.var .here)
  have inner : Has (T (.lit false) :: .bool :: Γ)
      (.lam (.app flipBit (.app (.var 1) (.var 0)))) (T (.lit false)) :=
    .conv (.lam (B := .bool) arr_bool_typed (.app (B := .bool) flipBit_typed gx))
      (.symm T_false) (T_typed .lit)
  have offBranch : Has (.bool :: Γ) (.lam (.lam (.app flipBit (.app (.var 1) (.var 0)))))
      (inst postFamily (.lit false)) :=
    .lam falseType inner
  exact .lam piTyped (.elim postFamily_typed (.var .here) onBranch offBranch)

-- Π-Elim with the open mode; the result type `inst postFamily (.var 0)` computes to the
-- stated arrow, as in `postFamily_at`.
theorem post_open : Has [.bool] (.app post (.var 0)) (arr (T (.var 0)) (T (.var 0))) :=
  .app post_typed (.var .here)

-- Convert `post false : T(false) → T(false)` to `(Bool → Bool) → (Bool → Bool)` by
-- congruence of Π, then apply twice.
theorem post_call :
    Has [] (.app (.app (.app post (.lit false)) flipBit) (.lit true)) .bool := by
  have half : Has [] (.app post (.lit false)) (arr (arr .bool .bool) (arr .bool .bool)) :=
    .conv (.app post_typed .lit) (.pi T_false T_false)
      (Has.pi (i := 0) (j := 0) arr_bool_typed arr_bool_typed)
  exact .app (B := .bool) (.app half flipBit_typed) .lit

-- Eight steps: β and Case-False select the composing branch, two β steps pass `flip` and
-- `true`, and `flip (flip true)` evaluates its argument first (App-Arg) before the outer call.
theorem post_runs :
    Steps (.app (.app (.app post (.lit false)) flipBit) (.lit true)) (.lit true) :=
  .head (.appFun (.appFun (.beta .lit)))
    (.head (.appFun (.appFun .elimFalse))
      (.head (.appFun (.beta .lam))
        (.head (.beta .lit)
          (.head (.appArg .lam (.beta .lit))
            (.head (.appArg .lam .iteTrue)
              (.head (.beta .lit) (.head .iteFalse .refl)))))))

end Dep
