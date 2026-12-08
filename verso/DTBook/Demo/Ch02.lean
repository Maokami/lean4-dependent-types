import DTBook.Lang.SimpleMeta

namespace Simple

private theorem valueCannotStep (hv : Value t) (hs : Step t u) : False := by
  cases hv with
  | lit => cases hs
  | lam => cases hs

/-- Theorem 2.4: call-by-value execution has at most one next term. -/
theorem step_deterministic (h : Step t u) (k : Step t w) : u = w := by
  induction h generalizing w with
  | iteCond hc ih =>
    cases k with
    | iteCond hc' => rw [ih hc']
    | iteTrue => exact False.elim (valueCannotStep Value.lit hc)
    | iteFalse => exact False.elim (valueCannotStep Value.lit hc)
  | iteTrue =>
    cases k with
    | iteCond hc => exact False.elim (valueCannotStep Value.lit hc)
    | iteTrue => rfl
  | iteFalse =>
    cases k with
    | iteCond hc => exact False.elim (valueCannotStep Value.lit hc)
    | iteFalse => rfl
  | appFun hf ih =>
    cases k with
    | appFun hf' => rw [ih hf']
    | appArg hv _ => exact False.elim (valueCannotStep hv hf)
    | beta _ => exact False.elim (valueCannotStep Value.lam hf)
  | appArg hv ha ih =>
    cases k with
    | appFun hf => exact False.elim (valueCannotStep hv hf)
    | appArg _ ha' => rw [ih ha']
    | beta hv' => exact False.elim (valueCannotStep hv' ha)
  | beta hv =>
    cases k with
    | appFun hf => exact False.elim (valueCannotStep Value.lam hf)
    | appArg _ ha => exact False.elim (valueCannotStep hv ha)
    | beta _ => rfl

end Simple
