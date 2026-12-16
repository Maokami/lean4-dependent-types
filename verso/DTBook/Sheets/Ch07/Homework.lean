import DTBook.Ch07

/-!
# Chapter 7 · Homework sheet

Extend the library of object terms with symmetry and transitivity, using family transport.
Replace each `sorry` by a definition or proof.
-/

namespace Dep

/-! ## Homework 7.5 (Reverse the endpoints)

From `h : Id(b,c)` derive a term of `Id(c,b)` by transporting `refl b` along `h`.
Use `P(x) := Id(x,b)`. The family binds `x`; the free `b` must be raised under that binder.
Use `Has.weaken` to lift the typing derivation for `b` under the binder.
Compute both family instances using `inst_ren_succ` from the shared substitution lemmas. -/

def replyIdSymm (b h : E) : E := sorry

theorem replyIdSymm_typed (hb : Has Γ b .bool) (hh : Has Γ h (.id .bool b c)) :
    Has Γ (replyIdSymm b h) (.id .bool c b) := sorry

/-! ## Homework 7.6 (Join two equalities)

Given `h : Id(b,c)` and `k : Id(c,d)`, derive an object term of `Id(b,d)` with one
transport. Choose an identity family whose instance at `c` is the type of `h` and
whose instance at `d` is the result type. Use `Has.weaken` to lift the fixed endpoint's
typing derivation under the family binder. State which end of the identity stays fixed
and show what happens if `k` is reflexive. -/

def replyIdTrans (b h k : E) : E := sorry

theorem replyIdTrans_typed (hb : Has Γ b .bool) (hh : Has Γ h (.id .bool b c))
    (hk : Has Γ k (.id .bool c d)) :
    Has Γ (replyIdTrans b h k) (.id .bool b d) := sorry

theorem replyIdTrans_refl : Conv (replyIdTrans b h (.refl c)) h := sorry

/-! ## Homework 7.7 (Compose reply transports)

Keep `b`, `c`, `d` and the two proofs open. Type the reply obtained by two
successive transports and the reply obtained by one transport along
`replyIdTrans b h k`. In both cases give the type `T(d)`. Explain why these
two derivations alone give no conversion between the reply expressions. -/

theorem replyTransport_composed (hb : Has Γ b .bool)
    (hh : Has Γ h (.id .bool b c)) (hk : Has Γ k (.id .bool c d))
    (hr : Has Γ r (T b)) :
    Has Γ (.transport (T (.var 0)) k (.transport (T (.var 0)) h r)) (T d) ∧
    Has Γ (.transport (T (.var 0)) (replyIdTrans b h k) r) (T d) := sorry

end Dep
