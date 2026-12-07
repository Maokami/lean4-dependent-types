import DTBook.Ch28

/-!
# Chapter 7 · Exercise sheet

Move a stored reply twice. Replace each `sorry` by a proof.
-/

namespace Dep

/-! ## Exercise 7.1 (Choosing the intermediate mode)

You have a saved reply `r : T(b)`, evidence `h : Id(b,c)` and evidence `k : Id(c,d)`.
Write down the two instances of the family requested by the inner transport, then do
the same for the outer transport. Derive the type of the packet with new tag `d`.
Explain why placing `k` on the inner transport would require a different input type. -/

theorem moveReply_twice_typed (hd : Has Γ d .bool) (hh : Has Γ h (.id .bool b c))
    (hk : Has Γ k (.id .bool c d)) (hr : Has Γ r (T b)) :
    Has Γ (moveReply d k (.transport (T (.var 0)) h r)) Packet := sorry

/-! ## Exercise 7.2 (Two reflexivity proofs)

Let both pieces of evidence be `refl b`. Derive the conversion of the packet, leaving
both `b` and `r` open. Now instantiate the mode at `false` and the reply at `flip`.
Show the two call-by-value steps of the packet. Which transport disappears first in
execution, and which transport can be erased first by conversion? -/

theorem moveReply_twice_refl :
    Conv (moveReply b (.refl b) (.transport (T (.var 0)) (.refl b) r)) (.pair b r) := sorry

theorem moveReply_twice_runs :
    Steps (moveReply (.lit false) (.refl (.lit false))
      (.transport (T (.var 0)) (.refl (.lit false)) flipBit)) (.pair (.lit false) flipBit) := sorry

end Dep
