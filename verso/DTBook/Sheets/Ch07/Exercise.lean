import DTBook.Ch07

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
Show the two call-by-value steps of the packet. In which order does execution remove
the transports? Can conversion erase them in either order? -/

theorem moveReply_twice_refl :
    Conv (moveReply b (.refl b) (.transport (T (.var 0)) (.refl b) r)) (.pair b r) := sorry

theorem moveReply_twice_runs :
    Steps (moveReply (.lit false) (.refl (.lit false))
      (.transport (T (.var 0)) (.refl (.lit false)) flipBit)) (.pair (.lit false) flipBit) := sorry

/-! ## Exercise 7.3 (Transport a reflexivity proof)

With open endpoints `b` and `c`, use the supplied family `P(x) = Id(x,b)`
and the source proof `refl b`. Write the two instances before assembling
Transport. Homework 7.5 asks you to build and type the term yourself. -/

theorem transportRefl_reverse (hb : Has Γ b .bool)
    (hh : Has Γ h (.id .bool b c))
    (family : Has (.bool :: Γ) (.id .bool (.var 0) (ren Nat.succ b)) (.univ 0)) :
    Has Γ (.transport (.id .bool (.var 0) (ren Nat.succ b)) h (.refl b)) (.id .bool c b) := sorry

/-! ## Exercise 7.4 (Change a packet’s tag)

With open modes `b` and `c`, you have a stored reply `r : T(b)` and evidence
`h : Id(b,c)`. Build the Σ-Intro derivation of the packet with tag `c`.
Give the type of the transported reply before forming the pair. -/

theorem transportPacket_typed (hc : Has Γ c .bool)
    (hh : Has Γ h (.id .bool b c)) (hr : Has Γ r (T b)) :
    Has Γ (.pair c (.transport (T (.var 0)) h r)) Packet := sorry

end Dep
