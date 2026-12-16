import DTBook.Ch07

/-!
# Chapter 7 · Solutions

The declarations of the exercise sheet and homework sheet with the same headers.
-/

namespace Dep

/-! ## Exercise 7.1 -/

-- The inner move uses T(b) and T(c); the outer move uses T(c) and T(d).
-- Putting k inside would need an input at T(c) before either move.
theorem moveReply_twice_typed (hd : Has Γ d .bool) (hh : Has Γ h (.id .bool b c))
    (hk : Has Γ k (.id .bool c d)) (hr : Has Γ r (T b)) :
    Has Γ (moveReply d k (.transport (T (.var 0)) h r)) Packet :=
  moveReply_typed hd hk (.transport (T_typed (.var .here)) hh hr)

/-! ## Exercise 7.2 -/

-- Erase the outer transport first here. Conversion can also erase the inner transport
-- first by congruence. Pair congruence lifts the reply's conversion into the packet.
theorem moveReply_twice_refl :
    Conv (moveReply b (.refl b) (.transport (T (.var 0)) (.refl b) r)) (.pair b r) :=
  .pair .refl (.trans .transportRefl .transportRefl)

-- The outer transport waits for its reply to be a value. It first lifts the inner
-- reflexivity step through Transport-Arg, after which its own reflexivity step applies.
theorem moveReply_twice_runs :
    Steps (moveReply (.lit false) (.refl (.lit false))
      (.transport (T (.var 0)) (.refl (.lit false)) flipBit)) (.pair (.lit false) flipBit) :=
  .head (.pairR .lit (.transportArg (.refl .lit) (.transportRefl .lit .lam)))
    (.head (.pairR .lit (.transportRefl .lit .lam)) .refl)

/-! ## Exercise 7.3 (Transport a reflexivity proof)

With open endpoints `b` and `c`, use the supplied family `P(x) = Id(x,b)`
and the source proof `refl b`. Write the two instances before assembling
Transport. Homework 7.5 asks you to build and type the term yourself. -/

theorem transportRefl_reverse (hb : Has Γ b .bool)
    (hh : Has Γ h (.id .bool b c))
    (family : Has (.bool :: Γ) (.id .bool (.var 0) (ren Nat.succ b)) (.univ 0)) :
    Has Γ (.transport (.id .bool (.var 0) (ren Nat.succ b)) h (.refl b)) (.id .bool c b) := by
  have source : Has Γ (.refl b) (.id .bool b (inst (ren Nat.succ b) b)) := by
    rw [inst_ren_succ]
    exact .refl hb
  have moved := Has.transport family hh source
  change Has Γ _ (.id .bool c (inst (ren Nat.succ b) c)) at moved
  rw [inst_ren_succ] at moved
  exact moved

/-! ## Exercise 7.4 (Change a packet’s tag)

With open modes `b` and `c`, you have a stored reply `r : T(b)` and evidence
`h : Id(b,c)`. Build the Σ-Intro derivation of the packet with tag `c`.
Give the type of the transported reply before forming the pair. -/

theorem transportPacket_typed (hc : Has Γ c .bool)
    (hh : Has Γ h (.id .bool b c)) (hr : Has Γ r (T b)) :
    Has Γ (.pair c (.transport (T (.var 0)) h r)) Packet := by
  have family : Has (.bool :: Γ) (T (.var 0)) (.univ 0) := T_typed (.var .here)
  have reply : Has Γ (.transport (T (.var 0)) h r) (T c) :=
    .transport family hh hr
  exact .pair Packet_typed hc reply

/-! ## Homework 7.5 -/

def replyIdSymm (b h : E) : E :=
  .transport (.id .bool (.var 0) (ren Nat.succ b)) h (.refl b)

-- The family holds b fixed on the right and varies x on the left.
-- Substitution for x cancels the raising of the free b.
theorem replyIdSymm_typed (hb : Has Γ b .bool) (hh : Has Γ h (.id .bool b c)) :
    Has Γ (replyIdSymm b h) (.id .bool c b) := by
  have family : Has (.bool :: Γ) (.id .bool (.var 0) (ren Nat.succ b)) (.univ 0) :=
    .id .bool (.var .here) hb.weaken
  have source : Has Γ (.refl b) (inst (.id .bool (.var 0) (ren Nat.succ b)) b) := by
    change Has Γ (.refl b) (.id .bool b (inst (ren Nat.succ b) b))
    rw [inst_ren_succ]
    exact .refl hb
  have moved := Has.transport family hh source
  change Has Γ (replyIdSymm b h) (.id .bool c (inst (ren Nat.succ b) c)) at moved
  rw [inst_ren_succ] at moved
  exact moved

/-! ## Homework 7.6 -/

def replyIdTrans (b h k : E) : E :=
  .transport (.id .bool (ren Nat.succ b) (.var 0)) k h

-- This time b stays fixed on the left. The evidence h is a term of the source
-- instance Id(b,c); k connects the two indices at which the family is instantiated.
theorem replyIdTrans_typed (hb : Has Γ b .bool) (hh : Has Γ h (.id .bool b c))
    (hk : Has Γ k (.id .bool c d)) :
    Has Γ (replyIdTrans b h k) (.id .bool b d) := by
  have family : Has (.bool :: Γ) (.id .bool (ren Nat.succ b) (.var 0)) (.univ 0) :=
    .id .bool hb.weaken (.var .here)
  have source : Has Γ h (inst (.id .bool (ren Nat.succ b) (.var 0)) c) := by
    change Has Γ h (.id .bool (inst (ren Nat.succ b) c) c)
    rw [inst_ren_succ]
    exact hh
  have moved := Has.transport family hk source
  change Has Γ (replyIdTrans b h k) (.id .bool (inst (ren Nat.succ b) d) d) at moved
  rw [inst_ren_succ] at moved
  exact moved

theorem replyIdTrans_refl : Conv (replyIdTrans b h (.refl c)) h :=
  .transportRefl

/-! ## Homework 7.7 (Compose reply transports)

Keep `b`, `c`, `d` and the two proofs open. Type the reply obtained by two
successive transports and the reply obtained by one transport along
`replyIdTrans b h k`. In both cases give the type `T(d)`. Explain why these
two derivations alone give no conversion between the reply expressions. -/

theorem replyTransport_composed (hb : Has Γ b .bool)
    (hh : Has Γ h (.id .bool b c)) (hk : Has Γ k (.id .bool c d))
    (hr : Has Γ r (T b)) :
    Has Γ (.transport (T (.var 0)) k (.transport (T (.var 0)) h r)) (T d) ∧
    Has Γ (.transport (T (.var 0)) (replyIdTrans b h k) r) (T d) := by
  have family : Has (.bool :: Γ) (T (.var 0)) (.univ 0) := T_typed (.var .here)
  have middle : Has Γ (.transport (T (.var 0)) h r) (T c) :=
    .transport family hh hr
  exact ⟨.transport family hk middle, .transport family (replyIdTrans_typed hb hh hk) hr⟩


-- The typings have the same type; Transport-Refl cannot erase the open evidence.
end Dep
