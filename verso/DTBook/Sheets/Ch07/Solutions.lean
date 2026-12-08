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

/-! ## Homework 7.3 -/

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

/-! ## Homework 7.4 -/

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

end Dep
