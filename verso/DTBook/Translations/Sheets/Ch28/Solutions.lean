import DTBook.Translations.Ch28

/-!
# 7장 · 해답

연습 시트와 과제 시트에 나온 선언을 머리 그대로 증명한다.
-/

namespace Dep

/-! ## 연습 7.1 -/

-- 안쪽 수송은 T(b)에서 T(c)로, 바깥 수송은 T(c)에서 T(d)로 옮긴다.
-- 안쪽에 k를 쓰려면 옮기기 전부터 입력의 타입이 T(c)여야 한다.
theorem moveReply_twice_typed (hd : Has Γ d .bool) (hh : Has Γ h (.id .bool b c))
    (hk : Has Γ k (.id .bool c d)) (hr : Has Γ r (T b)) :
    Has Γ (moveReply d k (.transport (T (.var 0)) h r)) Packet :=
  moveReply_typed hd hk (.transport (T_typed (.var .here)) hh hr)

/-! ## 연습 7.2 -/

-- 이 풀이는 바깥 수송부터 지운다. 변환에서는 합동으로 안쪽을 먼저 지워도 된다.
-- 응답의 변환을 쌍의 합동으로 패킷에 올린다.
theorem moveReply_twice_refl :
    Conv (moveReply b (.refl b) (.transport (T (.var 0)) (.refl b) r)) (.pair b r) :=
  .pair .refl (.trans .transportRefl .transportRefl)

-- 바깥 수송은 응답이 값이 될 때까지 기다린다. 먼저 Transport-Arg로 안쪽 수송의
-- 반사성 걸음을 올린다. 그다음 바깥 수송에 반사성 걸음을 적용한다.
theorem moveReply_twice_runs :
    Steps (moveReply (.lit false) (.refl (.lit false))
      (.transport (T (.var 0)) (.refl (.lit false)) flipBit)) (.pair (.lit false) flipBit) :=
  .head (.pairR .lit (.transportArg (.refl .lit) (.transportRefl .lit .lam)))
    (.head (.pairR .lit (.transportRefl .lit .lam)) .refl)

/-! ## 과제 7.3 -/

def replyIdSymm (b h : E) : E :=
  .transport (.id .bool (.var 0) (ren Nat.succ b)) h (.refl b)

-- 가족의 오른쪽 끝점 b는 고정하고 왼쪽 끝점 x를 바꾼다.
-- x 자리에 대입하면 자유로운 b를 올렸던 효과가 상쇄된다.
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

/-! ## 과제 7.4 -/

def replyIdTrans (b h k : E) : E :=
  .transport (.id .bool (ren Nat.succ b) (.var 0)) k h

-- 이번에는 왼쪽 끝점 b를 고정한다. 증거 h의 타입은 출발 인스턴스 Id(b,c)다.
-- k는 가족에 대입할 두 인덱스를 잇는다.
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
