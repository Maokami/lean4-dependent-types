import DTBook.Translations.Ch07

/-!
# 7장 · 연습 시트

저장한 응답을 두 번 옮겨 보자. 각 `sorry`를 증명으로 바꾼다.
-/

namespace Dep

/-! ## 연습 7.1 (중간 모드 정하기)

저장한 응답 `r : T(b)`와 증거 `h : Id(b,c)`, `k : Id(c,d)`가 있다.
안쪽 수송과 바깥쪽 수송에 필요한 가족의 인스턴스를 두 개씩 적는다.
새 태그 `d`로 패킷의 타입을 유도한다. `k`를 안쪽 수송에 두면 왜
입력에 다른 타입이 필요한지 설명한다. -/

theorem moveReply_twice_typed (hd : Has Γ d .bool) (hh : Has Γ h (.id .bool b c))
    (hk : Has Γ k (.id .bool c d)) (hr : Has Γ r (T b)) :
    Has Γ (moveReply d k (.transport (T (.var 0)) h r)) Packet := sorry

/-! ## 연습 7.2 (반사성 증거 두 개)

두 증거를 모두 `refl b`로 둔다. `b`와 `r`는 열린 채로 두고 패킷의 변환을 유도한다.
이제 모드는 `false`로, 응답은 `flip`으로 놓고 값 호출 실행의 두 걸음을 적는다.
실행에서는 어느 순서로 수송이 사라지는가? 변환에서는 순서를 바꿀 수 있는가? -/

theorem moveReply_twice_refl :
    Conv (moveReply b (.refl b) (.transport (T (.var 0)) (.refl b) r)) (.pair b r) := sorry

theorem moveReply_twice_runs :
    Steps (moveReply (.lit false) (.refl (.lit false))
      (.transport (T (.var 0)) (.refl (.lit false)) flipBit)) (.pair (.lit false) flipBit) := sorry

/-! ## 연습 7.3 (반사성 증거를 수송하기)

열린 끝점 `b`, `c`에 대해 주어진 가족 `P(x) = Id(x,b)`와 출발점의 증거
`refl b`를 쓴다. 두 인스턴스를 먼저 적고 Transport의 전제를 모은다.
과제 7.5에서는 항을 직접 만들고 타입을 유도한다. -/

theorem transportRefl_reverse (hb : Has Γ b .bool)
    (hh : Has Γ h (.id .bool b c))
    (family : Has (.bool :: Γ) (.id .bool (.var 0) (ren Nat.succ b)) (.univ 0)) :
    Has Γ (.transport (.id .bool (.var 0) (ren Nat.succ b)) h (.refl b)) (.id .bool c b) := sorry

/-! ## 연습 7.4 (패킷의 태그 바꾸기)

열린 모드 `b`, `c`에 대해 저장한 응답 `r : T(b)`와 증거 `h : Id(b,c)`가 있다.
태그가 `c`인 패킷을 Σ-Intro로 유도한다. 쌍을 만들기 전에 옮긴 응답의 타입을 적는다. -/

theorem transportPacket_typed (hc : Has Γ c .bool)
    (hh : Has Γ h (.id .bool b c)) (hr : Has Γ r (T b)) :
    Has Γ (.pair c (.transport (T (.var 0)) h r)) Packet := sorry

end Dep
