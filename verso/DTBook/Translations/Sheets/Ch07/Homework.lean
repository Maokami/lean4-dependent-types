import DTBook.Translations.Ch07

/-!
# 7장 · 과제 시트

가족을 따라 수송해 대칭과 추이를 나타내는 대상항을 더한다.
각 `sorry`를 정의 또는 증명으로 바꾼다.
-/

namespace Dep

/-! ## 과제 7.5 (끝점 뒤집기)

`h : Id(b,c)`를 따라 `refl b`를 수송해 `Id(c,b)`의 항을 유도한다.
가족은 `P(x) := Id(x,b)`를 쓴다. 가족은 `x`를 묶으므로 자유롭게 남는 `b`를
그 바인더 아래에서 올려야 한다. `Has.weaken`으로 `b`의 타입 유도를 올린다.
공유 치환 보조정리 `inst_ren_succ`로 가족의 두 인스턴스를 계산한다. -/

def replyIdSymm (b h : E) : E := sorry

theorem replyIdSymm_typed (hb : Has Γ b .bool) (hh : Has Γ h (.id .bool b c)) :
    Has Γ (replyIdSymm b h) (.id .bool c b) := sorry

/-! ## 과제 7.6 (두 등식 잇기)

`h : Id(b,c)`와 `k : Id(c,d)`를 받아 수송 한 번으로 `Id(b,d)`의 대상항을 유도한다.
`c`를 넣으면 `h`의 타입, `d`를 넣으면 결과 타입이 되는 동일성 가족을 고른다.
고정한 끝점의 타입 유도는 `Has.weaken`으로 가족의 바인더 아래에 옮긴다.
어느 끝점을 고정했는지 적고, `k`가 반사성이면 어떻게 계산되는지 보인다. -/

def replyIdTrans (b h k : E) : E := sorry

theorem replyIdTrans_typed (hb : Has Γ b .bool) (hh : Has Γ h (.id .bool b c))
    (hk : Has Γ k (.id .bool c d)) :
    Has Γ (replyIdTrans b h k) (.id .bool b d) := sorry

theorem replyIdTrans_refl : Conv (replyIdTrans b h (.refl c)) h := sorry

/-! ## 과제 7.7 (응답 수송 합성하기)

`b`, `c`, `d`와 두 증거를 열린 채로 둔다. 두 번 수송한 응답과
`replyIdTrans b h k`를 따라 한 번 수송한 응답의 타입이 각각 `T(d)`임을
유도한다. 두 유도만으로 두 응답식 사이의 변환을 얻을 수 없는 이유를 설명한다. -/

theorem replyTransport_composed (hb : Has Γ b .bool)
    (hh : Has Γ h (.id .bool b c)) (hk : Has Γ k (.id .bool c d))
    (hr : Has Γ r (T b)) :
    Has Γ (.transport (T (.var 0)) k (.transport (T (.var 0)) h r)) (T d) ∧
    Has Γ (.transport (T (.var 0)) (replyIdTrans b h k) r) (T d) := sorry

end Dep
