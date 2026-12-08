import DTBook.Translations.Ch27

/-!
# 6장 · 연습 시트

6장의 패킷 소비 함수에 대한 계산과 짧은 증명 문제다. 각 `sorry`를 증명이나 정의로 바꾼다.
정의 `T`, `m`, `Packet`, `consume`, `pairTT`, 정리 `consume_typed`, `pairTT_typed`와 4장의 사실,
그리고 치환 보조정리 `Has.inst`(보조정리 5.4)와 `Has.subst`를 쓸 수 있다.
-/

namespace Dep

/-! ## 연습 6.1 (소비 함수 실행하기)

응답이 이미 계산된 예 6.2의 패킷 `⟨false, flip⟩`와, 첫째 성분이 아직 값이 아닌 패킷 `⟨m, true⟩`에서
소비 함수의 실행을 한 줄에 한 걸음씩 손으로 적는다. 두 번째 실행의 첫 걸음은 Pair-L이다. 그런
다음 아래 세 진술을 증명한다. 두 실행과 두 번째 호출의 타입이다. 타입에서는 예 6.4처럼 변환
`T(m) ≡ T(true) ≡ Bool`로 응답 `true`가 타입 `T(m)`을 가진다. -/

theorem consume_flip :
    Steps (.app consume (.pair (.lit false) flipBit)) (.lit false) := sorry

theorem consume_m_runs :
    Steps (.app consume (.pair m (.lit true))) (.lit true) := sorry

theorem consume_m_typed : Has [] (.app consume (.pair m (.lit true))) .bool := sorry

/-! ## 연습 6.2 (사영으로 쌍 풀기)

`let ⟨b, r⟩ = p in e`는 패킷 `p`의 두 성분을 본체 `e`에 묶는다. `e`는 문맥
`Γ, b:Bool, r:T(b)`, 곧 리스트 `T (.var 0) :: .bool :: Γ`에서 산다. 아래 정의는 치환을 두 번
쓴다. 먼저 첫째 성분을 `b`에, 그다음 둘째 성분을 `r`에 넣는다. 바인더 `r` 밑에서 첫 치환은
들어 올린 치환 `lift (single (.fst p))`이다.

먼저 `a : A`일 때 `single a`가 `A :: Γ`를 `Γ`로 보냄을 증명한다. 보조정리 5.4의 핵심이다.
`SubOK`은 조회에 대해 전칭이므로 `intro i C hl`과 `cases hl`로 시작한다. `#0`의 경우 항목은 올린
타입 `ren Nat.succ A`이고, `inst_ren_succ`가 그 구체화를 `A`로 되돌린다. `#(i+1)`의 경우
변수는 `Has.var`에 따라 앞 문맥의 변수로 남는다.
그다음 본체가 타입을 지킴을 증명한다. `e`의 타입 `C`도 두 단계로 치환된다. 첫 치환 뒤 `r`의
타입은 `T(fst p)`이고, `snd p`는 Σ-Snd에 따라 정확히 이 타입이다. -/

def letPair (p e : E) : E := inst (sub (lift (single (.fst p))) e) (.snd p)

theorem single_ok (ha : Has Γ a A) : SubOK Γ (single a) (A :: Γ) := sorry

theorem letPair_typed (hp : Has Γ p Packet) (he : Has (T (.var 0) :: .bool :: Γ) e C) :
    Has Γ (letPair p e) (inst (sub (lift (single (.fst p))) C) (.snd p)) := sorry

/-! 확인으로, 본체 `r`(인덱스 `#0`)는 풀면 둘째 성분이 된다. -/

theorem letPair_answer : letPair pairTT (.var 0) = .snd pairTT := sorry

/-! ## 연습 6.3 (타입 안의 사영)

6.3절은 조건식의 합동과 계산식 `fst ⟨a, b⟩ ≡ a`로 `T(fst ⟨false, flip⟩)`를 `T(false)`로 바꾼다.
패킷 `⟨true, true⟩`에 같은 일을 하고, 사영 `snd ⟨true, true⟩`가 불 값임을 증명한다. 그런 다음
`⟨false, flip⟩`의 둘째 성분을 신호 `true`에 호출하는 항의 타입을 매기고 실행한다. -/

theorem T_fst_pairTT : Conv (T (.fst pairTT)) .bool := sorry

theorem sndTT_bool : Has [] (.snd pairTT) .bool := sorry

theorem sndFlip_call :
    Has [] (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) .bool := sorry

theorem sndFlip_runs :
    Steps (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) (.lit false) := sorry

/-! ## 연습 6.4 (의존하지 않는 쌍)

가족이 자기 변수를 무시하면 `Σx:Bool.Bool`은 불 값 둘의 곱이고, Σ-Snd는 `snd p`에 타입
`Bool`을 그대로 준다. 가족이 `.bool`이므로 `inst .bool (.fst p)`가 `.bool`이기 때문이다.
함수 `swap = λp. ⟨snd p, fst p⟩`를 정의하고, 타입 `(Σx:Bool.Bool) → (Σx:Bool.Bool)`를 유도하고,
`⟨true, false⟩`에서 실행한다. -/

def swap : E := sorry

theorem swap_typed : Has Γ swap (arr (.sigma .bool .bool) (.sigma .bool .bool)) := sorry

theorem swap_runs :
    Steps (.app swap (.pair (.lit true) (.lit false))) (.pair (.lit false) (.lit true)) := sorry

end Dep
