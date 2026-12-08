import DTBook.Translations.Ch27

/-!
# 6장 · 해답

연습 시트와 과제 시트의 모든 선언을 같은 머리로 증명한다.
-/

namespace Dep

/-! ## 연습 6.1 -/

-- 패킷은 값이므로 β가 패킷을 `p` 자리에 넣는다. 이어서 첫째 사영과 case가 둘째 가지
-- `λg. g true`를 고르고, 둘째 사영이 `flip`을 돌려주며, β 두 번과 조건식이 마무리한다.
theorem consume_flip :
    Steps (.app consume (.pair (.lit false) flipBit)) (.lit false) :=
  .head (.beta (.pair .lit .lam))
   (.head (.appFun (.elimCond (.fstPair .lit .lam)))
    (.head (.appFun .elimFalse)
     (.head (.appArg .lam (.sndPair .lit .lam))
      (.head (.beta .lam) (.head (.beta .lit) (.head .iteTrue .refl))))))

-- Pair-L이 `m`을 계산하고, 그다음은 예 6.1과 같은 소비 함수의 다섯 걸음이다.
theorem consume_m_runs :
    Steps (.app consume (.pair m (.lit true))) (.lit true) :=
  .head (.appArg .lam (.pairL .iteFalse))
   (.head (.beta (.pair .lit .lit))
    (.head (.appFun (.elimCond (.fstPair .lit .lit)))
     (.head (.appFun .elimTrue)
      (.head (.appArg .lam (.sndPair .lit .lit)) (.head (.beta .lit) .refl)))))

-- 응답 `true`의 타입은 `T(m)`이다. `Bool ≡ T(true) ≡ T(m)`이기 때문이다. 이어서 Σ-Intro가
-- 패킷을 주고, 화살표 `Packet → Bool`에 대한 Π-Elim이 호출을 준다.
theorem consume_m_typed : Has [] (.app consume (.pair m (.lit true))) .bool :=
  .app (B := .bool) consume_typed
    (.pair Packet_typed m_typed
      (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed)))

/-! ## 연습 6.2 -/

def letPair (p e : E) : E := inst (sub (lift (single (.fst p))) e) (.snd p)

-- 보조정리 5.4의 증명이다. `#0`은 타입이 `A`인 `a`로 가고 다른 인덱스는 하나씩 내려간다.
-- 올린 항목 `ren succ A`를 구체화하면 `A`로 돌아온다.
theorem single_ok (ha : Has Γ a A) : SubOK Γ (single a) (A :: Γ) := by
  intro i C hl
  cases hl with
  | here =>
    show Has Γ a (Dep.inst (ren Nat.succ A) a)
    rw [inst_ren_succ]
    exact ha
  | there hl =>
    show Has Γ (.var _) (Dep.inst (ren Nat.succ _) a)
    rw [inst_ren_succ]
    exact .var hl

-- 첫 치환은 `b` 자리에 `fst p : Bool`을 `r` 밑으로 들어 올려 넣는다. 새 문맥은 치환 뒤 `r`의
-- 타입 `T(fst p)`로 시작한다. 둘째 치환의 `snd p`는 Σ-Snd에 따라 그 타입이므로 `Has.inst`가
-- 마무리한다.
theorem letPair_typed (hp : Has Γ p Packet) (he : Has (T (.var 0) :: .bool :: Γ) e C) :
    Has Γ (letPair p e) (inst (sub (lift (single (.fst p))) C) (.snd p)) := by
  have h1 := he.subst (SubOK.lift (A := T (.var 0)) (single_ok (Has.fst hp)))
  exact Has.inst (Has.snd (B := T (.var 0)) hp) h1

-- `sub (lift σ) (.var 0)`은 `.var 0`이고, `#0`을 구체화하면 `snd p`가 된다.
theorem letPair_answer : letPair pairTT (.var 0) = .snd pairTT := rfl

/-! ## 연습 6.3 -/

-- 조건식의 합동에 `fst ⟨true, true⟩ ≡ true`를 쓰고, 이어서 `T(true) ≡ Bool`이다.
theorem T_fst_pairTT : Conv (T (.fst pairTT)) .bool :=
  .trans (.ite .fstPair .refl .refl) T_true

-- Σ-Snd가 `T(fst ⟨true, true⟩)`를 주고, 이것은 `Bool`로 변환된다.
theorem sndTT_bool : Has [] (.snd pairTT) .bool :=
  .conv (.snd (A := .bool) (B := T (.var 0)) pairTT_typed) T_fst_pairTT .bool

-- 성분의 타입은 `T(fst ⟨false, flip⟩) ≡ T(false) ≡ Bool → Bool`이다.
theorem sndFlip_call :
    Has [] (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) .bool :=
  .app (B := .bool)
    (.conv (.snd (A := .bool) (B := T (.var 0))
      (.pair Packet_typed .lit
        (.conv flipBit_typed (.symm T_false) (T_typed .lit))))
      (.trans (.ite .fstPair .refl .refl) T_false) arr_bool_typed) .lit

-- 함수 자리의 Snd-Pair, 이어서 2장의 호출이다.
theorem sndFlip_runs :
    Steps (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) (.lit false) :=
  .head (.appFun (.sndPair .lit .lam))
    (.head (.beta .lit) (.head .iteTrue .refl))

/-! ## 연습 6.4 -/

def swap : E := .lam (.pair (.snd (.var 0)) (.fst (.var 0)))

-- `Bool × Bool`에서는 두 성분이 모두 불 값이므로 구체화한 뒤 `snd p : Bool`이고, 인덱스를 하나
-- 올린 가족 `.bool`은 다시 `.bool`이다.
theorem swap_typed : Has Γ swap (arr (.sigma .bool .bool) (.sigma .bool .bool)) := by
  have hS : Has Γ (.sigma .bool .bool) (.univ 0) :=
    Has.sigma (i := 0) (j := 0) .bool .bool
  have hS' : Has (.sigma .bool .bool :: Γ) (.sigma .bool .bool) (.univ 0) :=
    Has.sigma (i := 0) (j := 0) .bool .bool
  have hp : Has (.sigma .bool .bool :: Γ) (.var 0) (.sigma .bool .bool) := .var .here
  exact .lam (Has.pi (i := 0) (j := 0) hS hS')
    (.pair hS' (.snd (B := .bool) hp) (.fst hp))

-- β가 쌍을 `p` 자리에 넣고, 두 사영은 새 쌍 안에서 왼쪽부터 차례로 계산된다.
theorem swap_runs :
    Steps (.app swap (.pair (.lit true) (.lit false))) (.pair (.lit false) (.lit true)) :=
  .head (.beta (.pair .lit .lit))
   (.head (.pairL (.sndPair .lit .lit))
    (.head (.pairR .lit (.fstPair .lit .lit)) .refl))


/-! ## 과제 6.5 -/

def Packet2 : E := .sigma .bool (.sigma (T (.var 0)) .bool)

-- Σ-Form을 두 번 쓴다. 안쪽 가족 `.bool`은 바인더 둘 밑의 타입이고, `T(#0)`은 정리 4.3에 따라
-- 바인더 하나 밑의 타입이다.
theorem Packet2_typed : Has Γ Packet2 (.univ 0) :=
  Has.sigma (i := 0) (j := 0) .bool
    (Has.sigma (i := 0) (j := 0) (T_typed (.var .here)) .bool)

-- 안쪽 쌍은 모드 자리에 `m`을 넣은 안쪽 Σ 타입에 대해 검사한다. 첫째 성분 `true`는 변환으로
-- `T(m)`의 원소이고, 둘째 성분은 `false : Bool`이며, 안쪽 형성 전제는 `Σ_:T(m).Bool : U₀`이다.
theorem packet2_m :
    Has [] (.pair m (.pair (.lit true) (.lit false))) Packet2 :=
  .pair Packet2_typed m_typed
    (.pair (Has.sigma (i := 0) (j := 0) (T_typed m_typed) .bool)
      (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed)) .lit)

-- `snd #0`의 타입은 `Σ_:T(fst #0).Bool`이고, 여기에 `snd`를 한 번 더 하면 타입이 `Bool`이다.
theorem packet2_bit : Has [Packet2] (.snd (.snd (.var 0))) .bool :=
  .snd (A := T (.fst (.var 0))) (B := .bool)
    (.snd (A := .bool) (B := .sigma (T (.var 0)) .bool) (.var .here))

/-! ## 과제 6.6 -/

-- 변환은 조건식에 대해 합동이다. 가지 `Bool`과 `Bool → Bool`은 그대로이다.
theorem T_congr (h : Conv a a') : Conv (T a) (T a') := .ite h .refl .refl

-- `b : T(a)`는 변환 규칙과 `T_congr`로 `T(a')`에 이어지고, `T(a')`가 타입이라는 전제는
-- 정리 4.3에서 온다.
theorem packet_first_conv (ha : Has Γ a .bool) (hb : Has Γ b (T a)) (h : Conv a a')
    (ha' : Has Γ a' .bool) : Has Γ (.pair a' b) Packet :=
  .pair Packet_typed ha' (.conv hb (T_congr h) (T_typed ha'))

-- 응답 `true`의 타입은 `T(m)`이다. `Bool ≡ T(true) ≡ T(m)`이기 때문이다.
theorem packet_m_true : Has [] (.pair m (.lit true)) Packet :=
  .pair Packet_typed m_typed (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed))

-- `⟨m, true⟩`의 첫 걸음은 `m`을 `true`로 바꾸고, `m ≡ true`가 `m_conv`이다.
theorem packet_after_step : Has [] (.pair (.lit true) (.lit true)) Packet :=
  packet_first_conv m_typed (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed)) m_conv .lit

end Dep

namespace LeanPairs

/-! ## 과제 6.7 -/

def checkWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨i, h⟩
  | .isFalse _ => none

def checkIndex (n i : Nat) : Option (Fin n) := checkWith n i (Nat.decLt i n)

def getChecked (xs : (n : Nat) × Vector α n) (i : Nat) : Option α :=
  (checkIndex xs.1 i).map xs.2.get

-- 증거에 대한 경우 나누기다. `isTrue`이면 결과는 수가 `i`인 `some ⟨i, _⟩`이고, `isFalse`이면
-- 가정이 `none`과 `some p`를 같다고 한다.
theorem checkWith_val {n i : Nat} {p : Fin n} (d : Decidable (i < n))
    (h : checkWith n i d = some p) : p.val = i := by
  cases d with
  | isTrue hlt => cases h; rfl
  | isFalse hge => contradiction

-- `isTrue`이면 검사가 성공하고 `n ≤ i`가 거짓이다. `isFalse`이면 양변이 모두 참이다.
theorem checkWith_none {n i : Nat} (d : Decidable (i < n)) :
    checkWith n i d = none ↔ n ≤ i := by
  cases d with
  | isTrue hlt => simp [checkWith, Nat.not_le_of_lt hlt]
  | isFalse hge => simp [checkWith, Nat.le_of_not_lt hge]

-- `checkIndex`의 진술은 증거 `Nat.decLt i n`에서의 보조정리다.
theorem checkIndex_val {n i : Nat} {p : Fin n} (h : checkIndex n i = some p) : p.val = i :=
  checkWith_val _ h

theorem checkIndex_none (n i : Nat) : checkIndex n i = none ↔ n ≤ i := checkWith_none _

-- 조회를 펼치고 검사의 결과를 `some p`로 바꾼다.
theorem getChecked_some (xs : (n : Nat) × Vector α n) {i : Nat} {p : Fin xs.1}
    (h : checkIndex xs.1 i = some p) : getChecked xs i = some (xs.2.get p) := by
  simp [getChecked, h]

/-! ## 과제 6.8 -/

def checkZeroWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) h⟩
  | .isFalse _ => none

def checkZero (n i : Nat) : Option (Fin n) := checkZeroWith n i (Nat.decLt i n)

-- 증거에 대한 경우 나누기다. `isTrue`는 위치 `0`을 돌려주고, `isFalse`는 `i < n`과 모순이다.
theorem checkZero_succeeds {n i : Nat} (h : i < n) : ∃ p, checkZero n i = some p := by
  unfold checkZero
  cases Nat.decLt i n with
  | isTrue hlt => exact ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) hlt⟩, rfl⟩
  | isFalse hge => exact absurd h hge

-- `n = 3`, `i = 2`의 경우다. 결과의 수는 `2`가 아니라 `0`이다.
theorem checkZero_not_value : ¬ ∀ (n i : Nat) (p : Fin n), checkZero n i = some p → p.val = i := by
  intro h
  have := h 3 2 ⟨0, by decide⟩ rfl
  contradiction

-- `n ≤ n`이므로 정확한 실패 보조정리가 적용된다.
theorem checkIndex_at_length (n : Nat) : checkIndex n n = none :=
  (checkIndex_none n n).2 (Nat.le_refl n)

-- 길이가 `0`이므로 `0 ≤ i`이고 검사가 실패한다.
theorem getChecked_empty (i : Nat) :
    getChecked (⟨0, (#v[] : Vector Nat 0)⟩ : (n : Nat) × Vector Nat n) i = none := by
  have h : checkIndex 0 i = none := (checkIndex_none 0 i).2 (Nat.zero_le i)
  simp [getChecked, h]

end LeanPairs
