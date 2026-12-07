import DTBook.Translations.Ch27

/-!
# 6장 · 과제 시트

6장의 언어를 확장하는 문제와, 6.7절 벡터의 검사된 조회를 의존 쌍으로 옮기는 문제다. 각 `sorry`를
정의나 증명으로 바꾼다.
-/

namespace Dep

/-! ## 과제 6.5 (둘째 필드가 있는 패킷)

어떤 장치가 모든 패킷에 검사 비트를 붙인다. `Packet2 = Σb:Bool. (T(b) × Bool)`, 곧 모드와
"응답과 비트의 쌍"의 쌍이다. 안쪽 곱은 자기 변수를 무시하므로 de Bruijn 표기에서 그 가족은
`.bool`이고, 첫 성분 `T (.var 0)`은 바깥 Σ의 바인더 밑에 산다.

`Packet2`가 모든 문맥에서 타입임을 증명한다. 패킷 `⟨m, ⟨true, false⟩⟩`가 `Packet2`의 원소임을
보인다. 안쪽 쌍은 바깥 쌍의 첫째 성분을 치환한 안쪽 Σ 타입에 대해 검사한다. 그런 다음 문맥
`[Packet2]`에서 패킷의 비트 `snd (snd #0)`가 타입 `Bool`임을 보인다. Σ-Snd는 `fst #0`을 치환한
안쪽 Σ 타입을 주고, 사영을 한 번 더 하면 가족 `.bool`에는 변수가 남지 않는다. -/

def Packet2 : E := .sigma .bool (.sigma (T (.var 0)) .bool)

theorem Packet2_typed : Has Γ Packet2 (.univ 0) := sorry

theorem packet2_m :
    Has [] (.pair m (.pair (.lit true) (.lit false))) Packet2 := sorry

theorem packet2_bit : Has [Packet2] (.snd (.snd (.var 0))) .bool := sorry

/-! ## 과제 6.6 (첫째 성분 바꾸기)

쌍의 첫째 성분에서 실행 걸음이 일어나면 둘째 성분에 요구되는 타입이 바뀐다(6.6절). 패킷에 대한
일반 진술을 증명한다. `⟨a, b⟩`가 패킷이고 응답이 `b : T(a)`이며 `a`가 `a'`(불 값)로 변환되면
`⟨a', b⟩`도 패킷이다. 필요한 변환은 조건식의 합동 `T(a) ≡ T(a')`이다. 이어서 패킷
`⟨m, true⟩`와 그 첫 걸음 뒤의 패킷 `⟨true, true⟩`의 타입을 매기고, 주석에 `Conv.ite`와 변환
규칙이 어디서 들어오는지 적는다. -/

theorem T_congr (h : Conv a a') : Conv (T a) (T a') := sorry

theorem packet_first_conv (ha : Has Γ a .bool) (hb : Has Γ b (T a)) (h : Conv a a')
    (ha' : Has Γ a' .bool) : Has Γ (.pair a' b) Packet := sorry

theorem packet_m_true : Has [] (.pair m (.lit true)) Packet := sorry

theorem packet_after_step : Has [] (.pair (.lit true) (.lit true)) Packet := sorry

end Dep

namespace LeanPairs

/-! ## 과제 6.7 (길이를 함께 저장한 검사된 조회)

검사는 비교 증거에서 출발한다. `Nat.decLt i n`은 `i`와 `n`의 비교를 증거와 함께 주는 Lean의
함수로, 생성자가 둘인 타입 `Decidable (i < n)`의 값을 돌려준다. 이 값은 `h : i < n`인 `isTrue h`
이거나 `h : ¬ i < n`인 `isFalse h`이다. 함수 `checkWith`는 6.7절의 `lastOf`가 길이로 갈라지듯
이런 값으로 갈라지고, `checkIndex n i`는 `i < n`이면 `Fin n`의 위치 `i`를, 아니면 `none`을
돌려준다. 조회 `getChecked`는 벡터를 길이와 함께 의존 쌍으로 받으므로, 검사가 비교하는 길이는
인자의 첫째 성분이다.

값 보존(성공한 검사는 받은 수를 그대로 돌려준다)과 정확한 실패(검사는 정확히 `n ≤ i`일 때
실패한다)를 `checkWith`와 임의의 증거에 대해 증명한다. 증거에 `cases`를 쓰고, `checkIndex`의
진술은 그 결과에서 나온다. 그런 다음 성공한 조회가 검사가 만든 위치의 원소를 돌려준다는 것을
증명한다. -/

def checkWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨i, h⟩
  | .isFalse _ => none

def checkIndex (n i : Nat) : Option (Fin n) := checkWith n i (Nat.decLt i n)

def getChecked (xs : (n : Nat) × Vector α n) (i : Nat) : Option α :=
  (checkIndex xs.1 i).map xs.2.get

theorem checkWith_val {n i : Nat} {p : Fin n} (d : Decidable (i < n))
    (h : checkWith n i d = some p) : p.val = i := sorry

theorem checkWith_none {n i : Nat} (d : Decidable (i < n)) :
    checkWith n i d = none ↔ n ≤ i := sorry

theorem checkIndex_val {n i : Nat} {p : Fin n} (h : checkIndex n i = some p) : p.val = i :=
  sorry

theorem checkIndex_none (n i : Nat) : checkIndex n i = none ↔ n ≤ i := sorry

theorem getChecked_some (xs : (n : Nat) × Vector α n) {i : Nat} {p : Fin xs.1}
    (h : checkIndex xs.1 i = some p) : getChecked xs i = some (xs.2.get p) := sorry

/-! ## 과제 6.8 (범위와 값은 다른 성질이다)

잘못된 검사는 `i < n`일 때마다 위치 `0`을 돌려준다. 이 검사가 `i < n`이면 성공함을 증명한다.
범위 성질은 이로써 성립한다(`Fin n`의 값은 언제나 `n`보다 작다). 하지만 값은 보존하지 않는다.
`n = 3`, `i = 2`이면 돌려받은 위치의 수가 `0`이므로, `checkZero`에 대해서는 `checkIndex_val`의
진술이 깨진다. 마지막으로 올바른 검사가 경계 `i = n`에서 실패하고, 빈 벡터의 `getChecked`가
모든 인덱스에서 실패함을 보인다. -/

def checkZeroWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) h⟩
  | .isFalse _ => none

def checkZero (n i : Nat) : Option (Fin n) := checkZeroWith n i (Nat.decLt i n)

theorem checkZero_succeeds {n i : Nat} (h : i < n) : ∃ p, checkZero n i = some p := sorry

theorem checkZero_not_value : ¬ ∀ (n i : Nat) (p : Fin n), checkZero n i = some p → p.val = i :=
  sorry

theorem checkIndex_at_length (n : Nat) : checkIndex n n = none := sorry

theorem getChecked_empty (i : Nat) :
    getChecked (⟨0, (#v[] : Vector Nat 0)⟩ : (n : Nat) × Vector Nat n) i = none := sorry

end LeanPairs
