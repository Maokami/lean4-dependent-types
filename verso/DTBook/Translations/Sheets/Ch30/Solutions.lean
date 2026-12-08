import DTBook.Translations.Ch30

/-!
# 9장 · 해답

연습 시트와 과제 시트의 모든 선언을 같은 머리로 증명한다.
-/

namespace Dep.Check

def soundReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

/-! ## 연습 9.1

`T(true)`의 분류는 합성의 If를 실행한다. `true`는 `Bool`에서 검사되고, `Bool`은 `U₀`를
합성하며, `Bool → Bool`은 `U₀`에서 검사된다. 이것이 Conv의 셋째 전제를 채운다.
리터럴은 Lit로 `Bool`을 합성하며, 이것이 첫째 전제다. 비교는 변환의 If-True로
`T(true)`를 줄여 `Bool ≡ T(true)`를 보증하며, 이것이 가운데 전제다. 문맥 `[Bool]`은
빈 문맥에서 `Bool`을 분류한 결과와 WF-Ext로 검증된다. -/

theorem literalAtFamily_sound :
    WF [.bool] ∧ (∃ i, Has [.bool] (T (.lit true)) (.univ i)) ∧
      Has [.bool] (.lit true) (T (.lit true)) :=
  check_sound (show check 32 [.bool] (.lit true) (T (.lit true)) = .ok () from rfl)

/-! ## 연습 9.2

검사기는 먼저 `Bool`을 분류하고 If의 검사 경우를 쓴다. 조건과 첫째 가지는 통과하고,
둘째 가지 `flip`은 `Bool`에서 검사되는 λ다. `Bool`의 머리 축약은 곱을 드러내지 않으므로
답은 `mismatch`다. 실행은 If-True 한 걸음이다. 두 If 규칙이 모두 두 가지에 한 타입을
요구하는 것은, 열린 프로그램이나 아직 계산하지 않은 프로그램의 조건이 어느 가지가
실행될지 검사기에 알려 주지 않기 때문이다. -/

theorem unselectedBranch_rejected :
    check 32 [] (.ite (.lit true) (.lit true) flipBit) .bool = .mismatch := rfl

theorem unselectedBranch_runs :
    Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) :=
  .head .iteTrue .refl

theorem unselectedBranch_needs
    (h : Has [] (.ite (.lit true) (.lit true) flipBit) .bool) :
    ∃ A, Has [] flipBit A ∧ Conv A .bool := by
  obtain ⟨A, -, hf, hA⟩ := ite_types h
  exact ⟨A, hf, hA⟩

/-! ## 연습 9.3

새 경우는 모드에 정리 9.2를 써서 문맥과 `b : Bool`을 얻는다. Σ-Intro에는
`Packet : U₀`, 모드, 그리고 `T(#0)[b/#0]`에서의 응답이 필요하다. 이 마지막 타입이
Π-Elim이 판독기의 적용에 주는 타입이다. -/

inductive Courier where
  | plain (t : E)
  | send (mode : E)

/-- 각 형태가 나타내는 `E`의 식. -/
def Courier.meaning : Courier → E
  | .plain t => t
  | .send b => .pair b (.app soundReader b)

def inferCourier (fuel : Nat) (Γ : List E) : Courier → Result E
  | .plain t => infer fuel Γ t
  | .send b => do
      let _ ← check fuel Γ b .bool
      pure Packet

theorem soundReader_typed {Γ : List E} :
    Has Γ soundReader (.pi .bool (T (.var 0))) := by
  have piTyped : Has Γ (.pi .bool (T (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  have onBranch : Has (.bool :: Γ) (.lit true) (inst (T (.var 0)) (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have offBranch : Has (.bool :: Γ) flipBit (inst (T (.var 0)) (.lit false)) :=
    .conv flipBit_typed (.symm T_false) (T_typed .lit)
  exact .lam piTyped (.elim (T_typed (.var .here)) (.var .here) onBranch offBranch)

theorem inferCourier_sound {fuel : Nat} {Γ : List E} {t : Courier} {A : E}
    (h : inferCourier fuel Γ t = .ok A) : WF Γ ∧ Has Γ t.meaning A := by
  cases t with
  | plain t => exact infer_sound h
  | send b =>
    simp only [inferCourier, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨⟨⟩, hb, rfl⟩ := h
    obtain ⟨hΓ, -, hb⟩ := check_sound hb
    exact ⟨hΓ, .pair Packet_typed hb (.app soundReader_typed hb)⟩

/-! ## 연습 9.4

부주의한 규칙의 답은 모드를 검사해서 나온 것이 아니므로, 연습 9.3의 증명에는
Σ-Intro와 Π-Elim에 쓸 유도 `b : Bool`이 없다. `send flip`이 나타내는 식은 쌍 안에서
β 한 걸음을 간 뒤 멈춘다. Case-Cond는 `flip`의 걸음을 요구하는데 `flip`은 λ이고,
Case-True도 Case-False도 적용되지 않는다. -/

def inferCourierCareless (fuel : Nat) (Γ : List E) : Courier → Result E
  | .plain t => infer fuel Γ t
  | .send _ => .ok Packet

theorem careless_answers_flip :
    inferCourierCareless 32 [] (.send flipBit) = .ok Packet := rfl

theorem careful_rejects_flip :
    inferCourier 32 [] (.send flipBit) = .mismatch := rfl

theorem sendFlip_runs :
    Steps (Courier.send flipBit).meaning
      (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) :=
  .head (.pairR .lam (.beta .lam)) .refl

theorem sendFlip_stuck :
    ¬ Value (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) ∧
      ∀ u, ¬ Step (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) u := by
  constructor
  · intro h
    cases h with
    | pair _ hb => cases hb
  · intro u h
    cases h with
    | pairL h => cases h
    | pairR _ h =>
      cases h with
      | elimCond h => cases h

/-! ## 과제 9.5

적용의 합성은 함수부터 합성하는데, λ에는 합성 규칙이 없다. 선언적으로는 Π-Intro와
Π-Elim이 항에 타입을 준다. 주석 `(λx. x : Bool → Bool)`이 합성에 출발 타입을 준다. -/

def homeworkReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

theorem identityCall_rejected :
    infer 32 [] (.app (.lam (.var 0)) (.lit true)) = .mismatch := rfl

theorem identityCall_typed :
    Has [] (.app (.lam (.var 0)) (.lit true)) .bool :=
  .app (A := .bool) (B := .bool)
    (.lam (Has.pi (i := 0) (j := 0) .bool .bool) (.var .here)) .lit

theorem identityCall_annotated :
    Has [] (.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)) .bool :=
  (infer_sound (show infer 32 []
    (.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)) = .ok .bool from rfl)).2

/-! ## 과제 9.6

가장 작은 예산은 `10`이다. 정리 9.2는 예산 `9`의 실행에 대해 아무것도 말하지 않는다.
그 전제는 성공이고, `exhausted`는 성공이 아니다. 유도는 따름정리 9.3이 준다. -/

theorem homeworkReader_budget :
    check 9 [] homeworkReader (.pi .bool (T (.var 0))) = .exhausted ∧
      check 10 [] homeworkReader (.pi .bool (T (.var 0))) = .ok () :=
  ⟨rfl, rfl⟩

/-! ## 과제 9.7

`U₀`에 대한 유도는 Univ 뒤에 변환이 이어지는 꼴로 끝난다. 빠진 걸음은
`¬ Conv (.univ 1) (.univ 0)`이다. 이것에는 변환의 합류성이 필요하다. 변환 관계인 두
식은 공통의 식으로 줄어들고, 서로 다른 우주에는 걸음이 없다. 이 책은 합류성을
증명하지 않는다(9.8절). -/

theorem selfMember_rejected : check 32 [] (.univ 0) (.univ 0) = .mismatch := rfl

theorem univ_types {Γ : List E} {l : Nat} {X : E} (h : Has Γ (.univ l) X) :
    Conv (.univ (l+1)) X := by
  generalize ht : E.univ l = t at h
  induction h with
  | univ =>
    injection ht with ht
    subst ht
    exact .refl
  | conv _ hc _ ih _ => exact .trans (ih ht) hc
  | _ => cases ht

theorem selfMember_reduces (h : Has [] (.univ 0) (.univ 0)) :
    Conv (.univ 1) (.univ 0) :=
  univ_types h

end Dep.Check
