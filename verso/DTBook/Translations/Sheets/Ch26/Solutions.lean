import DTBook.Translations.Ch26

/-!
# 5장 · 해답

연습 시트와 과제 시트의 모든 선언을 같은 머리로 증명한다.
-/

namespace Dep

/-! ## 연습 5.1 -/

-- 인자 `m`은 값이 아니므로 App-Arg가 호출 안에서 `m`을 실행한다. `read`는 λ이므로 값이고,
-- 이것이 App-Arg의 전제다.
theorem readM_first_step : Step (.app read m) (.app read (.lit true)) :=
  .appArg .lam .iteFalse

-- 세 단계다. `m` 안의 단계, 그다음 예 5.1과 같은 β와 Case-True.
theorem readM_runs : Steps (.app read m) (.lit true) :=
  .head readM_first_step (.head (.beta .lit) (.head .elimTrue .refl))

-- 타입은 실행되지 않는다. `T(m) ≡ T(true) ≡ Bool`은 변환의 연쇄다.
theorem T_m_bool : Conv (T m) .bool := .trans T_m T_true

-- `q = m`에서의 정리 5.3에 위의 변환을 잇는다. `.bool`은 `Bool : U₀`이다.
theorem readM_bool : Has [] (.app read m) .bool :=
  .conv (readerAt m_typed) T_m_bool .bool

/-! ## 연습 5.2 -/

def readSwap : E := .lam (.elim (T (.var 0)) (.var 0) flipBit (.lit true))

-- 참 가지는 `T(true) ≡ Bool`로 검사하는데 `flip : Bool → Bool`이고, 거짓 가지는
-- `T(false) ≡ Bool → Bool`로 검사하는데 `true : Bool`이다. Bool-Elim의 전제 (3)과 (4)에는
-- `Bool → Bool ≡ Bool`과 `Bool ≡ Bool → Bool`이 필요하다. 인스턴스는 `inst`가 계산한다.
theorem readSwap_expected :
    inst (T (.var 0)) (.lit true) = T (.lit true) ∧
      inst (T (.var 0)) (.lit false) = T (.lit false) :=
  ⟨rfl, rfl⟩

-- 5.6절의 `(read false) true : Bool` 유도에서 `read`만 `readSwap`으로 바꾼 것과 같다.
theorem readSwap_would_type (h : Has [] readSwap (.pi .bool (T (.var 0)))) :
    Has [] (.app (.app readSwap (.lit false)) (.lit true)) .bool :=
  .app (B := .bool) (.conv (.app h .lit) T_false arr_bool_typed) .lit

-- 함수 자리 안에서 β 단계를 밟고, 이어서 Case-False가 리터럴 `true`를 고른다.
theorem readSwap_runs :
    Steps (.app (.app readSwap (.lit false)) (.lit true)) (.app (.lit true) (.lit true)) :=
  .head (.appFun (.beta .lit)) (.head (.appFun .elimFalse) .refl)

-- 5.7절의 `BadApp.stuck_not_value`와 `BadApp.stuck_no_step`과 같은 논증이다.
theorem readSwap_stuck (u : E) :
    ¬ Value (.app (.lit true) (.lit true)) ∧ ¬ Step (.app (.lit true) (.lit true)) u :=
  ⟨BadApp.stuck_not_value, BadApp.stuck_no_step⟩

/-! ## 연습 5.3 -/

-- `Bool : U₀`이고 `b : Bool ⊢ T(b) : U₀`이므로 레벨은 `max 0 0 = 0`이다.
theorem readType_level : Has [] (.pi .bool (T (.var 0))) (.univ 0) :=
  Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))

-- 함수로 본 가족은 `Bool → U₀`에 속한다. 이 타입의 레벨은 `max 0 1 = 1`이다. 본문
-- `T(z)`는 `z : Bool` 아래에서 `U₀`로 검사한다.
theorem family_typed : Has [] (.lam (T (.var 0))) (.pi .bool (.univ 0)) :=
  .lam (Has.pi (i := 0) (j := 1) .bool .univ) (T_typed (.var .here))

-- `arr (.var 0) (.var 0)`는 `.pi (.var 0) (.var 1)`이다. `[U₀]`에서 `#0 : U₀`이고,
-- `[#0, U₀]`에서도 `#1 : U₀`이다. 찾아볼 때 저장된 `U₀`를 올리는데 `U₀`에는 변수가 없기
-- 때문이다. 안쪽 곱은 `U₀`에 속하고, 정의역 `U₀`는 `U₁`에 속하므로 레벨은 `max 1 0 = 1`이다.
theorem polyId_level : Has [] (.pi (.univ 0) (arr (.var 0) (.var 0))) (.univ 1) :=
  Has.pi (i := 1) (j := 0) .univ
    (Has.pi (i := 0) (j := 0) (.var .here) (.var (.there .here)))

/-! ## 과제 5.4 -/

def R (b : E) : E := .ite b (arr .bool .bool) .bool

theorem R_true : Conv (R (.lit true)) (arr .bool .bool) := .iteTrue

theorem R_false : Conv (R (.lit false)) .bool := .iteFalse

theorem R_typed (h : Has Γ b .bool) : Has Γ (R b) (.univ 0) :=
  .ite h arr_bool_typed .bool

def readRev : E := .lam (.elim (R (.var 0)) (.var 0) flipBit (.lit true))

-- 정리 5.3과 같은 네 부분이며, `T`의 변환 대신 `R`의 변환을 쓴다.
theorem readRev_typed : Has Γ readRev (.pi .bool (R (.var 0))) := by
  have piTyped : Has Γ (.pi .bool (R (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (R_typed (.var .here))
  have onBranch : Has (.bool :: Γ) flipBit (inst (R (.var 0)) (.lit true)) :=
    .conv flipBit_typed (.symm R_true) (R_typed .lit)
  have offBranch : Has (.bool :: Γ) (.lit true) (inst (R (.var 0)) (.lit false)) :=
    .conv .lit (.symm R_false) (R_typed .lit)
  exact .lam piTyped (.elim (R_typed (.var .here)) (.var .here) onBranch offBranch)

-- 이 장치에서 `true`는 질의 모드이므로 `readRev true`를 화살표로 변환한 뒤 적용한다.
theorem readRev_call : Has [] (.app (.app readRev (.lit true)) (.lit false)) .bool :=
  .app (B := .bool) (.conv (.app readRev_typed .lit) R_true arr_bool_typed) .lit

-- β, Case-True를 거쳐 `flip false`가 된다. 이어서 β와 조건식 단계를 밟는다.
theorem readRev_runs : Steps (.app (.app readRev (.lit true)) (.lit false)) (.lit true) :=
  .head (.appFun (.beta .lit))
    (.head (.appFun .elimTrue) (.head (.beta .lit) (.head .iteFalse .refl)))

/-! ## 과제 5.5 -/

-- `arr A B = .pi A (ren Nat.succ B)`이므로 이것은 `.pi (T (.var 0)) (T (.var 1))`이다.
-- 공역 안에서 모드는 `#1`이다.
def postFamily : E := arr (T (.var 0)) (T (.var 0))

theorem postFamily_true :
    inst postFamily (.lit true) = arr (T (.lit true)) (T (.lit true)) := rfl

-- 양변 모두 `.pi (T q) (T (ren Nat.succ q))`로 계산된다. 들어 올린 치환이 응답의 바인더 아래에서
-- `q`를 올리고, `arr`도 그렇게 한다. Lean은 `q`를 그대로 둔 채 계산으로 이를 검사한다.
theorem postFamily_at (q : E) : inst postFamily q = arr (T q) (T q) := rfl

-- `z : Bool`에서의 Π-Form이다. 정의역 `T(#0)`은 위치 0에서 모드를 찾고, 공역 `T(#1)`은
-- 응답으로 확장한 문맥의 위치 1에서 모드를 찾는다.
theorem postFamily_typed : Has (.bool :: Γ) postFamily (.univ 0) :=
  Has.pi (i := 0) (j := 0) (T_typed (.var .here)) (T_typed (.var (.there .here)))

-- 단순한 트리에서는 공역의 `#0`이 응답의 바인더이므로 인스턴스화해도 그대로 남는다.
theorem wrongFamily_true :
    inst (.pi (T (.var 0)) (T (.var 0))) (.lit true) = .pi (T (.lit true)) (T (.var 0)) :=
  rfl

/-! ## 과제 5.6 -/

def post : E :=
  .lam (.elim postFamily (.var 0) flipBit
    (.lam (.lam (.app flipBit (.app (.var 1) (.var 0))))))

-- 참 가지에서는 `flip : Bool → Bool`을 Π의 합동으로 `T(true) → T(true)`로 변환한다.
-- 거짓 가지에서는 `g : T(false), x : Bool`에서 `g`를 `Bool → Bool`로 변환해 적용한다.
-- 안쪽 λ는 `Bool → Bool`로 타입을 붙인 뒤 `T(false)`로 변환한다. 바깥 λ가 기대하는
-- 공역이 `T(false)`이기 때문이다.
theorem post_typed : Has Γ post (.pi .bool postFamily) := by
  have piTyped : Has Γ (.pi .bool postFamily) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool postFamily_typed
  have trueType : Has (.bool :: Γ) (arr (T (.lit true)) (T (.lit true))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) (T_typed .lit) (T_typed .lit)
  have falseType : Has (.bool :: Γ) (arr (T (.lit false)) (T (.lit false))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) (T_typed .lit) (T_typed .lit)
  have onBranch : Has (.bool :: Γ) flipBit (inst postFamily (.lit true)) :=
    .conv flipBit_typed (.pi (.symm T_true) (.symm T_true)) trueType
  have gx : Has (.bool :: T (.lit false) :: .bool :: Γ) (.app (.var 1) (.var 0)) .bool :=
    .app (B := .bool) (.conv (.var (.there .here)) T_false arr_bool_typed) (.var .here)
  have inner : Has (T (.lit false) :: .bool :: Γ)
      (.lam (.app flipBit (.app (.var 1) (.var 0)))) (T (.lit false)) :=
    .conv (.lam (B := .bool) arr_bool_typed (.app (B := .bool) flipBit_typed gx))
      (.symm T_false) (T_typed .lit)
  have offBranch : Has (.bool :: Γ) (.lam (.lam (.app flipBit (.app (.var 1) (.var 0)))))
      (inst postFamily (.lit false)) :=
    .lam falseType inner
  exact .lam piTyped (.elim postFamily_typed (.var .here) onBranch offBranch)

-- 열린 모드에 Π-Elim을 적용한다. 결과 타입 `inst postFamily (.var 0)`은 `postFamily_at`처럼
-- 진술된 화살표로 계산된다.
theorem post_open : Has [.bool] (.app post (.var 0)) (arr (T (.var 0)) (T (.var 0))) :=
  .app post_typed (.var .here)

-- `post false : T(false) → T(false)`를 Π의 합동으로 `(Bool → Bool) → (Bool → Bool)`로
-- 변환한 뒤 두 번 적용한다.
theorem post_call :
    Has [] (.app (.app (.app post (.lit false)) flipBit) (.lit true)) .bool := by
  have half : Has [] (.app post (.lit false)) (arr (arr .bool .bool) (arr .bool .bool)) :=
    .conv (.app post_typed .lit) (.pi T_false T_false)
      (Has.pi (i := 0) (j := 0) arr_bool_typed arr_bool_typed)
  exact .app (B := .bool) (.app half flipBit_typed) .lit

-- 여덟 단계다. β와 Case-False가 합성하는 가지를 고르고, β 두 번이 `flip`과 `true`를
-- 넘긴다. `flip (flip true)`는 바깥 호출 전에 인자를 먼저 계산한다(App-Arg).
theorem post_runs :
    Steps (.app (.app (.app post (.lit false)) flipBit) (.lit true)) (.lit true) :=
  .head (.appFun (.appFun (.beta .lit)))
    (.head (.appFun (.appFun .elimFalse))
      (.head (.appFun (.beta .lam))
        (.head (.beta .lit)
          (.head (.appArg .lam (.beta .lit))
            (.head (.appArg .lam .iteTrue)
              (.head (.beta .lit) (.head .iteFalse .refl)))))))

end Dep
