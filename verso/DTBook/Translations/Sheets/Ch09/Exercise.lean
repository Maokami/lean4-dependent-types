import DTBook.Translations.Ch09

/-!
# 9장 · 연습 시트

검사기의 답을 유도로 읽는 문제다. 각 `sorry`를 증명으로 바꾼다.
8장의 검사기와 9장의 건전성 정리 `infer_sound`, `check_sound`를 쓸 수 있고,
성공한 `do` 블록을 분해하는 보조정리 `bind_eq_ok`, `pure_eq_ok`도 있다.
5장의 판독기는 아래에 독립된 트리로 다시 적었다.
-/

namespace Dep.Check

def soundReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

/-! ## 연습 9.1 (성공 하나에서 얻는 세 결론)

문맥 `b : Bool`에서 리터럴 `true`를 `T(true)`에 대해 검사한다. 기대 타입의 분류,
리터럴의 합성, 비교로 이어지는 실행을 손으로 적어 보라. 그다음 정리 9.2로 그 성공에서
문맥의 적형성, `T(true)`의 분류, `true`의 타입 유도를 얻는다. 실행의 각 부분은 Conv의
어느 전제를 채우는가? -/

theorem literalAtFamily_sound :
    WF [.bool] ∧ (∃ i, Has [.bool] (T (.lit true)) (.univ i)) ∧
      Has [.bool] (.lit true) (T (.lit true)) := sorry

/-! ## 연습 9.2 (실행되지 않는 가지)

조건식 `if true then true else flip`은 실행하면 `true`가 되지만, 검사기는 이것을
`Bool`에서 거부한다. 실패한 검사를 손으로 찾아라. 그다음 거부와 실행을 증명하고,
`Bool`에서의 유도가 있다면 가지 `flip`에 `Bool`과 변환 관계인 타입을 주게 된다는 것을
증명한다. 1장의 If 규칙과 8장의 If 규칙이 왜 둘 다 실행이 고르지 않는 가지까지 살피는지
설명하라. -/

theorem unselectedBranch_rejected :
    check 32 [] (.ite (.lit true) (.lit true) flipBit) .bool = .mismatch := sorry

theorem unselectedBranch_runs :
    Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) := sorry

theorem unselectedBranch_needs
    (h : Has [] (.ite (.lit true) (.lit true) flipBit) .bool) :
    ∃ A, Has [] flipBit A ∧ Conv A .bool := sorry

/-! ## 연습 9.3 (보내기 규칙)

합성에 새 형태 `send b` 하나를 더한다. 이 형태는 `⟨b, read b⟩`를 나타낸다. 새 규칙은
모드를 `Bool`에서 검사하고 `Packet`을 돌려준다. 먼저 5.6절처럼 모든 문맥에서 판독기의
타입을 유도한다. 그다음 확장한 합성의 건전성을 증명한다. 새 경우는 옛 규칙만으로
만들어야 한다. `Packet`의 형성, 모드, 판독기의 적용으로 Σ-Intro를 쓴다. -/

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
    Has Γ soundReader (.pi .bool (T (.var 0))) := sorry

theorem inferCourier_sound {fuel : Nat} {Γ : List E} {t : Courier} {A : E}
    (h : inferCourier fuel Γ t = .ok A) : WF Γ ∧ Has Γ t.meaning A := sorry

/-! ## 연습 9.4 (언제나 답하는 규칙)

부주의한 구현은 모드를 보지 않고 모든 `send`에 `Packet`을 돌려준다. 이 구현은
`send flip`에도 답하지만 연습 9.3의 규칙은 이것을 거부한다는 것을 보여라. 그다음
`send flip`이 나타내는 식을 멈출 때까지 실행하고, 결과가 막혔음을 보여라. 부주의한
규칙에서는 연습 9.3의 증명이 어디서 깨지는가? -/

def inferCourierCareless (fuel : Nat) (Γ : List E) : Courier → Result E
  | .plain t => infer fuel Γ t
  | .send _ => .ok Packet

theorem careless_answers_flip :
    inferCourierCareless 32 [] (.send flipBit) = .ok Packet := sorry

theorem careful_rejects_flip :
    inferCourier 32 [] (.send flipBit) = .mismatch := sorry

theorem sendFlip_runs :
    Steps (Courier.send flipBit).meaning
      (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) := sorry

theorem sendFlip_stuck :
    ¬ Value (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) ∧
      ∀ u, ¬ Step (.pair flipBit (.elim (T (.var 0)) flipBit (.lit true) flipBit)) u :=
  sorry

end Dep.Check
