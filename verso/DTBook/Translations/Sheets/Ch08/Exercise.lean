import DTBook.Translations.Ch08

/-!
# 8장 · 연습 시트

각 예의 양방향 유도를 손으로 그려 보자. 타입을 얻는 자리, 타입을 건네는 자리,
머리 축약이나 비교가 필요한 자리를 표시한다. 각 `#eval`의 답과 손 계산을 대조한
뒤 `sorry`를 증명으로 바꾼다. 아래에는 5장의 판독기를 독립 구문 트리로 적었다.
-/

namespace Dep.Check

def sheetReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

def sheetReaderType : E := .pi .bool (T (.var 0))

/-! ## 연습 8.1 (나중에 얻는 응답 쓰기)

두 명령을 실행하기 전에 주석 붙은 판독기와 두 적용의 유도를 그린다.
안쪽 적용 결과는 `T(false)`다. 그 결과를 `true`에 적용하기 전에 변환과
그 형성 전제를 제시한다. 아래 선언적 판단을 Lean으로 증명한 뒤 두 명령을
실행해 손으로 쓴 유도와 대조한다. 모드가 `true`일 때 어느 검사가 먼저 실패할지도 예측한다. -/

theorem readerFalse_derivation :
    Has [] (.app (.app (.ann sheetReader sheetReaderType) (.lit false)) (.lit true)) .bool := sorry

#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit false)) (.lit true))
#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit true)) (.lit true))

theorem readerFalse_synth :
    infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
      (.lit false)) (.lit true)) = .ok .bool := rfl

/-! ## 연습 8.2 (정의역 안의 계산)

명령을 실행하기 전에 결과를 예측한다. 아래 등식은 계산 결과를 확인한다.
주석이 붙은 함수의 정의역과 기대 곱의 정의역이 `T(true) ≡ Bool`로만 다를 때
어떻게 검사하는지 그려 보자. 두 곱의 머리는 이미 드러나 있다. 어느 합동 규칙이
필요한 걸음을 주는가? 비교 예산이 0이면 어떤 응답을 얻는가? -/

#eval check 32 [] (.ann (.lam (.var 0)) (.pi .bool .bool))
  (.pi (T (.lit true)) .bool)
#eval (compare 0 (.pi (T (.lit true)) .bool) (.pi .bool .bool)).bind (fun _ => .ok ())

theorem nestedProduct_compares :
    (match compare 1 (.pi (T (.lit true)) .bool) (.pi .bool .bool) with
     | .ok _ => true
     | _ => false) = true := sorry

/-! ### 연습 8.2(b) (머리 축약에 필요한 연료)

명령을 실행하기 전에 결과를 예측한다. 아래 등식은 계산 결과를 확인한다.
`T(m)`의 머리 축약을 한 걸음씩 적고 각 걸음의 변환 규칙에 이름을 붙인다.
`T(#0)`에서 연료 0으로도 성공하는 까닭을 설명하자. 아래에서는 `whnf`의
성공 값에서 축약 결과만 꺼내 세 응답을 비교한다. -/

theorem readerFamily_headFuel :
    ((whnf 1 (T m)).bind (fun head => .ok head.val)) = .exhausted ∧
    ((whnf 2 (T m)).bind (fun head => .ok head.val)) = .ok .bool ∧
    ((whnf 0 (T (.var 0))).bind (fun head => .ok head.val)) =
      .ok (T (.var 0)) := sorry

/-! ## 연습 8.3 (열린 문맥의 반사성)

명령을 실행하기 전에 결과를 예측한다. 아래 등식은 계산 결과를 확인한다.
문맥 `b : Bool`에서 `b`와 `if false then false else b` 사이의 동일성 타입에
`refl b`가 맞는지 검사한다. 두 끝점의 비교와 기대 타입을 분류하는 자리를 표시하자.
오른쪽 끝점을 리터럴 `false`로 바꾸면 무엇이 달라지는가? -/

#eval check 32 [.bool] (.refl (.var 0))
  (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0)))
#eval check 32 [.bool] (.refl (.var 0)) (.id .bool (.var 0) (.lit false))

theorem openReflexivity_checks :
    check 32 [.bool] (.refl (.var 0))
      (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0))) =
      .ok () := sorry

end Dep.Check
