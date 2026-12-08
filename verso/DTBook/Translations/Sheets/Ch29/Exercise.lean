import DTBook.Translations.Ch29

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

/-! ## 연습 8.1 (지연 응답 사용하기)

판독기의 각 가지를 검사하는 자리까지 내려가며 주석의 전제와 적용 두 번을 그린다.
바깥 적용에서 머리 축약을 하기 전의 함수 타입을 적어 보자. 그런 다음 모드를
`true`로 바꾸고 어느 검사에서 처음 실패하는지 찾는다. -/

#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit false)) (.lit true))
#eval infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
  (.lit true)) (.lit true))

theorem readerFalse_synth :
    infer 32 [] (.app (.app (.ann sheetReader sheetReaderType)
      (.lit false)) (.lit true)) = .ok .bool := sorry

/-! ## 연습 8.2 (정의역 안의 계산)

주석이 붙은 함수의 정의역과 기대 곱의 정의역이 `T(true) ≡ Bool`로만 다를 때
어떻게 검사하는지 그려 보자. 두 곱의 머리는 이미 드러나 있다. 어느 합동 규칙이
필요한 걸음을 주는가? 비교 예산이 0이면 어떤 응답을 얻는가? -/

#eval check 32 [] (.ann (.lam (.var 0)) (.pi .bool .bool))
  (.pi (T (.lit true)) .bool)

theorem nestedProduct_compares :
    (match compare 1 (.pi (T (.lit true)) .bool) (.pi .bool .bool) with
     | .ok _ => true
     | _ => false) = true := sorry

/-! ### 연습 8.2(b) (머리 축약에 필요한 연료)

`T(m)`의 머리 축약을 한 걸음씩 적고 각 걸음의 변환 규칙에 이름을 붙인다.
`T(#0)`에서 연료 0으로도 성공하는 까닭을 설명하자. 아래에서는 `whnf`의
성공 값에서 축약 결과만 꺼내 세 응답을 비교한다. -/

theorem readerFamily_headFuel :
    ((whnf 1 (T m)).bind (fun head => .ok head.val)) = .exhausted ∧
    ((whnf 2 (T m)).bind (fun head => .ok head.val)) = .ok .bool ∧
    ((whnf 0 (T (.var 0))).bind (fun head => .ok head.val)) =
      .ok (T (.var 0)) := sorry

/-! ## 연습 8.3 (열린 문맥의 반사성)

문맥 `b : Bool`에서 `b`와 `if false then false else b` 사이의 동일성 타입에
`refl b`가 맞는지 검사한다. 두 끝점의 비교와 기대 타입을 분류하는 자리를 표시하자.
오른쪽 끝점을 리터럴 `false`로 바꾸면 무엇이 달라지는가? -/

#eval check 32 [.bool] (.refl (.var 0))
  (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0)))

theorem openReflexivity_checks :
    check 32 [.bool] (.refl (.var 0))
      (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0))) =
      .ok () := sorry

end Dep.Check
