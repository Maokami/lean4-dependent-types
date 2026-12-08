import DTBook.Translations.Ch30

/-!
# 9장 · 과제 시트

검사기의 거부와 유도에 대한 주장을 구별하는 문제다. 거부마다 그 응답을 증명하고,
대응하는 선언적 주장을 증명할 수 있으면 증명하며, 그렇지 않으면 이 책의 규칙으로
갈 수 있는 데까지 환원한다. 각 `sorry`를 증명으로 바꾼다.
-/

namespace Dep.Check

def homeworkReader : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)

/-! ## 과제 9.5 (타입이 있는데 거부되는 항)

합성은 적용 `(λx. x) true`를 거부한다. 실패한 검사를 찾아라. 5장의 규칙으로 타입
`Bool`을 유도한다. 그다음 주석 하나를 달아 합성이 항을 받아들이게 하고, 그 성공에서
주석 단 항의 유도를 되찾는다. -/

theorem identityCall_rejected :
    infer 32 [] (.app (.lam (.var 0)) (.lit true)) = .mismatch := sorry

theorem identityCall_typed :
    Has [] (.app (.lam (.var 0)) (.lit true)) .bool := sorry

theorem identityCall_annotated :
    Has [] (.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)) .bool := sorry

/-! ## 과제 9.6 (바닥나는 예산)

판독기가 `Πb:Bool. T(b)`에서 검사되는 가장 작은 예산을 찾아라. 그보다 하나 적으면
`exhausted`가 된다는 것을 증명한다. 정리 9.2는 더 작은 예산의 실행에 대해 무엇을
말하는가? -/

theorem homeworkReader_budget :
    check 9 [] homeworkReader (.pi .bool (T (.var 0))) = .exhausted ∧
      check 10 [] homeworkReader (.pi .bool (T (.var 0))) = .ok () := sorry

/-! ## 과제 9.7 (규칙만으로는 결론 나지 않는 거부)

검사기는 `U₀ : U₀`를 거부한다. 거부를 증명하라. 그다음 유도에 대한 귀납으로 `U₀`에
유도되는 모든 타입이 `U₁`과 변환 관계에 있음을 보이고, `U₀ : U₀`의 유도가 있다면
`U₁`과 `U₀`가 변환 관계에 있게 된다고 결론짓는다. 어떤 정리가 있어야 논증이 끝나며,
그 정리는 왜 이 책의 범위를 넘는가? -/

theorem selfMember_rejected : check 32 [] (.univ 0) (.univ 0) = .mismatch := sorry

theorem univ_types {Γ : List E} {l : Nat} {X : E} (h : Has Γ (.univ l) X) :
    Conv (.univ (l+1)) X := sorry

theorem selfMember_reduces (h : Has [] (.univ 0) (.univ 0)) :
    Conv (.univ 1) (.univ 0) := sorry

end Dep.Check
