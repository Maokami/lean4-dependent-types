import DTBook.Translations.Ch11

/-! # 11장 · 과제 -/

namespace Dep.Ch11Sheets
open Check

/-! ## 11.5

후속자 실행 걸음을 만든 뒤 결과에 직접 타입을 준다. 역전으로 앞수의 타이핑을 얻고 재귀 호출을 구성해 단계를 대입한다. 이 문제에서는 일반 보존 정리를 쓰지 않는다. -/

theorem natrecStep11 (v : Value k) :
    Step (.natrec P z s (.succ k)) (inst2 s k (.natrec P z s k)) := sorry

theorem natrecResult11 (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero)) (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (sk : Has Γ (.succ k) .nat) :
    Has Γ (inst2 s k (.natrec P z s k)) (inst P (.succ k)) := sorry

/-! ## 11.6

빈 타입의 닫힌 항이 u에 도달한다고 하자. u가 같은 빈 타입을 가지며 다음 걸음이 있음을 증명한다. 이 함의가 유한 경로에 대한 말인 이유도 설명한다. -/

theorem emptyRetained11 (h : Has [] t .empty) (run : Steps t u) : Has [] u .empty := sorry

theorem emptyContinues11 (h : Has [] t .empty) (run : Steps t u) : ∃ w, Step u w := sorry

/-! ## 11.7

선택. 이미 성공한 reduce는 한도를 하나 늘려도 같은 결과를 냄을 증명한다. 입력 항을 일반화해 귀납하고 next와 재귀 호출의 응답을 나눈다. 시작할 때 성공 가정이 필요하다. -/

theorem reduceExtraFuel11 (h : reduce deep fuel t = .ok result) :
    reduce deep (fuel + 1) t = .ok result := sorry

end Dep.Ch11Sheets
