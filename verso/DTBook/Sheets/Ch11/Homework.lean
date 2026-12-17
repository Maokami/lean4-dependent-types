import DTBook.Ch11

/-! # Chapter 11 · Homework -/

namespace Dep.Ch11Sheets
open Check

/-! ## 11.5

Build the successor execution step, then type its result directly. Recover the predecessor typing by inversion, construct the recursive call, and instantiate the step. Do not invoke the general preservation theorem in this case. -/

theorem natrecStep11 (v : Value k) :
    Step (.natrec P z s (.succ k)) (inst2 s k (.natrec P z s k)) := sorry

theorem natrecResult11 (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero)) (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (sk : Has Γ (.succ k) .nat) :
    Has Γ (inst2 s k (.natrec P z s k)) (inst P (.succ k)) := sorry

/-! ## 11.6

Suppose a closed term of type Empty reaches u. Prove that u retains Empty and that it has a next step. Explain why this implication concerns a finite path rather than existence of the initial term. -/

theorem emptyRetained11 (h : Has [] t .empty) (run : Steps t u) : Has [] u .empty := sorry

theorem emptyContinues11 (h : Has [] t .empty) (run : Steps t u) : ∃ w, Step u w := sorry

/-! ## 11.7

Optional. Prove that an already successful reduce returns the same result with one extra unit of fuel. Generalize the input term during induction and split on next and the recursive answer. The success hypothesis is essential. -/

theorem reduceExtraFuel11 (h : reduce deep fuel t = .ok result) :
    reduce deep (fuel + 1) t = .ok result := sorry

end Dep.Ch11Sheets
