import DTBook.Translations.Ch25

/-!
# 4장 · 과제 시트

4장의 예를 넓히는 문제다. 각 `sorry`를 정의나 증명으로 바꾼다.
-/

namespace Dep

/-! ## 과제 4.5 (모드를 뒤집은 가족)

두 번째 장치는 반대 규약을 쓴다. 그 가족은 `R(b) = unless b then Bool else (Bool → Bool)`,
곧 `if b then (Bool → Bool) else Bool`이다(연습 4.1). Lean 이름은 `revFamily`다. `R`의 두
리터럴 계산과 형성 규칙을 증명한다. 이어서 `Bool → R(false) ≡ Bool → Bool`을 유도하고,
계산이 일어나는 위치를 표시한다. `arr`는 `R(false)`를 인덱스를 하나 올려 곱의 공역에
두므로 이 유도는 Cong-Π다. 첫째 전제는 정의역의 반사성이고, 둘째 전제에서 공역의
`R(false)`를 `Bool`로 계산한다. (`R(false)`에는 자유 인덱스가 없어서 올려도 바뀌지 않는다.)
끝으로 예 4.1에서 `T(m)`을 계산했듯이 `R(m)`을 두 단계로 계산한다. -/

def revFamily (b : E) : E := E.ite b (arr E.bool E.bool) E.bool

theorem revFamily_true : Conv (revFamily (E.lit true)) (arr E.bool E.bool) := sorry

theorem revFamily_false : Conv (revFamily (E.lit false)) E.bool := sorry

theorem revFamily_typed (h : Has Γ b E.bool) : Has Γ (revFamily b) (E.univ 0) := sorry

theorem arr_revFamily_false : Conv (arr E.bool (revFamily (E.lit false))) (arr E.bool E.bool) := sorry

theorem revFamily_m : Conv (revFamily m) (arr E.bool E.bool) := sorry

/-! ## 과제 4.6 (3장의 지역 이름을 새 언어로)

`let s = m in flip s`는 `(λs. flip s) m`의 약기다. (a) 이를 1부의 항으로 쓰고, 타입
`Bool`을 주는 1부 유도(정의 2.2)를 만든다. (b) 그 번역을 계산한다. (c) 번역된 판단을
정리 4.4의 증명에 쓰인 2부 규칙으로 직접 유도한다. λ 규칙 `Has.lam`의 첫 전제는 곱
`Bool → Bool`의 형성이고, 적용 규칙 `Has.app`의 결론은 공역에 인자를 대입한다. (a)에
`embed_typed`를 적용한 결과와 비교한다. (d) 항을 실행한다. 네 걸음이고, 첫 걸음은 인자
`m` 안에서 일어난다. -/

def letExample : Simple.Tm :=
  Simple.Tm.app (Simple.Tm.lam (Simple.Tm.app Simple.flipBit (Simple.Tm.var 0))) Simple.m

theorem letExample_simple : Simple.HasType [] letExample Simple.Ty.bool := sorry

theorem letExample_embed :
    embed letExample = E.app (E.lam (E.app flipBit (E.var 0))) m := sorry

theorem letExample_dep :
    Has [] (E.app (E.lam (E.app flipBit (E.var 0))) m) E.bool := sorry

theorem letExample_runs :
    Steps (E.app (E.lam (E.app flipBit (E.var 0))) m) (E.lit false) := sorry

/-! ## 과제 4.7 (좁은 관계에서 우주 가르기)

4.9절은 변환에서 우주를 가르는 증명을 범위 밖으로 남긴다. 훨씬 좁은 관계인 실행에서는
증명이 짧다. (a) 우주에서 나가는 걸음은 없다. (b) 우주에서 시작하는 유한 실행은 모두
비어 있다. (c) `U_i`와 `U_j`에서 시작한 실행이 같은 식에 이르면 `i = j`다. (d) 따라서
`U₁`과 `U₂`에는 공통 결과가 없다. (e) 변환은 다르다. `U₁`과 변환 가능하지만 트리 `U₁`은
아닌 식을 찾는다. 그런 다음 (b)가 변환에서는 왜 성립하지 않는지, 그리고 변환의 어떤
성질이 있으면 `¬ Conv (E.univ 1) (E.univ 2)`를 증명할 수 있는지 주석으로 설명한다. -/

theorem univStep_none : ¬ Step (E.univ i) e := sorry

theorem univSteps_eq (h : Steps (E.univ i) e) : e = E.univ i := sorry

theorem univSteps_apart (h₁ : Steps (E.univ i) e) (h₂ : Steps (E.univ j) e) : i = j := sorry

theorem univ_one_two_apart : ¬ ∃ e, Steps (E.univ 1) e ∧ Steps (E.univ 2) e := sorry

theorem univ_conv_moves : ∃ e, Conv (E.univ 1) e ∧ e ≠ E.univ 1 := sorry

end Dep
