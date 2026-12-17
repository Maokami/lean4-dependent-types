import DTBook.Translations.Ch11

/-! # 11장 · 해답 -/

namespace Dep.Ch11Sheets
open Check

def fork11 : E := .ite (.lit true) (.ann .tt .unit) .tt

def left11 : E := .ann .tt .unit

def right11 : E := .ite (.lit true) .tt .tt

/-! ## 11.1

먼저 조건식을 뿌리에서 줄이고, 다른 경로에서는 참 가지의 주석만 지운다. 두 걸음과 tt에서 만나는 두 경로를 직접 적는다. -/

theorem forkLeft11 : Par fork11 left11 := .iteTrue (Par.rfl _)

theorem forkRight11 : Par fork11 right11 := .ite .lit (.annErase .tt) .tt

theorem forkJoin11 : ParStar left11 .tt ∧ ParStar right11 .tt := ⟨(Par.annErase .tt).star, (Par.iteTrue .tt).star⟩

/-! ## 11.2

두 응답 타입을 각각 줄인다. 불 타입과 얻은 곱 타입을 머리 분리로 구별한 뒤, 계산 등식을 따라 원래 두 타입으로 돌아간다. -/

theorem replyHeads11 (h : Conv .bool (arr .bool .bool)) : False := by
  cases h.separation (k := .bool) (l := .pi) rfl rfl

theorem repliesDifferent11 : ¬ Conv (T (.lit true)) (T (.lit false)) := fun h => replyHeads11 ((Conv.symm T_true).trans (h.trans T_false))

/-! ## 11.3

정준형 표에서 불 타입, 곱 타입, 자연수의 행을 채운다. 값에 주어진 타입 A에는 변환이 필요할 수 있다. -/

theorem boolValue11 (h : Has [] t A) (v : Value t) (c : Conv A .bool) :
    ∃ b, t = .lit b := by
  cases h.canonical v c (show form .bool = some .bool from rfl)
  exact ⟨_, rfl⟩

theorem functionValue11 (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    ∃ b, t = .lam b := by
  cases h.canonical v c (show form (.pi B C) = some .pi from rfl)
  exact ⟨_, rfl⟩

theorem natValue11 (h : Has [] t A) (v : Value t) (c : Conv A .nat) :
    t = .zero ∨ ∃ k, t = .succ k ∧ Value k := by
  cases h.canonical v c (show form .nat = some .nat from rfl) with
  | zero => exact .inl rfl
  | succ vk => exact .inr ⟨_, rfl, vk⟩

/-! ## 11.4

9장의 분류되지 않는 목표로 돌아간다. 유도가 있으면 따라오는 변환을 얻고 분리로 모순을 보인다. -/

theorem badTarget11 : ¬ Has [] (.lit true) (.ite (.lit true) .bool (.lit true)) := by
  intro h
  have c := unclassified_target_conv h
  cases c.separation (k := .bool) (l := .univ 0) rfl rfl

/-! ## 11.5

후속자 실행 걸음을 만든 뒤 결과에 직접 타입을 준다. 역전으로 앞수의 타이핑을 얻고 재귀 호출을 구성해 단계를 대입한다. 이 문제에서는 일반 보존 정리를 쓰지 않는다. -/

theorem natrecStep11 (v : Value k) :
    Step (.natrec P z s (.succ k)) (inst2 s k (.natrec P z s k)) := .natrecSucc v

theorem natrecResult11 (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero)) (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (sk : Has Γ (.succ k) .nat) :
    Has Γ (inst2 s k (.natrec P z s k)) (inst P (.succ k)) := by
  have kT := sk.succ_inv
  exact kT.instantiateStep (.natrec p zT sT kT) sT

/-! ## 11.6

빈 타입의 닫힌 항이 u에 도달한다고 하자. u가 같은 빈 타입을 가지며 다음 걸음이 있음을 증명한다. 이 함의가 유한 경로에 대한 말인 이유도 설명한다. -/

theorem emptyRetained11 (h : Has [] t .empty) (run : Steps t u) : Has [] u .empty := run.preservation .nil h

theorem emptyContinues11 (h : Has [] t .empty) (run : Steps t u) : ∃ w, Step u w := by
  rcases progress (emptyRetained11 h run) with v | step
  · exact False.elim ((emptyRetained11 h run).no_empty_value v)
  · exact step

/-! ## 11.7

선택. 이미 성공한 reduce는 한도를 하나 늘려도 같은 결과를 냄을 증명한다. 입력 항을 일반화해 귀납하고 next와 재귀 호출의 응답을 나눈다. 시작할 때 성공 가정이 필요하다. -/

theorem reduceExtraFuel11 (h : reduce deep fuel t = .ok result) :
    reduce deep (fuel + 1) t = .ok result := by
  induction fuel generalizing t with
  | zero =>
    cases qa : next deep t with
    | none => simpa only [reduce, qa] using h
    | some u => simp [reduce, qa] at h
  | succ n ih =>
    cases qa : next deep t with
    | none => simpa only [reduce, qa] using h
    | some u =>
      rcases u with ⟨u, hu⟩
      cases qr : reduce deep n u with
      | mismatch => simp [reduce, qa, qr, Result.bind] at h
      | exhausted => simp [reduce, qa, qr, Result.bind] at h
      | ok r =>
        have qr' := ih qr
        simpa only [reduce, qa, qr, qr'] using h

end Dep.Ch11Sheets
