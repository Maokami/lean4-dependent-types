import DTBook.Translations.Ch03

/-!
# 3장 · 해답

연습 시트와 과제 시트의 모든 선언을 같은 머리로 증명한다.
-/

namespace Simple

/-! ## 연습 3.1 -/

-- (a) 함수 자리의 `#0`은 변수이므로 값이 아니고 걸음도 없다. App-Fun은 `#0`의 걸음을, App-Arg는 함수가 값일 것을, β는 추상화를 요구한다.
theorem open_counterexample :
    HasType [.arr .bool .bool] (.app (.var 0) (.lit true)) .bool ∧
      Stuck (.app (.var 0) (.lit true)) := by
  refine ⟨.app (.var .here) .lit, ?_, ?_⟩
  · intro h
    cases h
  · intro u h
    cases h with
    | appFun h => cases h
    | appArg hv _ => cases hv

-- (b) 조건이 추상화다. If-Cond는 조건이 걸음을 가야 하고, If-True와 If-False는 리터럴을 요구한다. 유도는 `Γ ⊢ λx. x : Bool`을 담은 If로 끝나야 하는데 Lam은 화살표를 준다.
theorem closed_counterexample :
    (¬ ∃ A, HasType [] (.ite (.lam (.var 0)) (.lit true) (.lit false)) A) ∧
      Stuck (.ite (.lam (.var 0)) (.lit true) (.lit false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hex
    obtain ⟨A, h⟩ := hex
    cases h with
    | ite hc _ _ => cases hc
  · intro h
    cases h
  · intro u h
    cases h with
    | iteCond h => cases h

/-! ## 연습 3.2 -/

-- 타입이 없음은 `reader_untypable`과 같은 방식으로 실패하고, 실행은 첫 가지를 고른다.
theorem safe_but_untyped :
    (¬ ∃ A, HasType [] (.ite (.lit true) (.lit true) flipBit) A) ∧
      Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) := by
  refine ⟨?_, .head .iteTrue .refl⟩
  intro hex
  obtain ⟨A, h⟩ := hex
  cases h with
  | ite _ ht he =>
    cases ht
    cases he

/-! ## 연습 3.3 -/

def flipTwice : Tm := .app flipBit (.app flipBit (.lit true))

theorem flipTwice_typed : HasType [] flipTwice .bool :=
  .app flipBit_typed (.app flipBit_typed .lit)

-- 손으로 실행한 경로. 모든 항의 타입은 `Bool`이다.
--   flip (flip true) → flip (if true then false else true) → flip false
--     → if false then false else true → true
theorem flipTwice_runs : Steps flipTwice (.lit true) :=
  .head (.appArg .lam (.beta .lit))
    (.head (.appArg .lam .iteTrue)
      (.head (.beta .lit) (.head .iteFalse .refl)))

-- 첫 걸음에 preservation을 한 번 쓴다. 인자의 β 걸음을 `.appArg`로 올린 것이다.
theorem flipTwice_middle :
    HasType [] (.app flipBit (.ite (.lit true) (.lit false) (.lit true))) .bool :=
  preservation (.appArg .lam (.beta .lit)) flipTwice_typed

/-! ## 연습 3.4 -/

-- 논리합이 `Or.inl b`이면 규칙 `f`가 `b : B`를 `C`로 바꾼다. `Or.inr c`이면 규칙이 필요 없다.
theorem collapseOr {A B C : Prop} (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := by
  obtain ⟨a, hbc⟩ := h
  rcases hbc with b | c
  · exact ⟨a, f b⟩
  · exact ⟨a, c⟩

/-! ## 연습 3.5 -/

theorem stuck_iff (t : Tm) : Stuck t ↔ ¬ (Value t ∨ ∃ u, Step t u) := by
  constructor
  · intro hstuck h
    obtain ⟨hnv, hns⟩ := hstuck
    rcases h with hv | ⟨u, s⟩
    · exact hnv hv
    · exact hns u s
  · intro h
    exact ⟨fun hv => h (.inl hv), fun u s => h (.inr ⟨u, s⟩)⟩

-- 같은 진술이 한 줄로도 증명된다. `by simp [Stuck]`.

/-! ## 연습 3.6 -/

def idLam : Tm := .lam (.var 0)

-- β가 `#0` 자리에 인자를 넣으므로 결과는 인자 자신이다. 그 항은 값이고, 몸 안의 `m`은 실행되지 않는다.
theorem body_redex_path :
    Steps (.app idLam (.lam m)) (.lam m) ∧ Value (.lam m) ∧ (∃ u, Step m u) ∧
      ∀ u, ¬ Step (.lam m) u :=
  ⟨.head (.beta .lam) .refl, .lam, ⟨_, .iteFalse⟩, fun _ h => nomatch h⟩

/-! ## 과제 3.7 -/

-- `b`는 `x`의 바인더 아래에 있고, `t`는 `x`와 `y`의 바인더 아래에 있다.
def letSeq (a b t : Tm) : Tm := letIn a (letIn b t)

theorem letSeq_typed (ha : HasType Γ a A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) : HasType Γ (letSeq a b t) C :=
  letIn_typed ha (letIn_typed hb ht)

/-! ## 과제 3.8 -/

-- `inst (letIn b t) v`는 `letIn (inst b v) (sub (lift (single v)) t)`로 계산된다. `y`의 바인더 때문에 `t`가 올린 치환을 만난다.
theorem letSeq_step (hv : Value v) :
    Step (letSeq v b t) (letIn (inst b v) (sub (lift (single v)) t)) :=
  .beta hv

/-! ## 과제 3.9 -/

-- 첫 치환은 한 변수 형태의 정리 2.3이다. 둘째 치환은 `B :: A :: Γ`를 `B :: Γ`로 보내며, `A :: Γ`를 `Γ`로 보내는 치환을 올린 것이다.
theorem letSeq_preserves (hv : HasType Γ v A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) :
    HasType Γ (letIn (inst b v) (sub (lift (single v)) t)) C := by
  have single : SubOK Γ (single v) (A :: Γ) := by
    intro i D hl
    cases hl with
    | here => exact hv
    | there hl => exact .var hl
  exact letIn_typed (hv.inst hb) (ht.subst single.lift)

/-! ## 과제 3.10 -/

-- 몸 `b`도 `v`도 임의의 항이므로 리터럴 규칙은 쓸 수 없다. 역전을 두 번 하면 `ha : Γ ⊢ v : A'`와 `hb : A' :: Γ ⊢ b : A`가 남고, 이 둘이 정리 2.3의 전제 그대로다. 몸이 `#0`일 때에만 결과가 `v`와 같아져 `ha`만으로 증명이 끝난다.
theorem beta_preserves (h : HasType Γ (.app (.lam b) v) B) :
    HasType Γ (inst b v) B := by
  cases h with
  | app hf ha =>
    cases hf with
    | lam hb => exact ha.inst hb

/-! ## 과제 3.11 (선택) -/

def omegaTm : Tm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

-- β는 `#0 #0`의 `#0` 자리에 추상화를 넣고, 그 결과가 다시 `omegaTm`이다.
theorem omega_step : Step omegaTm omegaTm := .beta .lam

-- App-Fun과 App-Arg는 추상화의 걸음을 요구하는데 추상화에는 걸음이 없다. β만 남는다.
theorem omega_only_step (h : Step omegaTm u) : u = omegaTm := by
  cases h with
  | appFun h => cases h
  | appArg _ h => cases h
  | beta _ => rfl

-- `omegaTm`에서 출발하는 모든 경로는 `omegaTm`에 머무르는데, 이 항은 값이 아니다. 함수도 인자도 값인데 적용은 멈추지 않으므로, 타입 가정 없이는 “둘이 각각 값에 도달하면 적용도 값에 도달한다”가 거짓이다. 이 항에는 타입 유도가 없어서 정리 3.9를 적용할 수 없다. 3.6절처럼 경로의 출발점은 변수로 둔다.
theorem omega_diverges : ¬ Halts omegaTm := by
  intro hh
  obtain ⟨v, hs, hv⟩ := hh
  have stays : ∀ {a w}, Steps a w → a = omegaTm → w = omegaTm := by
    intro a w hs
    induction hs with
    | refl => intro h; exact h
    | head s _ ih =>
      intro h
      subst_vars
      exact ih (omega_only_step s)
  have hw := stays hs rfl
  subst_vars
  cases hv

/-! ## 과제 3.12 (선택) -/

-- 첫째 절: `flip`은 값이므로 빈 경로로 멈춘다. 둘째 절: 좋은 인자는 리터럴 `b`에 도달한다. 그 경로를 올리면 적용이 `flip b`에 도달하고, β 한 걸음과 조건식 한 걸음이 리터럴 `!b`를 준다.
theorem good_flip : Good (.arr .bool .bool) flipBit := by
  refine ⟨⟨flipBit, .refl, .lam⟩, ?_⟩
  intro a _ ga
  obtain ⟨b, hb⟩ := ga
  have lifted : Steps (.app flipBit a) (.app flipBit (.lit b)) :=
    Steps.map (fun x => .app flipBit x) (.appArg .lam) hb
  cases b
  · exact ⟨true, lifted.trans (.head (.beta .lit) (.head .iteFalse .refl))⟩
  · exact ⟨false, lifted.trans (.head (.beta .lit) (.head .iteTrue .refl))⟩

-- 변수에는 걸음이 없으므로 `#0`에서 나가는 경로는 빈 경로뿐이고 그것은 `#0`에서 끝난다.
theorem not_good_var : ¬ Good .bool (.var 0) := by
  intro h
  obtain ⟨b, hs⟩ := h
  cases hs with
  | head s _ => cases s

end Simple
