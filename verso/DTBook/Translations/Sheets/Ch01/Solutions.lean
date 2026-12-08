import DTBook.Translations.Ch01

/-!
# 1장 · 해답

연습 시트와 과제 시트의 모든 선언을 같은 머리로 증명한다.
-/

namespace Simple

/-! ## 연습 1.1 -/

-- `g`는 `B`의 증명이 필요하다. 가진 증명 `a`는 `A`의 증명이므로 먼저 `f`를 적용하고 그 결과를
-- `g`에 넘긴다. `g a`로 바꾸면 기대하는 타입은 `B`이고 실제 타입은 `A`다. 빠진 증거는 `B`의
-- 증명이며, 그것을 줄 수 있는 것은 `f`뿐이다.
theorem composeTerm {A B C : Prop}
    (g : B → C) (f : A → B) (a : A) : C :=
  g (f a)

-- 사슬 `(B → C) → (A → B) → A → C`에서 규칙은 진술 전체의 인자이므로 각각 괄호가 필요하다.
-- 괄호가 없으면 화살표가 오른쪽으로 묶인다.
-- `intro g f a` 뒤의 목표는 `C`다. `apply g`가 `B`로, `apply f`가 `A`로 바꾼다.
theorem composeTactic {A B C : Prop} : (B → C) → (A → B) → A → C := by
  intro g f a
  apply g
  apply f
  exact a

/-! ## 연습 1.2 -/

-- `h`는 `C`의 증명을 요구하고 `composeTerm g f a`가 그 증명이다. `f`와 `g`를 바꿔 넣으면
-- 실패한다. `composeTerm`의 첫 인자는 최종 명제로 끝나야 하기 때문이다.
theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D :=
  h (composeTerm g f a)

/-! ## 연습 1.3 -/

-- 손 계산과 걸음마다의 규칙:
--   if (if m then true else false) then false else true
--   → if (if true then true else false) then false else true   (If-Cond, If-Cond, If-False)
--   → if true then false else true                             (If-Cond, If-True)
--   → false                                                    (If-True)
def threeFold : Tm :=
  Tm.ite (Tm.ite m (Tm.lit true) (Tm.lit false)) (Tm.lit false) (Tm.lit true)

def threeFoldA : Tm :=
  Tm.ite (Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)) (Tm.lit false)
    (Tm.lit true)

-- 걸음은 입력선 안에서 일어난다. 공리 If-False를 If-Cond 두 개가 감싼다.
theorem threeFold_first : IfStep threeFold threeFoldA :=
  IfStep.iteCond (IfStep.iteCond IfStep.iteFalse)

theorem threeFold_second : IfStep threeFoldA reducedIf :=
  IfStep.iteCond IfStep.iteTrue

/-! ## 연습 1.4 -/

-- 주어진 유도와 `stepNested`에 정리 1.3을 적용한다.
theorem onlyStep (h : IfStep nestedIf u) : u = reducedIf :=
  ifStep_deterministic h stepNested

-- `threeFold`의 조건은 조건식이므로 마지막 규칙은 If-Cond뿐이다. 그 도착점은 `c'`가 조건의
-- 걸음인 `if c' then false else true`의 모양이어야 한다. 조건 `if m then true else false`의
-- 그 걸음도 If-Cond로 끝나야 하는데, If-Cond의 도착점은 조건식이지 리터럴 `true`가 아니다.
theorem threeFold_no_skip : ¬ IfStep threeFold reducedIf := by
  intro h
  cases h with
  | iteCond h' => cases h'

-- 리터럴로 가는 걸음은 조건이 리터럴이어야 하는데, 조건은 조건식이다.
theorem threeFold_no_jump : ¬ IfStep threeFold (Tm.lit false) := by
  intro h
  cases h

/-! ## 연습 1.5 -/

def swapped : Tm := Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)

-- 조건이 리터럴 `true`이므로 If-True가 then 가지 `true`를 고른다.
theorem swapped_step : IfStep swapped (Tm.lit true) :=
  IfStep.iteTrue

-- 맞는 규칙은 If-True뿐이고, 그 도착점은 `false`가 아니라 `true`다.
theorem swapped_not_false : ¬ IfStep swapped (Tm.lit false) := by
  intro h
  cases h

/-! ## 연습 1.6 -/

-- `IfStep`의 어떤 생성자도 변수를 출발점으로 갖지 않는다.
theorem var_no_step : ¬ IfStep (Tm.var i) u := by
  intro h
  cases h

-- 적용될 수 있는 규칙은 If-Cond뿐이고, 그 전제는 변수의 걸음이 된다.
theorem var_cond_no_step : ¬ IfStep (Tm.ite (Tm.var i) t e) u := by
  intro h
  cases h with
  | iteCond h' => exact var_no_step h'

/-- 리터럴, 조건식, 부정. -/
inductive NTm where
  | lit (b : Bool)
  | ite (c t e : NTm)
  | not (t : NTm)

/-- 정의 1.1의 세 규칙, 리터럴에 적용한 `not`의 규칙 둘, 인자의 한 걸음을 올리는 규칙
하나. -/
inductive NStep : NTm → NTm → Prop where
  | iteTrue : NStep (NTm.ite (NTm.lit true) t e) t
  | iteFalse : NStep (NTm.ite (NTm.lit false) t e) e
  | iteCond : NStep c c' → NStep (NTm.ite c t e) (NTm.ite c' t e)
  | notTrue : NStep (NTm.not (NTm.lit true)) (NTm.lit false)
  | notFalse : NStep (NTm.not (NTm.lit false)) (NTm.lit true)
  | notArg : NStep t t' → NStep (NTm.not t) (NTm.not t')

/-! ## 과제 1.7 -/

-- 손 계산:
--   not (not nm) → not (not true)   (notArg, notArg, If-False)
--                → not false        (notArg, notTrue)
--                → true             (notFalse)
def nm : NTm := NTm.ite (NTm.lit false) (NTm.lit false) (NTm.lit true)

theorem notnot_first :
    NStep (NTm.not (NTm.not nm)) (NTm.not (NTm.not (NTm.lit true))) :=
  NStep.notArg (NStep.notArg NStep.iteFalse)

theorem notnot_second :
    NStep (NTm.not (NTm.not (NTm.lit true))) (NTm.not (NTm.lit false)) :=
  NStep.notArg NStep.notTrue

theorem notnot_third : NStep (NTm.not (NTm.lit false)) (NTm.lit true) :=
  NStep.notFalse

/-! ## 과제 1.8 -/

-- 여섯 규칙의 결론은 모두 `ite`나 `not`으로 시작한다.
theorem NStep.lit_no_step : ¬ NStep (NTm.lit b) u := by
  intro h
  cases h

/-! ## 과제 1.9 -/

-- `notTrue`와 `notArg`의 겹침은 리터럴 `true`의 걸음을 필요로 하는데, 그런 걸음은 없다.
theorem not_true_only (h : NStep (NTm.not (NTm.lit true)) u) : u = NTm.lit false := by
  cases h with
  | notTrue => rfl
  | notArg h' => exact absurd h' NStep.lit_no_step

theorem not_false_only (h : NStep (NTm.not (NTm.lit false)) u) : u = NTm.lit true := by
  cases h with
  | notFalse => rfl
  | notArg h' => exact absurd h' NStep.lit_no_step

/-! ## 과제 1.10 -/

-- 새 경우는 셋이다. `notTrue`와 `notFalse`에서는 둘째 유도가 `notArg`로 끝날 수 있는데, 과제
-- 1.8이 이를 배제한다. `notArg`에서는 둘째 유도가 `notTrue`나 `notFalse`로 끝날 수 있다. 그러면
-- 인자가 리터럴이고 `notArg`의 전제는 리터럴에서 나가는 걸음이므로 과제 1.8이 배제한다.
-- `notArg`로 끝나면 귀납가정이 적용된다.
theorem nstep_deterministic {t u v : NTm}
    (hu : NStep t u) (hv : NStep t v) : u = v := by
  induction hu generalizing v with
  | iteTrue =>
    cases hv with
    | iteTrue => rfl
    | iteCond h => exact absurd h NStep.lit_no_step
  | iteFalse =>
    cases hv with
    | iteFalse => rfl
    | iteCond h => exact absurd h NStep.lit_no_step
  | iteCond h ih =>
    cases hv with
    | iteTrue => exact absurd h NStep.lit_no_step
    | iteFalse => exact absurd h NStep.lit_no_step
    | iteCond k =>
      cases ih k
      rfl
  | notTrue =>
    cases hv with
    | notTrue => rfl
    | notArg h => exact absurd h NStep.lit_no_step
  | notFalse =>
    cases hv with
    | notFalse => rfl
    | notArg h => exact absurd h NStep.lit_no_step
  | notArg h ih =>
    cases hv with
    | notTrue => exact absurd h NStep.lit_no_step
    | notFalse => exact absurd h NStep.lit_no_step
    | notArg k =>
      cases ih k
      rfl

/-! ## 과제 1.11 -/

inductive NStepBad : NTm → NTm → Prop where
  | iteTrue : NStepBad (NTm.ite (NTm.lit true) t e) t
  | iteFalse : NStepBad (NTm.ite (NTm.lit false) t e) e
  | iteCond : NStepBad c c' → NStepBad (NTm.ite c t e) (NTm.ite c' t e)
  | notTrue : NStepBad (NTm.not (NTm.lit true)) (NTm.lit false)
  | notFalse : NStepBad (NTm.not (NTm.lit false)) (NTm.lit true)
  | notArg : NStepBad t t' → NStepBad (NTm.not t) (NTm.not t')
  | notNot : NStepBad (NTm.not (NTm.not t)) t

-- 항 `not (not true)`는 `notNot`으로 `true`가 되고, `notArg`와 `notTrue`로 `not false`가
-- 된다. 둘은 다르다. 바깥 `not`에는 두 규칙이 적용된다. 바깥 부정의 인자 `not true`는
-- 리터럴이 아니라서 한 걸음 갈 수 있고, 그래서 `notArg`가 적용된다. 과제 1.9에서는 인자가
-- 리터럴이라 걸음이 없었고, 그 점이 `notArg`를 배제했다.
theorem notNot_not_deterministic :
    ¬ (∀ t u v, NStepBad t u → NStepBad t v → u = v) := by
  intro h
  cases h (NTm.not (NTm.not (NTm.lit true))) (NTm.lit true)
    (NTm.not (NTm.lit false)) NStepBad.notNot
    (NStepBad.notArg NStepBad.notTrue)

end Simple
