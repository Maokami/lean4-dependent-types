import DTBook.Translations.Ch25

/-!
# 4장 · 해답

연습 시트와 과제 시트의 모든 선언을 같은 머리로 증명한다.
-/

namespace Dep

/-! ## 연습 4.1 -/

def unlessTy (b A B : E) : E := E.ite b B A

-- `unless b then A else B`는 두 가지를 바꾼 조건식이다. 그래서 형성은 우주 `U_i`에서 쓴
-- If 규칙이고, 전제의 순서만 바뀐다.
theorem unlessTy_typed (hb : Has Γ b E.bool) (hA : Has Γ A (E.univ i))
    (hB : Has Γ B (E.univ i)) : Has Γ (unlessTy b A B) (E.univ i) :=
  Has.ite hb hB hA

-- 리터럴 `true`이면 조건식은 then 가지 `B`를 고른다. If-True다.
theorem unlessTy_true : Conv (unlessTy (E.lit true) A B) B := Conv.iteTrue

-- `false`이면 else 가지 `A`를 고른다. If-False다.
theorem unlessTy_false : Conv (unlessTy (E.lit false) A B) A := Conv.iteFalse

-- `unless false then Bool else (Bool → Bool)`은 `Bool`로 계산된다. Conv에는 `Bool`에서 이
-- 타입으로 가는 등식이 필요하므로 계산을 거꾸로 읽는다.
theorem true_unless :
    Has [] (E.lit true) (unlessTy (E.lit false) E.bool (arr E.bool E.bool)) :=
  Has.conv Has.lit (Conv.symm unlessTy_false)
    (unlessTy_typed Has.lit Has.bool (Has.pi Has.bool Has.bool))

/-! ## 연습 4.2 -/

-- T(flip false) ≡ T(if false then false else true)   β, 조건 자리
--               ≡ T(true)                            If-False, 조건 자리
--               ≡ Bool                               If-True, 뿌리
-- 앞의 두 등식은 `T`의 조건 자리에 있으므로 합동 하나 `Conv.ite _ Conv.refl Conv.refl`로
-- 감싼다.
theorem T_flip_false : Conv (T (E.app flipBit (E.lit false))) E.bool :=
  Conv.trans (Conv.ite (Conv.trans Conv.beta Conv.iteFalse) Conv.refl Conv.refl)
    Conv.iteTrue

-- 전제 (3)은 `T(flip false) : U₀`이고, 여기에는 `flip false : Bool`이 필요하다. 1부가 이를
-- 유도하고 정리 4.4가 그 유도를 옮긴다. `show`는 정리의 결론을 글자 그대로 적는다.
theorem true_at_flip_false :
    Has [] (E.lit true) (T (E.app flipBit (E.lit false))) := by
  apply Has.conv Has.lit (Conv.symm T_flip_false)
  apply T_typed
  show Has (embedCtx [])
    (embed (Simple.Tm.app Simple.flipBit (Simple.Tm.lit false))) (embedTy Simple.Ty.bool)
  exact embed_typed (Simple.HasType.app Simple.flipBit_typed Simple.HasType.lit)

/-! ## 연습 4.3 -/

-- 조건은 조건식 `T b`의 첫 인자다. 두 가지는 그대로 둔다.
theorem T_cond_congr (h : Conv b c) : Conv (T b) (T c) :=
  Conv.ite h Conv.refl Conv.refl

-- 가정은 `c`에서 `b`로 가므로 합동을 쓰기 전에 방향을 뒤집는다.
theorem T_cond_congr_symm (h : Conv c b) : Conv (T b) (T c) :=
  T_cond_congr (Conv.symm h)

-- 안쪽 조건식의 조건에 합동을 쓰고, 이어서 `T`에 (a)를 쓴다.
theorem T_flipCond_congr (h : Conv b c) :
    Conv (T (E.ite b (E.lit false) (E.lit true)))
      (T (E.ite c (E.lit false) (E.lit true))) :=
  T_cond_congr (Conv.ite h Conv.refl Conv.refl)

-- 이 보조정리들은 어느 것도 `T(#0)`을 `Bool`로 바꾸지 못한다. 모두 바깥 조건식 `T`를 그대로
-- 두고 조건의 변환을 가정으로 요구한다. `T(#0)`에서 `T(true)`로 가려면 그 가정은 `#0 ≡ true`
-- 여야 하는데, 보조정리는 그것을 만들어 주지 않는다. (`#0 ≡ true`가 아예 유도되지 않는다는
-- 것은 합류성이 필요한 부정적 진술이고, 4.9절에서 범위 밖으로 두었다.)

/-! ## 연습 4.4 -/

-- 레벨 2의 Univ. `2 + 1`은 `3`으로 계산된다.
theorem univ_two : Has [] (E.univ 2) (E.univ 3) := Has.univ

-- 정의역 `Bool`의 레벨은 0, 공역 `U₀`의 레벨은 1이므로 곱의 레벨은 `max 0 1 = 1`이다.
-- 변수가 없는 등식이므로 `decide`가 계산한다.
theorem familyType_level : Has [] (E.pi E.bool (E.univ 0)) (E.univ 1) :=
  Has.piAtLevel Has.bool Has.univ (by decide)

-- `max i j = max j i`에는 변수가 있어 `decide`는 계산하지 못한다. `omega`가 증명한다.
theorem pi_level_swap (hA : Has Γ A (E.univ i)) (hB : Has (A :: Γ) B (E.univ j)) :
    Has Γ (E.pi A B) (E.univ (max j i)) :=
  Has.piAtLevel hA hB (by omega)

/-! ## 과제 4.5 -/

def revFamily (b : E) : E := E.ite b (arr E.bool E.bool) E.bool

theorem revFamily_true : Conv (revFamily (E.lit true)) (arr E.bool E.bool) := Conv.iteTrue

theorem revFamily_false : Conv (revFamily (E.lit false)) E.bool := Conv.iteFalse

theorem revFamily_typed (h : Has Γ b E.bool) : Has Γ (revFamily b) (E.univ 0) :=
  Has.ite h (Has.pi Has.bool Has.bool) Has.bool

-- `arr Bool (R false)`는 `Π(Bool). ↑R(false)`이고, `↑R(false)`는 `R(false)`로 계산된다.
-- Cong-Π는 정의역을 그대로 두고(`Conv.refl`) 공역에서 계산한다(`revFamily_false`).
theorem arr_revFamily_false : Conv (arr E.bool (revFamily (E.lit false))) (arr E.bool E.bool) :=
  Conv.pi Conv.refl revFamily_false

-- 예 4.1과 같다. 조건 안에서 If-False, 이어서 뿌리에서 If-True.
theorem revFamily_m : Conv (revFamily m) (arr E.bool E.bool) :=
  Conv.trans (Conv.ite Conv.iteFalse Conv.refl Conv.refl) revFamily_true

/-! ## 과제 4.6 -/

def letExample : Simple.Tm :=
  Simple.Tm.app (Simple.Tm.lam (Simple.Tm.app Simple.flipBit (Simple.Tm.var 0))) Simple.m

-- (a) 몸 `flip s`의 타입을 문맥 `s : Bool`에서 정하고, 이어서 λ와 적용 규칙을 쓴다.
theorem letExample_simple : Simple.HasType [] letExample Simple.Ty.bool :=
  Simple.HasType.app
    (Simple.HasType.lam (Simple.HasType.app Simple.flipBit_typed
      (Simple.HasType.var Simple.Lookup.here)))
    Simple.m_typed

-- (b) 번역은 모양과 인덱스를 그대로 둔다.
theorem letExample_embed :
    embed letExample = E.app (E.lam (E.app flipBit (E.var 0))) m := rfl

-- (c) λ 규칙에는 `Bool → Bool`의 형성과 `s : Bool`에서의 몸이 필요하다. 적용 규칙은 공역
-- `↑Bool`에 `m`을 대입한 타입을 주고, 그것은 `Bool`로 계산된다.
-- `embed_typed letExample_simple`도 같은 판단을 준다. 다만 형성 전제를 직접 쓰지 않고
-- `embedTy_typed`에서 얻는다.
theorem letExample_dep :
    Has [] (E.app (E.lam (E.app flipBit (E.var 0))) m) E.bool :=
  Has.app
    (Has.lam (Has.pi Has.bool Has.bool)
      (Has.app flipBit_typed (Has.var Lookup.here)))
    m_typed

-- (d) λ는 이미 값이므로 App-Arg가 `m`을 먼저 실행한다. 이어서 β가 `s`에 `true`를
-- 대입하고(닫힌 `flip`은 바뀌지 않는다), 2장의 `flip true` 두 걸음이 따른다.
theorem letExample_runs :
    Steps (E.app (E.lam (E.app flipBit (E.var 0))) m) (E.lit false) :=
  Steps.head (Step.appArg Value.lam Step.iteFalse)
    (Steps.head (Step.beta Value.lit)
      (Steps.head (Step.beta Value.lit)
        (Steps.head Step.iteTrue Steps.refl)))

/-! ## 과제 4.7 -/

-- `Step`의 어느 생성자도 왼쪽에 우주를 두지 않는다.
theorem univStep_none : ¬ Step (E.univ i) e := by
  intro h
  cases h

-- 실행은 비어 있거나 한 걸음으로 시작하는데, (a)가 그 걸음을 배제한다.
theorem univSteps_eq (h : Steps (E.univ i) e) : e = E.univ i := by
  cases h with
  | refl => rfl
  | head s _ => cases s

-- (b)에 따라 두 실행은 각각 `U_i`와 `U_j`에서 끝나므로 `U_i = U_j`다. 이 트리 등식에
-- `cases`를 쓰면 두 레벨이 같아진다.
theorem univSteps_apart (h₁ : Steps (E.univ i) e) (h₂ : Steps (E.univ j) e) : i = j := by
  cases univSteps_eq h₁
  cases univSteps_eq h₂
  rfl

theorem univ_one_two_apart : ¬ ∃ e, Steps (E.univ 1) e ∧ Steps (E.univ 2) e := by
  intro h
  obtain ⟨e, h₁, h₂⟩ := h
  exact absurd (univSteps_apart h₁ h₂) (by decide)

-- If-True를 거꾸로 읽으면 우주가 조건식과 변환 가능해진다.
theorem univ_conv_moves : ∃ e, Conv (E.univ 1) e ∧ e ≠ E.univ 1 :=
  ⟨E.ite (E.lit true) (E.univ 1) E.bool, Conv.symm Conv.iteTrue, by decide⟩

-- (b)가 변환에서 성립하지 않는 이유: 변환은 대칭이고 합동이므로, 우주에서 출발해 위의
-- 식처럼 다시 그 우주로 계산되는 식에 이른다. `U₁`과 `U₂`를 가르려면 합류성이 필요하다.
-- `a ≡ b`이면, 모든 자리에서 계산할 수 있는 축약 아래에서 `a`와 `b`가 공통의 식으로
-- 축약된다는 성질이다. 이것이 있으면 `U₁ ≡ U₂`에서 두 우주의 공통 축약 결과를 얻고, 우주는
-- 자기 자신으로만 축약되므로 `U₁ = U₂`가 되어 `cases`로 반박된다. 합류성의 증명이 이 책의
-- 범위를 넘는 부분이다(4.9절).

end Dep
