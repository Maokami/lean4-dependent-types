import DTBook.Translations.Ch25

/-!
# 4장 · 연습 시트

4장의 언어로 계산하고, 유도하고, 레벨을 따지는 문제다. 각 `sorry`를 증명으로 바꾼다.
공유 언어(`E`, `Has`, `WF`, `Conv`, `T`, `m`, `flipBit`, `T_typed`, `T_true`, `T_false`),
동반 파일(`embed`, `embed_typed`), 그리고 이 장의 `Has.piAtLevel`을 쓸 수 있다.
-/

namespace Dep

/-! ## 연습 4.1 (타입을 고르는 뒤집힌 조건식)

타입 표기 `unless b then A else B`는 `if b then B else A`를 뜻한다. 4.2절의 `T`처럼 약기로
정의하고 규칙을 유도한다. (a) 같은 레벨의 두 타입과 불 조건이 주어졌을 때의 형성 규칙,
(b) 두 계산 규칙, (c) 쓰임새로 `true`에 타입 `unless false then Bool else (Bool → Bool)`을
준다. (b)에서 리터럴 `true`에는 조건식의 어느 계산 규칙을 쓰는가? `false`에는 왜 다른 규칙을
쓰는가? -/

def unlessTy (b A B : E) : E := E.ite b B A

theorem unlessTy_typed (hb : Has Γ b E.bool) (hA : Has Γ A (E.univ i))
    (hB : Has Γ B (E.univ i)) : Has Γ (unlessTy b A B) (E.univ i) := sorry

theorem unlessTy_true : Conv (unlessTy (E.lit true) A B) B := sorry

theorem unlessTy_false : Conv (unlessTy (E.lit false) A B) A := sorry

theorem true_unless :
    Has [] (E.lit true) (unlessTy (E.lit false) E.bool (arr E.bool E.bool)) := sorry

/-! ## 연습 4.2 (타입 안에서 β를 거치는 계산)

`T(flip false)`를 손으로 계산한다. 조건이 적용이므로 첫 등식은 조건 자리 안에서 β를 쓰고,
다음 등식은 `flip` 몸의 조건식을, 마지막 등식은 뿌리에서 `T`의 조건식을 계산한다. 세 등식을
각 위치와 함께 적은 뒤 증명한다. 이어서 `true`에 타입 `T(flip false)`를 준다. Conv의
전제 (3)에는 `flip false : Bool`이 필요하다. 이 장에는 적용을 위한 규칙이 따로 없지만,
정리 4.4가 1부의 `flip false : Bool` 유도(`Simple.HasType.app`)를 옮겨 준다. `show`로
목표를 다시 적어 `embed_typed`를 쓸 수 있게 한다. -/

theorem T_flip_false : Conv (T (E.app flipBit (E.lit false))) E.bool := sorry

theorem true_at_flip_false :
    Has [] (E.lit true) (T (E.app flipBit (E.lit false))) := sorry

/-! ## 연습 4.3 (합동을 쓰는 세 가지 상황)

변환은 합동이다. 조건이 같으면 타입도 같다. (a) 합동 규칙 하나로 `T_cond_congr`를 증명한다.
(b) 이번에는 가정의 방향이 반대다. 증명을 쓰기 전에 `Conv.symm`이 어디에 들어가는지
말해 본다. (c) 조건 자체가 `flip`의 몸처럼 `b`에 대한 조건식이다. 안쪽 합동을 먼저 얻고
(a)로 바깥 합동을 얻는다. 끝으로 문맥 `b : Bool`에서 이 보조정리들 가운데 어느 것도
`T(#0)`을 `Bool`로 바꾸지 못하는 이유를 주석으로 설명한다. -/

theorem T_cond_congr (h : Conv b c) : Conv (T b) (T c) := sorry

theorem T_cond_congr_symm (h : Conv c b) : Conv (T b) (T c) := sorry

theorem T_flipCond_congr (h : Conv b c) :
    Conv (T (E.ite b (E.lit false) (E.lit true)))
      (T (E.ite c (E.lit false) (E.lit true))) := sorry

/-! ## 연습 4.4 (레벨)

증명하기 전에 각 레벨을 먼저 계산한다. (a) 우주 `U₂`. (b) `z ↦ T(z)` 같은 `Bool` 위의
타입 가족들의 타입 `Πb:Bool. U₀`. (c) 정의역의 레벨이 `i`, 공역의 레벨이 `j`인 곱을 레벨
`max j i`에서 진술한다. 레벨 등식은 `decide`와 `omega` 중 무엇으로 증명하는가? 왜
그런가? -/

theorem univ_two : Has [] (E.univ 2) (E.univ 3) := sorry

theorem familyType_level : Has [] (E.pi E.bool (E.univ 0)) (E.univ 1) := sorry

theorem pi_level_swap (hA : Has Γ A (E.univ i)) (hB : Has (A :: Γ) B (E.univ j)) :
    Has Γ (E.pi A B) (E.univ (max j i)) := sorry

end Dep
