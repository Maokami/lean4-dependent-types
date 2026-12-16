import DTBook.Translations.Ch01

/-!
# 1장 · 연습 시트

조건식의 한 걸음에 대한 거꾸로 가는 증명, 손 계산, 역전을 연습한다. 각 `sorry`를 증명으로
바꾼다. 장의 정의 `nestedIf`, `reducedIf`, `IfStep`, 정리 `stepNested`, `stepReduced`,
`IfStep.lit_no_step`, `ifStep_deterministic`을 쓸 수 있다.
1.5–1.7절의 걸음 규칙과 역전을 직접 적용한다.
-/

namespace Simple

/-! ## 연습 1.1 (함의 두 개를 잇기)

`B`가 `C`를 함의하고 `A`가 `B`를 함의하면 `A`는 `C`를 함의한다. 아래 첫 진술은 두 규칙 `g`, `f`와
증명 `a`를 인자로 받는다. 둘째 진술은 같은 사실을 함의의 사슬로 쓴 것이다. 거기서는 왜 규칙마다
괄호가 따로 필요한가? 첫째는 항으로, 둘째는 전술 `intro`, `apply`, `exact`로 증명한다.

그런 다음 항에서 `g (f a)`를 `g a`로 바꿔 본다. 실행하기 전에 Lean이 기대하는 타입과
실제로 찾는 타입을 예측하고, 어떤 증거가 빠졌는지 말한다. 확인한 뒤에는 되돌린다. -/

theorem composeTerm {A B C : Prop}
    (g : B → C) (f : A → B) (a : A) : C := sorry

theorem composeTactic {A B C : Prop} : (B → C) → (A → B) → A → C := sorry

/-! ## 연습 1.2 (함의 세 개)

세 번째 규칙 `h : C → D`가 있다고 하자. `composeTerm`으로 만든 증명을 `h`에 넘겨, `a : A`에서
`D`를 증명한다. `h`는 어떤 명제의 증명을 요구하는가? -/

theorem composeThree {A B C D : Prop}
    (f : A → B) (g : B → C) (h : C → D) (a : A) : D := sorry

/-! ## 연습 1.3 (세 걸음 가는 회로)

`if (if m then true else false) then false else true`의 실행을 손으로 계산한다. 걸음마다
한 줄씩 쓰고, 그 걸음을 만드는 규칙의 이름을 적고, 첫 걸음의 유도를 그린다. 그런 다음
처음 두 걸음을 Lean으로 증명한다. 셋째 걸음은 `stepReduced`다. -/

def threeFold : Tm :=
  Tm.ite (Tm.ite m (Tm.lit true) (Tm.lit false)) (Tm.lit false) (Tm.lit true)

def threeFoldA : Tm :=
  Tm.ite (Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)) (Tm.lit false)
    (Tm.lit true)

theorem threeFold_first : IfStep threeFold threeFoldA := sorry

theorem threeFold_second : IfStep threeFoldA reducedIf := sorry

/-! ## 연습 1.4 (길은 하나뿐이다)

`nestedIf`에서 나가는 모든 걸음은 `reducedIf`로 간다. 이를 말해 주는 장의 정리는 무엇이고,
그 밖에 어떤 유도가 필요한가? 그런 다음 연습 1.3의 회로가 한 걸음에 `reducedIf`에도
`false`에도 이르지 못함을 역전으로 보인다. 규칙마다 그것이 마지막 규칙이 될 수 없는 이유를
말한다. -/

theorem onlyStep (h : IfStep nestedIf u) : u = reducedIf := sorry

theorem threeFold_no_skip : ¬ IfStep threeFold reducedIf := sorry

theorem threeFold_no_jump : ¬ IfStep threeFold (Tm.lit false) := sorry

/-! ## 연습 1.5 (가지를 맞바꾸기)

`reducedIf`의 두 가지를 맞바꾼다. `if true then true else false`의 다음 항은 무엇이고, 어느
규칙이 유도를 끝내는가? 이 항이 `true`로 한 걸음 가고 `false`로는 한 걸음 가지 않음을
증명한다. -/

def swapped : Tm := Tm.ite (Tm.lit true) (Tm.lit true) (Tm.lit false)

theorem swapped_step : IfStep swapped (Tm.lit true) := sorry

theorem swapped_not_false : ¬ IfStep swapped (Tm.lit false) := sorry

/-! ## 연습 1.6 (규칙이 없는 회로)

어떤 λ에도 묶이지 않고 홀로 놓인 변수 `Tm.var i`는 리터럴이 아니고, 이 장의 어떤 규칙도 변수를
언급하지 않는다. 이런 변수는 한 걸음도 가지 못하고, 조건이 이런 변수인 조건식도 한 걸음 가지
못함을 증명한다. 각 유도를
끝내려면 어느 규칙이어야 하고, 그 규칙이 왜 안 되는가? -/

theorem var_no_step : ¬ IfStep (Tm.var i) u := sorry

theorem var_cond_no_step : ¬ IfStep (Tm.ite (Tm.var i) t e) u := sorry

end Simple
