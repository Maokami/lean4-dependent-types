import DTBook.Translations.Ch23

/-!
# 2장 · 과제 시트

입력을 두 개 받는 표기로 넓힌다. 기존 언어의 생성자로 새 표기를 표현하고,
각 `sorry`를 정의나 증명으로 채운다.
-/

namespace Simple.FunctionsAndSubstitution.Sheet

/-! ## 과제 2.6 (두 입력)

`λx y. b`를 `λx. λy. b`의 줄임말로 쓴다. `b`에서 가장 가까운 바인더는 `y`다.
이미 인덱스로 적은 몸을 받아 이 추상화를 만드는 약기를 정의한다.
`B :: A :: Γ`에서 몸의 타입 `C`를 유도하면 추상화의 타입이 `A → B → C`가 되는 규칙을
증명한다. 왼쪽부터 묶인 호출 `f a b`의 타입 규칙도 유도한다.
두 규칙 모두 기존 생성자를 그대로 써서 만든다.
-/

def lamTwo (b : Tm) : Tm := sorry

theorem lamTwo_typed (hb : HasType (B :: A :: Γ) b C) :
    HasType Γ (lamTwo b) (Ty.arr A (Ty.arr B C)) := sorry

theorem twoCalls_typed (hf : HasType Γ f (Ty.arr A (Ty.arr B C)))
    (ha : HasType Γ a A) (hb : HasType Γ b B) :
    HasType Γ (Tm.app (Tm.app f a) b) C := sorry

/-!
바깥 변수 `z`를 남겨 두자. `λx y. λw. if y then x else z`에 먼저 `x`의
인자로 `true`를 주고, 이어서 `y`의 인자로 자유 변수 `z`를 준다.
`replaceTwo a b`는 0번을 `b`로, 1번을 `a`로, `i+2`번을 `#i`로 보낸다.
이 치환을 남은 바인더 `w` 아래에 적용한다. 한 변수 치환을 두 번 하는
계산과 결과 트리를 대조한다. 끼워 넣은 변수와 처음부터 있던 변수는
바깥 문맥의 같은 자리를 가리켜야 한다.
-/

def replaceTwo (a b : Tm) : Nat → Tm := sorry

theorem replaceTwo_scope :
    sub (replaceTwo (Tm.lit true) (Tm.var 0))
      (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))) =
      Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 1)) := sorry

theorem replaceTwo_agrees :
    sub (replaceTwo (Tm.lit true) (Tm.var 0))
      (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))) =
      inst (Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 2)))
        (Tm.var 0) ∧
      inst (Tm.lam (Tm.lam (Tm.ite (Tm.var 1) (Tm.var 2) (Tm.var 3))))
        (Tm.lit true) =
        Tm.lam (Tm.lam (Tm.ite (Tm.var 1) (Tm.lit true) (Tm.var 2))) :=
  sorry

/-! ## 과제 2.7 (열린 첫 입력)

바깥 문맥이 `z : Bool`일 때 `a = flip z`로 놓는다. `λx y. flip x`의 몸에서 `x` 자리에 `a`를
넣는다. 몸에는 여전히 `y`를 묶는 바인더가 들어 있으므로, 삽입한 인자 속에서
`z`를 가리키는 인덱스를 밀어 올려야 한다. 결과 트리를 계산하고 정리 2.3의
한 변수 치환으로 `Bool → Bool` 타입을 증명한다. 그다음 `y` 자리에 `false`를 넣고
남은 `z`의 인덱스를 구한다. 이 등식은 값 전제 없이 구문에 치환한 결과다.
-/

theorem twoInputs_open :
    inst (Tm.lam (Tm.app flipBit (Tm.var 1))) (Tm.app flipBit (Tm.var 0)) =
      Tm.lam (Tm.app flipBit (Tm.app flipBit (Tm.var 1))) := sorry

theorem twoInputs_openTyped :
    HasType [Ty.bool]
      (inst (Tm.lam (Tm.app flipBit (Tm.var 1))) (Tm.app flipBit (Tm.var 0)))
      (Ty.arr Ty.bool Ty.bool) := sorry

theorem twoInputs_openSecond :
    inst (Tm.app flipBit (Tm.app flipBit (Tm.var 1))) (Tm.lit false) =
      Tm.app flipBit (Tm.app flipBit (Tm.var 0)) := sorry

end Simple.FunctionsAndSubstitution.Sheet
