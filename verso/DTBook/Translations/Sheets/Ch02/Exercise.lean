import DTBook.Translations.Ch02

/-!
# 2장 · 연습 시트

먼저 등식의 오른쪽을 손으로 계산한 다음 Lean에서 증명한다. 각 `sorry`를
정의나 증명으로 채운다.
-/

namespace Simple.FunctionsAndSubstitution.Sheet

/-! ## 연습 2.1 (리스트의 항목 세기)

빈 리스트와 `_ :: xs` 두 경우로 나누어 길이 함수를 정의한다. `List.length`와 같은 값을
내고, 이어 붙인 리스트에서는 두 길이의 합이 나옴을 증명한다. 두 증명 모두
첫 리스트에 대해 귀납하고 정의의 계산 등식으로 단순화한다. 항상 0을 돌려주는
함수에서도 이어 붙이기 등식이 성립함을 확인한다.
-/

def listLength : List Ty → Nat := sorry

theorem listLength_agrees (Γ : List Ty) : listLength Γ = Γ.length := sorry

theorem listLength_append (Γ Δ : List Ty) :
    listLength (Γ ++ Δ) = listLength Γ + listLength Δ := sorry

theorem zeroLength_append (Γ Δ : List Ty) :
    (fun _ : List Ty => 0) (Γ ++ Δ) =
      (fun _ : List Ty => 0) Γ + (fun _ : List Ty => 0) Δ := sorry

/-! ## 연습 2.2 (참조 옮기기)

어떤 몸에서 바인더에 묶인 입력과 바깥 문맥의 변수를 함께 쓴다. 바깥 문맥의
맨 앞에 가정을 하나 추가한다. 람다 아래에서 두 인덱스가 어떻게 되는지 계산한다.
그다음 항등 함수에 `up`을 적용한 결과를 모든 입력에서 구한다. 두 인덱스
경우로 나누기 전에 `funext`를 쓴다.
-/

theorem raiseMixed :
    ren Nat.succ (Tm.lam (Tm.app (Tm.var 0) (Tm.var 1))) =
      Tm.lam (Tm.app (Tm.var 0) (Tm.var 2)) := sorry

theorem upIdentity : up (fun i => i) = fun i => i := sorry

/-! ## 연습 2.3 (두 자리 한꺼번에 바꾸기)

0번을 `#1`로, 모든 후속자 자리를 `false`로 보내는 치환 `σ`를 두 패턴으로 정의한다. 적용의
두 변수 잎에 치환이 어떻게 작용하는지 따라가 보자. 새로 넣은 `#1`은 도착
범위에 있는 결과이므로 그 자리에 넣는 것으로 치환이 끝난다.
-/

def exampleSubstitution : Nat → Tm := sorry

theorem replaceTogether :
    sub exampleSubstitution (Tm.app (Tm.var 0) (Tm.var 1)) =
      Tm.app (Tm.var 1) (Tm.lit false) := sorry

/-! ## 연습 2.4 (타입으로 포획 알아보기)

바깥 변수 `z`의 타입을 `Bool → Bool`로 두고 안쪽 매개변수 `y`의 타입을 `Bool`로 둔다.
`λx. λy. x`의 몸에서 `z`를 바깥 매개변수 자리에 넣는다. 결과의 타입이 `Bool → (Bool → Bool)`임을 증명한다.
2.7절에서 치환을 잘못 올리면 `λy. y`가 나온다. 이 결과에는 그 타입을 줄 수
없음을 Lam, Var, Here를 거꾸로 읽어 증명한다.
-/

theorem capturedBodyCorrect :
    HasType [Ty.arr Ty.bool Ty.bool] (inst (Tm.lam (Tm.var 1)) (Tm.var 0))
      (Ty.arr Ty.bool (Ty.arr Ty.bool Ty.bool)) := sorry

theorem capturedBodyImpossible
    (h : HasType [Ty.arr Ty.bool Ty.bool] (Tm.lam (Tm.var 0))
      (Ty.arr Ty.bool (Ty.arr Ty.bool Ty.bool))) : False := sorry


/-! ## 연습 2.5 (호출의 타입과 걸음)

`flip (flip m)`의 타입을 유도하고 App-Arg를 두 번 써서 첫 걸음을 증명한다.
이제 함수 자리에 변수를 놓고 인자는 `m`으로 둔다. 적용의 세 걸음 규칙을
하나씩 거꾸로 읽어 어느 것도 쓸 수 없음을 보인다. 특히 App-Arg에는
함수 자리의 변수가 값이라는 증거가 필요하다. -/

theorem nestedFlip_typed :
    HasType [] (Tm.app flipBit (Tm.app flipBit m)) Ty.bool := sorry

theorem nestedFlip_first :
    Step (Tm.app flipBit (Tm.app flipBit m))
      (Tm.app flipBit (Tm.app flipBit (Tm.lit true))) := sorry

theorem variableCall_noStep
    (h : Step (Tm.app (Tm.var 0) m) u) : False := sorry

end Simple.FunctionsAndSubstitution.Sheet
