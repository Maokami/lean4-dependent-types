import DTBook.Translations.Ch05

/-!
# 5장 · 연습 시트

5장의 판독기에 대한 계산 문제와 반례 문제다. 각 `sorry`를 증명으로 바꾼다. 정의 `read`,
`readerAt`, `T`, `m`과 4장의 사실(`T_typed`, `T_true`, `T_false`, `T_m`, `m_typed`)을
쓸 수 있다.
-/

namespace Dep

/-! ## 연습 5.1 (입력선 읽기)

`read m`의 실행을 한 줄에 한 단계씩 손으로 적고, 타입 `T(m)` 안에서 `m`을 계산하는
과정도 따로 적는다. 함수 `read`는 이미 값이므로 App-Arg가 인자 `m`을 먼저 줄이고,
항의 첫 단계는 `m` 안에서 일어난다. 타입은 실행되지 않는다. `T(m) ≡ Bool`은 변환이고,
`read m : Bool`을 유도하는 데는 아무것도 실행하지 않는다. 그런 다음 아래 네 진술을
증명한다. 항의 첫 단계, 전체 실행, 타입의 변환, 그리고 즉시 모드의 호출자에게 필요한
타입 `read m : Bool`이다. -/

theorem readM_first_step : Step (.app read m) (.app read (.lit true)) := sorry

theorem readM_runs : Steps (.app read m) (.lit true) := sorry

theorem T_m_bool : Conv (T m) .bool := sorry

theorem readM_bool : Has [] (.app read m) .bool := sorry

/-! ## 연습 5.2 (가지를 맞바꾸기)

판독기의 두 가지를 맞바꾸고 가족 `z.T(z)`는 그대로 둔다.
`readSwap = λb. case b return z.T(z) of true ⇒ flip | false ⇒ true`.

(a) 두 가지를 검사할 때 쓰는 가족의 두 인스턴스를 계산한다. 유도 `flip : Bool → Bool`과
`true : Bool`에서 이 인스턴스로 넘어가려면 변환 `Bool → Bool ≡ Bool`과
`Bool ≡ Bool → Bool`이 필요하다. 그 변환이 Bool-Elim의 어느 전제에 쓰이는지 말한다.

(b) `readSwap`의 타입이 `Πb:Bool. T(b)`라고 가정한다. 그 가정으로 호출
`readSwap false true`의 타입이 `Bool`임을 유도한다.

(c) 이 호출이 `true true`로 실행되고, `true true`는 막혀 있음을 보인다. 값이 아니고
한 걸음도 나아가지 못한다. (b)와 (c)를 합치면, `readSwap`에 판독기의 타입을 주었을 때
타입이 붙은 프로그램이 막힐 수 있다는 뜻이다. (그 타입의 유도가 없다는 것은 별개의
부정 명제다. 이 책이 설명하는 논증은 변환의 합류성을 쓰며, 5.10절에서 범위 밖으로 둔다.) -/

def readSwap : E := .lam (.elim (T (.var 0)) (.var 0) flipBit (.lit true))

theorem readSwap_expected :
    inst (T (.var 0)) (.lit true) = T (.lit true) ∧
      inst (T (.var 0)) (.lit false) = T (.lit false) := sorry

theorem readSwap_would_type (h : Has [] readSwap (.pi .bool (T (.var 0)))) :
    Has [] (.app (.app readSwap (.lit false)) (.lit true)) .bool := sorry

theorem readSwap_runs :
    Steps (.app (.app readSwap (.lit false)) (.lit true)) (.app (.lit true) (.lit true)) :=
  sorry

theorem readSwap_stuck (u : E) :
    ¬ Value (.app (.lit true) (.lit true)) ∧ ¬ Step (.app (.lit true) (.lit true)) u := sorry

/-! ## 연습 5.3 (곱의 레벨)

증명하기 전에 Π-Form으로 각 곱의 우주 레벨을 계산한다. 판독기의 타입, 불 값에서 타입으로
가는 함수로 본 가족 `λz. T(z)`, 다형 항등 함수의 타입 `ΠX:U₀. X → X`가 대상이다.
마지막 것에서는 `arr (.var 0) (.var 0)`가 공역의 인덱스를 올린다는 점을 떠올리고, 두
변수를 각자의 문맥에서 찾아본다. -/

theorem readType_level : Has [] (.pi .bool (T (.var 0))) (.univ 0) := sorry

theorem family_typed : Has [] (.lam (T (.var 0))) (.pi .bool (.univ 0)) := sorry

theorem polyId_level : Has [] (.pi (.univ 0) (arr (.var 0) (.var 0))) (.univ 1) := sorry

end Dep
