import DTBook.Translations.Ch03

/-!
# 3장 · 과제 시트

언어와 이 장의 증명을 확장하는 문제다. 각 `sorry`를 정의나 증명으로 바꾼다.
-/

namespace Simple

/-! ## 과제 3.7 (순차 지역 이름)

선언 `let x = a, y = b in t`는 이름 두 개를 차례로 묶는다. 범위를 정하라. `b`는 `x`를 언급할 수 있고, 몸 `t`는 `x`와 `y`를 모두 언급할 수 있다. de Bruijn 인덱스로는 `t`가 문맥 `B :: A :: Γ`에 있고 `y`가 `#0`, `x`가 `#1`이다. 이것을 `letIn` 두 개의 약기로 정의하고, 이 범위가 주는 타입 규칙을 증명하라. -/

def letSeq (a b t : Tm) : Tm := sorry

theorem letSeq_typed (ha : HasType Γ a A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) : HasType Γ (letSeq a b t) C := sorry

/-! ## 과제 3.8 (순차 `let`의 첫 걸음)

`a`가 값 `v`이면 `let x = v, y = b in t`의 첫 걸음은 β다. 이 걸음이 만드는 항을 적어라. 치환 `[v/x]`는 `b`에는 그대로 들어가고 `t`에는 `y`의 바인더 아래에서 들어간다. 그래서 `t`가 만나는 것은 `single v`가 아니라 `lift (single v)`다. β가 정확히 이 항을 준다는 것을 증명하라. -/

theorem letSeq_step (hv : Value v) :
    Step (letSeq v b t) (letIn (inst b v) (sub (lift (single v)) t)) := sorry

/-! ## 과제 3.9 (치환 두 번에 의한 보존)

첫 걸음 뒤의 항은 정리 2.3을 두 번 써서 타입을 매긴다. `b`에는 한 변수 치환 `inst`를, `t`에는 올린 치환 `lift (single v)`를 쓴다. 후자는 문맥 `B :: A :: Γ`를 `B :: Γ`로 보낸다. 걸음 뒤의 항이 타입 `C`를 유지함을 증명하라. 두 번째 치환에는 `SubOK.lift`와 함께 `HasType.subst`를 써라. `SubOK Γ (single v) (A :: Γ)`는 `HasType.inst`의 증명에 나오는 것과 같은 사실이다. -/

theorem letSeq_preserves (hv : HasType Γ v A) (hb : HasType (A :: Γ) b B)
    (ht : HasType (B :: A :: Γ) t C) :
    HasType Γ (letIn (inst b v) (sub (lift (single v)) t)) C := sorry

/-! ## 과제 3.10 (임의의 몸에 대한 β 보존)

보존의 경우 β에서 몸 `b`는 임의의 항이다. `preservation`을 부르지 말고 이 경우를 따로 증명하라. 적용의 타입 유도를 역전하고, 이어서 추상화의 타입 유도를 역전한 다음 정리 2.3을 써라. 몸이 `#0`인 경우만 다루는 증명은 왜 실제 작업을 가리는가? -/

theorem beta_preserves (h : HasType Γ (.app (.lam b) v) B) :
    HasType Γ (inst b v) B := sorry

/-! ## 과제 3.11 (선택) (심화: “멈춘다”만으로는 부족한 이유)

“멈춘다”를 성질로 삼아 타입 유도에 대한 귀납으로 약한 정규화를 증명하려는 시도는 App에서 실패한다. 이 실패는 실제다. 1부의 타입 없는 구문에는 함수가 값이고 인자도 값인데 멈추지 않는 항이 있다. `omegaTm`을 `(λx. x x) (λx. x x)`라 하자. 이 항이 자기 자신으로만 걸음을 가고 멈추지 않음을 보여라. 힌트: 3.6절처럼 `Steps omegaTm u`에서 바로 귀납하지 말라. 출발점을 변수 `a`로 두고 가정 `a = omegaTm`을 단 `Steps a w`에 대한 진술을 증명하라. 정리 3.9를 이 항에 적용할 수 없는 이유는 무엇인가? -/

def omegaTm : Tm :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

theorem omega_step : Step omegaTm omegaTm := sorry

theorem omega_only_step (h : Step omegaTm u) : u = omegaTm := sorry

theorem omega_diverges : ¬ Halts omegaTm := sorry

/-! ## 과제 3.12 (선택) (심화: 좋은 항)

3.8절의 논리 관계로 계산해 보자. `flip`이 `Bool → Bool`에서 좋음을 보여라. `flip`은 값이므로 멈추고, `Bool`에서 좋은 값마다 좋은 항으로 보낸다. 열린 항 `#0`은 `Bool`에서 좋지 않음을 보여라. 각 증명은 정의의 어느 절을 쓰는가? 첫째 증명에서는 왜 인자가 도달하는 리터럴에 대해 경우를 나눠야 하는가? -/

theorem good_flip : Good (.arr .bool .bool) flipBit := sorry

theorem not_good_var : ¬ Good .bool (.var 0) := sorry

end Simple
