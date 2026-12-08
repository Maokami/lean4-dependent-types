import DTBook.Translations.Ch03

/-!
# 3장 · 연습 시트

타입 안전성에 대한 반례 문제와 짧은 증명 문제다. 각 `sorry`를 증명으로 바꾼다. 장의 선언을 쓸 수 있다. `Stuck`, `letIn`, `canonical_bool`, `canonical_arr`,
`progress`, `preservation`, `reachableType`, `safety`, 예 `m`, `flipBit`, `flipLet`, 그리고 공유 보조정리 `HasType.inst`와 `Steps.trans`다.
-/

namespace Simple

/-! ## 연습 3.1 (진행이 실패하는 곳)

정리 3.2는 타입이 있는 닫힌 항을 요구한다. 두 조건을 하나씩 버리면서 반례를 찾아라.

(a) 문맥 `[Bool → Bool]`의 변수 `f : Bool → Bool`에 `true`를 적용한 항은 타입이 있고 막혔다. 여섯 걸음 규칙 가운데 어느 것이 적용되어야 하며, 각 규칙은 무엇을 요구하는가?

(b) 조건이 추상화 `λx. x`인 조건식은 닫혀 있고 막혔다. 이 항에는 타입이 없음을 보여라. 따름정리 3.4와 일치한다. -/

theorem open_counterexample :
    HasType [.arr .bool .bool] (.app (.var 0) (.lit true)) .bool ∧
      Stuck (.app (.var 0) (.lit true)) := sorry

theorem closed_counterexample :
    (¬ ∃ A, HasType [] (.ite (.lam (.var 0)) (.lit true) (.lit false)) A) ∧
      Stuck (.ite (.lam (.var 0)) (.lit true) (.lit false)) := sorry

/-! ## 연습 3.2 (안전하지만 타입이 없는 항)

항은 막히지 않고 실행되면서도 타입이 없을 수 있다. 조건식 `if true then true else flip`은 첫 가지를 고르지만, 규칙 If는 두 가지에 같은 타입을 요구한다. 두 사실을 모두 보여라. 따름정리 3.4가 동치가 아니라 함의인 이유다. -/

theorem safe_but_untyped :
    (¬ ∃ A, HasType [] (.ite (.lit true) (.lit true) flipBit) A) ∧
      Steps (.ite (.lit true) (.lit true) flipBit) (.lit true) := sorry

/-! ## 연습 3.3 (구체 경로에서의 보존)

`flip (flip true)`를 한 줄에 한 걸음씩 손으로 실행하고 모든 중간 항의 타입을 적어라. 그런 다음 아래 세 진술을 증명하라. 시작 항의 타입, 전체 경로, 그리고 첫 걸음 뒤 항의 타입이다. 마지막 것은 새 유도를 만들지 말고 첫 걸음에 `preservation`을 적용해 얻어라. -/

def flipTwice : Tm := .app flipBit (.app flipBit (.lit true))

theorem flipTwice_typed : HasType [] flipTwice .bool := sorry

theorem flipTwice_runs : Steps flipTwice (.lit true) := sorry

theorem flipTwice_middle :
    HasType [] (.app flipBit (.ite (.lit true) (.lit false) (.lit true))) .bool := sorry

/-! ## 연습 3.4 (논리곱과 논리합을 분해하기)

`A ∧ (B ∨ C)`와 규칙 `B → C`에서 `A ∧ C`를 얻는다. 전술을 쓰기 전에 `h`의 각 성분의 타입을 적고, 논리합이 `Or.inl`로 만들어진 경우와 `Or.inr`로 만들어진 경우 두 가지를 그려 보라. 어느 경우에 `f`가 필요 없는가? 이것이 진행 증명의 패턴이다. 짝은 `obtain`으로, 논리합은 `rcases`로 분해한다. -/

theorem collapseOr {A B C : Prop} (h : A ∧ (B ∨ C)) (f : B → C) : A ∧ C := sorry

/-! ## 연습 3.5 (막힘은 진행의 부정이다)

항이 막혔다는 것은 진행의 두 선택지가 모두 성립하지 않는다는 것과 같다. `rcases`와 `obtain`으로 동치를 직접 증명한 다음, `simp` 호출 하나로 증명되는 것도 확인하라. -/

theorem stuck_iff (t : Tm) : Stuck t ↔ ¬ (Value t ∨ ∃ u, Step t u) := sorry

/-! ## 연습 3.6 (계산이 남은 값)

값 호출에서는 몸 `m`에 걸음이 있어도 추상화 `λy. m`은 값이다. `(λx. x) (λy. m)`을 실행하라. 경로는 값인 항에서 끝나는데, 그 항 안에는 아직 계산할 식이 남아 있다. 실행이 계속되어야 하는가? 네 사실을 함께 증명하라. 경로, 결과가 값이라는 것, 그 몸에 걸음이 있다는 것, 그리고 결과 자신에는 걸음이 없다는 것이다. -/

def idLam : Tm := .lam (.var 0)

theorem body_redex_path :
    Steps (.app idLam (.lam m)) (.lam m) ∧ Value (.lam m) ∧ (∃ u, Step m u) ∧
      ∀ u, ¬ Step (.lam m) u := sorry

end Simple
