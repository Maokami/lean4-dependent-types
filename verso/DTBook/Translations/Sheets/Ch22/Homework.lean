import DTBook.Translations.Ch22

/-!
# 1장 · 과제 시트

언어를 확장하는 문제다. 각 `sorry`를 증명으로 바꾼다. 확장은 조건식의 문법에 `not t`를
더하는 것이다. 공유 `Simple.Tm`은 그대로 두고, 새 항과 그 걸음은 여기서 새 귀납 타입과 새
귀납 술어로 선언한다.
-/

namespace Simple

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

/-! ## 과제 1.7 (새 스위치 실행하기)

입력선을 새 문법의 항으로 쓴 것이 `nm`이다. `not (not nm)`의 실행을 손으로 계산한다. 걸음마다
규칙의 이름을 적는다. 걸음은 세 개다. 그런 다음 Lean으로 증명한다. -/

def nm : NTm := NTm.ite (NTm.lit false) (NTm.lit false) (NTm.lit true)

theorem notnot_first :
    NStep (NTm.not (NTm.not nm)) (NTm.not (NTm.not (NTm.lit true))) := sorry

theorem notnot_second :
    NStep (NTm.not (NTm.not (NTm.lit true))) (NTm.not (NTm.lit false)) := sorry

theorem notnot_third : NStep (NTm.not (NTm.lit false)) (NTm.lit true) := sorry

/-! ## 과제 1.8 (리터럴에는 여전히 걸음이 없다)

새 언어의 보조정리 1.2다. 여섯 규칙 어디에도 리터럴이 출발점인 것이 없음을 확인한다. -/

theorem NStep.lit_no_step : ¬ NStep (NTm.lit b) u := sorry

/-! ## 과제 1.9 (새로 생긴 겹침)

규칙 `notArg`는 항 `not true`와 `not false`에서 `notTrue`, `notFalse`와 겹쳐 보인다. `not`의
인자가 리터럴인데 `notArg`는 그 인자가 한 걸음 갈 것을 요구하기 때문이다. 각 겹침을
`NStep.lit_no_step`으로 배제한다. 곧 각 항에서 나가는 걸음은 리터럴 규칙이 주는 것 하나뿐임을
보인다. -/

theorem not_true_only (h : NStep (NTm.not (NTm.lit true)) u) : u = NTm.lit false := sorry

theorem not_false_only (h : NStep (NTm.not (NTm.lit false)) u) : u = NTm.lit true := sorry

/-! ## 과제 1.10 (`not`이 있는 결정성)

새 언어의 정리 1.3이다. 장의 증명을 따른다. 첫 유도에 대한 귀납에서 둘째 도착점을 일반화하고,
모든 경우에 둘째 유도를 역전한다. 새 경우가 셋이다. 각각에서 어떤 겹침이 나타나고 어느
보조정리가 그것을 배제하는지 말한다. -/

theorem nstep_deterministic {t u v : NTm}
    (hu : NStep t u) (hv : NStep t v) : u = v := sorry

/-! ## 과제 1.11 (결정성을 깨는 규칙)

설계자가 이중 부정을 한 걸음에 없애는 규칙 `notNot`을 더한다. 아래 관계 `NStepBad`에는 `NStep`의
모든 규칙과 새 규칙이 있다. 다음 항이 둘인 항을 찾고, 그것으로 `NStepBad`가 결정적이지 않음을
증명한다. 찾은 항의 바깥 `not`에는 어느 두 규칙이 적용되는가? 과제 1.9에서 겹침을 막은 논증은
여기서 왜 통하지 않는가? -/

inductive NStepBad : NTm → NTm → Prop where
  | iteTrue : NStepBad (NTm.ite (NTm.lit true) t e) t
  | iteFalse : NStepBad (NTm.ite (NTm.lit false) t e) e
  | iteCond : NStepBad c c' → NStepBad (NTm.ite c t e) (NTm.ite c' t e)
  | notTrue : NStepBad (NTm.not (NTm.lit true)) (NTm.lit false)
  | notFalse : NStepBad (NTm.not (NTm.lit false)) (NTm.lit true)
  | notArg : NStepBad t t' → NStepBad (NTm.not t) (NTm.not t')
  | notNot : NStepBad (NTm.not (NTm.not t)) t

theorem notNot_not_deterministic :
    ¬ (∀ t u v, NStepBad t u → NStepBad t v → u = v) := sorry

end Simple
