-- English SHA-256: 60387446836af9cdd1550898190e0b629d5d3cd59aded51a6e207394befa9c9b
-- Terminology SHA-256: 0628c1db4b63f33a38b12dfbae1fe7d2e96af522ff2166a68ef400083f9b63e3
import DTBook.Disclosure
import DTBook.Translations.Ch19
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "검사기의 건전성" =>
%%%
tag := "ch20"
file := "chapter-20"
%%%

[19장](chapter-19/index.html)의 검사기는 두 공개 함수로 응답한다. `inferCore`는 타입을 돌려주고 `checkCore`는 자명한 값 `()`만 돌려준다. 안쪽 함수가 계산한 유도는 밖으로 나오는 길에 버려진다. `inferCore`에서 `.ok A`를 받은 사용자의 손에 있는 것은 구문 조각이지 증명이 아니다. 이 응답을 믿을 수 있을까? 또 검사기는 문맥이 적형이라고 가정하지 않고 문맥을 직접 검사한다. 따라서 믿을 만한 성공이라면 문맥이 적형이라는 것도 알려 주어야 한다.

정확한 진술은 *건전성*(soundness)이다. `inferCore d k Γ t = .ok A`이면 $`\Gamma`는 적형이고 $`\Gamma\vdash t:A`이다. `checkCore d k Γ t A = .ok ()`이면 $`\Gamma`는 적형이고, $`A`는 어떤 우주에 놓이며, $`\Gamma\vdash t:A`이다. 두 진술은 모든 깊이 $`d`와 연료 $`k`에 대해 성립한다. 안쪽 함수가 증명이 딸린 응답을 돌려주므로 증명에는 검사기에 대한 귀납법이 필요 없다. 한 번의 실행에서 나온 중간 결과를 살펴보고 그 안에 든 유도를 꺼내면 된다.

역은 성립하지 않으며, 거부가 무엇을 뜻하는지 조심해서 다룬다. 거부되는 입력 네 개에 대해 검사기의 응답을 계산한 뒤, 판단에 관해 무엇이 참인지 따로 묻는다. 어떤 경우에는 전제가 정말로 유도 불가능함을, 예를 들어 문맥이 적형이 아니라거나 두 타입이 합류하지 않음을 증명할 수 있다. 다른 경우에는 거부가 검사기가 계산한 것을 보여 줄 뿐이다. 일반적으로 `mismatch`는, 그리고 `exhausted`는 언제나, 유도 가능성에 관해 아무것도 말하지 않는다.

이 장은 19장의 기준 답안, 곧 19장 해답 절의 코드 위에 세우며, 이 장의 Lean 워크북 시작 파일에도 그 답안이 들어 있다. 직접 작성한 검사기를 대신 다루려면 시작 파일에 있는 19장 해답 코드를 19장 연습문제의 자기 답으로 바꾸면 된다. 그래도 아래 건전성 증명이 적용되려면 `context`, `synth`, `classify`, `checks`가 19장 시작 코드가 정한 타입을 유지하고, `inferCore`와 `checkCore`가 그 시작 코드의 정의 등식을 유지해야 한다. 증명은 이 두 정의를 펼치고 중간 결과의 타입에서 유도를 읽어 내기 때문이다. 거부된 네 입력처럼 계산으로 확인하는 예들은 함수 본문에도 의존하므로, 다른 검사기에서는 답이 달라질 수 있다. 이 장을 마치면 두 건전성 정리와 거부된 네 입력에 관한 사실을 증명할 수 있다.

# 공개 인터페이스의 건전성
%%%
tag := "ch20-s1"
%%%

*정리 20.1 (추론의 건전성).* 모든 $`d`, $`k`, $`\Gamma`, $`t`, $`A`에 대해, `inferCore d k Γ t = .ok A`이면 $`\Gamma`는 적형이고 $`\Gamma\vdash t:A`이다.

*증명.* `inferCore`는 먼저 `context d k Γ`를, 그다음 `synth d k Γ t`를 실행한다. `context`의 결과를 보자. 오류라면 `inferCore`가 그 오류를 돌려주므로 가정과 모순이다. 그렇지 않으면 그것은 값 `wf : PLift (WF Path Γ)`이고, `wf.down`이 $`\Gamma`가 적형이라는 증명이다. 같은 방식으로 `synth`의 결과는 유도가 딸린 타입인 값 `typed : Synth Γ t`이다. 이제 가정은 `typed.val = A`라고 말하므로, `typed`의 성질이 $`\Gamma\vdash t:A`의 유도다. $`\square`

*정리 20.2 (검사의 건전성).* 모든 $`d`, $`k`, $`\Gamma`, $`t`, $`A`에 대해, `checkCore d k Γ t A = .ok ()`이면 $`\Gamma`는 적형이고, 어떤 $`i`에 대해 $`\Gamma\vdash A:\mathsf{U}_i`이며, $`\Gamma\vdash t:A`이다.

증명은 `context`, `classify`, `checks`의 세 중간 결과에 대한 같은 경우 분석이다. 레벨 $`i`는 `classify`가 계산한 것이다.

*따름정리 20.3.* `checkCore d k Γ t A = .ok ()`이면 $`\Gamma\vdash t:A`이다.

증명은 연습문제 20.1, 20.2, 20.7이다. 두 정리가 모든 깊이와 연료에서 성립하는 것은 증명의 어느 단계도 이들에 의존하지 않기 때문이다. 유도를 정당화하는 귀납은 안쪽 함수의 타입에 숨어 있고, Lean은 그 정의를 받아들일 때 이미 검사했다.

# 거부 읽기
%%%
tag := "ch20-s2"
%%%

검사기가 거부하는 입력 네 개를 살펴본다. 각각 응답을 계산하고, 판단에 관해 증명할 수 있는 것을 따로 적는다.

*적형이 아닌 문맥.* `inferCore 16 2 [.var 0] (.univ 0)`은 `mismatch`이다. 문맥 검사는 유일한 가정 $`\#0`을 빈 문맥에서 검사하는데, 거기서 인덱스 $`0`은 범위를 벗어난다. 이 거부는 정당하다. 문맥은 적형이 아니다. 증명에는 보조정리 하나가 필요하다.

*보조정리 20.4.* 어떤 $`A`에 대해서도 $`[\,]\vdash\#0:A`의 유도는 없다.

*증명.* 문맥과 주어를 별도의 등식 $`\Gamma=[\,]`와 $`t=\#0`으로 두고 유도에 대한 귀납법으로 증명한다. `var`의 경우 전제 `lookup [] 0 = some A`가 거짓이다. `conv`의 경우 전제의 문맥과 주어가 같으므로 귀납가정을 쓴다. 나머지 경우에는 주어가 변수가 아니다. $`\square`

귀납법이 필요한 까닭은 `conv` 경우에 있다. 유도는 규칙 `var`에 닿기 전에 변환을 몇 번이든 거칠 수 있다.

```lean
namespace Core

private theorem emptyVarUntyped (h : Has Path Γ t A) (empty : Γ = []) (eq : t = .var 0) : False := by
  induction h with
  | var look => cases eq; cases empty; cases look
  | conv _ _ ih => exact ih empty eq
  | _ => cases eq
```

*바인더 아래의 대입.* 가장 오래된 가정부터 $`f:\Pi A{:}\mathsf{U}_0.\,\Pi z{:}\mathsf{U}_0.\,A`와 $`X:\mathsf{U}_0`이 있는 문맥을 생각하자. $`X`가 머리에 있으므로 $`X`는 $`\#0`, $`f`는 $`\#1`이고, 적용 $`f\,X`는 $`\#1\,\#0`이다.

```lean
def familyCtx : List E := [.univ 0, .pi (.univ 0) (.pi (.univ 0) (.var 1))]
def familyUse := E.app (.var 1) (.var 0)
```

$`f\,X`의 타입은 $`\Pi z{:}\mathsf{U}_0.\,X`이다. $`z`의 바인더 아래에서 변수 $`X`는 $`\#1`이므로 기대하는 답은 $`\Pi\,\mathsf{U}_0.\,\#1`이다. 타입 $`\Pi\,\mathsf{U}_0.\,\#0`은 $`\Pi z{:}\mathsf{U}_0.\,z`, 곧 다른 함수의 타입이다. 바인더가 인자를 포획한 것이다. 연습문제 20.4에서 두 타입에 대한 검사기의 응답을 계산하고, 연습문제 16.5의 대입과 비교한다.

*자기 소속.* `checkCore 16 2 [] (.univ 0) (.univ 0)`은 `mismatch`이다. $`\mathsf{U}_0`의 합성 결과는 $`\mathsf{U}_1`이고 두 우주가 다르기 때문이다. 이 거부도 정당하다. 정리 18.7은 어떤 문맥에서도 $`\mathsf{U}_0:\mathsf{U}_0`의 유도가 없음을 증명한다.

*실패한 변환.* `checkCore 16 2 [.name 0] (.var 0) (.univ 1)`은 `mismatch`이다. 변수의 타입은 $`c_0`이고, 그 유일한 걸음은 $`\mathsf{U}_0`으로 가며, $`\mathsf{U}_0`은 더 축약되지 않는다. 우주 $`\mathsf{U}_1`은 전혀 축약되지 않는다. 따라서 두 타입에는 공통 도착점이 없으며, 연습문제 20.5에서 두 타입이 합류하지 않음을 증명한다. 이것은 검사기가 시도한 변환이 불가능하다는 것을 보여 준다. 그러나 그것만으로 $`[c_0]\vdash\#0:\mathsf{U}_1`이 유도 불가능함이 증명되지는 않는다. 그러려면 보조정리 18.6처럼 모든 유도를 분석해야 한다.

*이 장의 범위.* §20.1의 정리들은 한 방향으로만 간다. 모든 깊이와 연료에서 성공은 유도를 함의한다. 제한된 타입 비교나 합성 모드의 추상화 때문에 생긴 `mismatch`는 그 항에 타입이 없다는 뜻이 아니다(예 19.2). `exhausted` 응답은 예산이 너무 작았다는 것만 말한다. 이 검사기를 완전한 구성의 계산이나 일반 변환의 판정 절차로 확장하지 않는다.

# 연습문제
%%%
tag := "ch20-s3"
number := false
%%%

연습문제는 아래 Lean 편집기에서 풀거나 이 장의 코드를 로컬에 복사해 푼다. `sorry`마다 완성할 증명이 하나씩 있다.

*20.1.* 정리 20.1을 증명하라.

```lean -keep
theorem inferSound (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := by
  sorry
```

:::disclosure
힌트

`cases hw : context d k Γ`와 `cases ht : synth d k Γ t`로 중간 결과에 이름을 붙인다. 오류 가지에서는 그 결과로 `inferCore`를 펼치면 가정이 불가능한 등식이 된다. `simp [inferCore, hw, Bind.bind, Except.bind] at h`가 이 일을 한다.
:::

:::disclosure
힌트 2

둘째 성공 값의 성질은 그 값이 담은 바로 그 타입에 대한 유도다. 두 결과로 가정을 다시 쓰고 성공 등식을 분해하면 그 타입이 목표의 $`A`와 같아진다.
:::

*20.2.* 정리 20.2를 증명하라.

```lean -keep
theorem checkSound (h : checkCore d k Γ t A = .ok ()) :
    WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := by
  sorry
```

:::disclosure
힌트

중간 결과가 셋이다. 존재 명제의 증인은 `classify`가 돌려준 레벨이다.
:::

*20.3.* 문맥 $`[\#0]`이 적형이 아님을 보여라.

```lean -keep
theorem badContext : ¬ WF Path [.var 0] := by
  sorry
```

:::disclosure
힌트

가정한 적형성 증명의 마지막 규칙을 역전한다. 그 전제는 $`[\,]\vdash\#0:\mathsf{U}_i`의 유도이며, 보조정리 20.4가 이를 반박한다. 그 보조정리에는 왜 `conv` 경우가 필요한가?
:::

*20.4.* 먼저 §20.2의 문맥과 상관없이, 자유 변수 $`\#2`를 바인더 아래로 대입하면 몸에 $`\#2`가 남지 않음을 보여라. 그다음 `familyCtx`에서 $`f\,X`에 대한 검사기의 응답을 계산하라. 추론의 응답과, $`\Pi\,\mathsf{U}_0.\,\#0`에 대한 검사의 응답이다.

```lean -keep
theorem wrongSubstitution : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠
    .pi (.univ 0) (.var 2) := by
  sorry

theorem freeResult : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := by
  sorry

theorem rejectCapture : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) =
    .error .mismatch := by
  sorry
```

:::disclosure
힌트

연습문제 16.5에서 몸이 $`\#3`임을 계산했다. 구문 트리의 부등식은 결정 가능하다. 검사기의 두 응답은 `rfl`로 계산된다.
:::

*20.5.* $`c_0`과 $`\mathsf{U}_1`이 합류하지 않음을 보여라.

```lean -keep
theorem badConversion : ¬ Join Path (.name 0) (.univ 1) := by
  sorry
```

:::disclosure
힌트

먼저 공통 도착점을 고정한다. 오른쪽은 움직일 수 없는 우주다(`univNormal`). 그러면 $`c_0`에서 나간 경로가 $`\mathsf{U}_1`에 닿아야 한다. 그 첫 걸음은 δ뿐이어서 $`\mathsf{U}_0`으로 가는데, 그 식도 움직일 수 없다.
:::

*20.6.* §20.2의 나머지 세 거부를 계산하라.

```lean -keep
theorem rejectContext : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := by
  sorry

theorem rejectUniverse : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := by
  sorry

theorem rejectConversion : checkCore 16 2 [.name 0] (.var 0) (.univ 1) =
    .error .mismatch := by
  sorry
```

:::disclosure
힌트

셋 모두 `rfl`로 계산된다. 실행하기 전에 검사기의 어느 부분이 각 `mismatch`를 내는지 말해 보라.
:::

*20.7.* `checkSound`의 결론은 세 부분으로 되어 있다. 문맥의 적형성과 기대 타입의 분류를 지나면 무엇이 남는가? 따름정리 20.3을 증명하라.

```lean -keep
theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A := by
  sorry
```

:::disclosure
힌트

`checkSound h`의 마지막 성분을 꺼낸다.
:::

# 해답과 더 읽을거리
%%%
tag := "ch20-s4"
number := false
%%%

*20.1.* `context`의 값은 타입이 `PLift (WF Path Γ)`이다. 그 필드 `down`과 `synth` 성공 값의 성질을 짝지으면 `inferSound`의 결론이 된다. 오류 가지에서는 성공 응답이 나올 수 없으므로 증거를 만들 필요가 없다.

```lean
theorem inferSound (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := by
  cases hw : context d k Γ with
  | error e => simp [inferCore, hw, Bind.bind, Except.bind] at h
  | ok wf =>
    cases ht : synth d k Γ t with
    | error e => simp [inferCore, hw, ht, Bind.bind, Except.bind] at h
    | ok typed =>
      change (do let _ ← context d k Γ; let a ← synth d k Γ t; pure a.val) = _ at h
      rw [hw] at h
      change (do let a ← synth d k Γ t; pure a.val) = _ at h
      rw [ht] at h
      cases h
      exact ⟨wf.down, typed.property⟩
```

*20.2.* 가운데 증인은 `classify`가 계산한 레벨이다.

```lean
theorem checkSound (h : checkCore d k Γ t A = .ok ()) :
    WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := by
  cases hw : context d k Γ with
  | error e => simp [checkCore, hw, Bind.bind, Except.bind] at h
  | ok wf =>
    cases hc : classify d k Γ A with
    | error e => simp [checkCore, hw, hc, Bind.bind, Except.bind] at h
    | ok sort =>
      cases ht : checks d k Γ t A with
      | error e => simp [checkCore, hw, hc, ht, Bind.bind, Except.bind] at h
      | ok typed => exact ⟨wf.down, ⟨_,sort.property⟩, typed.down⟩
```

*20.3.* 비어 있지 않은 문맥의 적형성을 결론으로 내는 규칙은 `cons`뿐이다. 그 둘째 전제를 보조정리 20.4가 반박한다. $`[\,]\vdash\#0:\mathsf{U}_i`의 유도가 변환으로 끝날 수 있으므로 보조정리는 `conv`를 다룬다.

```lean
theorem badContext : ¬ WF Path [.var 0] := by
  intro h
  cases h with
  | cons _ ht => exact emptyVarUntyped ht rfl rfl
```

*20.4.* 대입 결과는 $`\#2`가 아니라 $`\#3`이다. `familyUse`에서 $`f`의 타입은 닫힌 식이고, 인자 $`X=\#0`은 공역의 안쪽 곱 아래로 보내진다. `lift`가 이를 하나 올리므로 $`\#1`이 남는다. $`\Pi\,\mathsf{U}_0.\,\#0`에 대한 검사는 서로 다른 두 머리를 비교하게 되어 실패한다.

```lean
theorem wrongSubstitution : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠
    .pi (.univ 0) (.var 2) := by decide

theorem freeResult : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := rfl

theorem rejectCapture : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) =
    .error .mismatch := rfl
```

*20.5.* 오른쪽 경로는 비어 있으므로 공통 도착점은 $`\mathsf{U}_1`이다. $`c_0\neq\mathsf{U}_1`이므로 $`c_0`에서 나간 왼쪽 경로는 비어 있지 않다. 그 첫 걸음은 δ이고, 나머지는 $`\mathsf{U}_0`에서 $`\mathsf{U}_1`로 가는 경로인데 보조정리 18.1이 이를 반박한다. 연료 부족으로는 이런 불가능성 논증을 얻을 수 없다.

```lean
theorem badConversion : ¬ Join Path (.name 0) (.univ 1) := by
  rintro ⟨w,l,r⟩
  cases univNormal r
  cases l with
  | cons s rest =>
    cases s
    have impossible := univNormal rest
    cases impossible
```

*20.6.* 첫째 `mismatch`는 `context`에서, 둘째는 $`\mathsf{U}_1`과 $`\mathsf{U}_0`에 대한 `compareHeads`에서, 셋째는 $`c_0`과 $`\mathsf{U}_1`에 대한 `compareHeads`에서 나온다.

```lean
theorem rejectContext : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rfl

theorem rejectUniverse : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := rfl

theorem rejectConversion : checkCore 16 2 [.name 0] (.var 0) (.univ 1) =
    .error .mismatch := rfl
```

*20.7.* 첫 성분은 문맥의 적형성이다. 둘째는 기대 타입을 담는 우주가 있다는 존재 증명이다. 마지막 성분이 $`\Gamma\vdash t:A`의 유도다. 오류 응답으로는 가정 `h`를 만들 수조차 없다.

```lean
theorem checkedTyping (h : checkCore d k Γ t A = .ok ()) : Has Path Γ t A :=
  (checkSound h).2.2
```

*이 장의 공개 진술.*

```lean
example : familyCtx = [.univ 0, .pi (.univ 0) (.pi (.univ 0) (.var 1))] := rfl
example : familyUse = E.app (.var 1) (.var 0) := rfl
example : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rejectContext
example : instantiate (.pi (.univ 0) (.var 1)) (.var 2) ≠ .pi (.univ 0) (.var 2) := wrongSubstitution
example : inferCore 24 2 familyCtx familyUse = .ok (.pi (.univ 0) (.var 1)) := freeResult
example : checkCore 16 2 [] (.univ 0) (.univ 0) = .error .mismatch := rejectUniverse
example : checkCore 16 2 [.name 0] (.var 0) (.univ 1) = .error .mismatch := rejectConversion
example (h : inferCore d k Γ t = .ok A) : WF Path Γ ∧ Has Path Γ t A := inferSound h
example (h : checkCore d k Γ t A = .ok ()) : WF Path Γ ∧ (∃ i, Has Path Γ A (.univ i)) ∧ Has Path Γ t A := checkSound h
example : ¬ WF Path [.var 0] := badContext
example : ¬ Has Path [] (.univ 0) (.univ 0) := noSelf 0
example : ¬ Join Path (.name 0) (.univ 1) := badConversion
example : checkCore 24 2 familyCtx familyUse (.pi (.univ 0) (.var 0)) = .error .mismatch := rejectCapture

end Core
```

*더 읽을거리 · 완전성.* 정리 20.1의 역은 유도 가능한 모든 판단을 어떤 깊이와 연료에서 검사기가 찾아낸다는 주장이다. 19장의 검사기에서는 적어도 두 가지 이유로 성립하지 않는다. 추상화는 합성할 수 없고, `compareHeads`는 머리만 비교한다. 의존 타입 이론의 완전한 검사기에는 변환의 완전한 판정 절차가 필요하며, 이는 정규화에 기댄다. 이것은 타입 이론의 메타이론이 다루는 주제다. Mimram은 §8.1.11에서 자기 체계의 허용 규칙을 나열한다.

*더 읽을거리 · 정의가 있는 규칙.* Nederpelt와 Geuvers는 §9.8에서 정의가 있는 체계 $`\lambda D_0`의 전체 규칙 집합을 제시하고 §9.9에서 이를 자세히 살핀다. 정의 16.5와 비교하면 우리 코어 언어가 무엇을 얼마나 빼놓았는지 알 수 있다.

# 출처와 형식화
%%%
tag := "ch20-s5"
number := false
%%%

Samuel Mimram, _Program = Proof_, 2026-12-03 편집본. 의존 타입 이론의 판단은 §8.1.5(374쪽), 문맥 규칙은 §8.1.6(375쪽), Π 타입의 규칙은 §8.1.10(377쪽), 허용 규칙은 §8.1.11(379쪽). [§8.1.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) · [§8.1.6](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375) · [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) · [§8.1.11](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=379)

Rob Nederpelt·Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014). 변환 규칙은 §9.7(202쪽), $`\lambda D_0`의 유도 규칙은 §9.8(203쪽), 그 규칙들을 자세히 살피는 내용은 §9.9(204쪽). [도서 DOI](https://doi.org/10.1017/CBO9781139567725) · [출판사 목차](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *정리 20.1–20.2와 따름정리 20.3.* 자체 진술. Lean으로 검사됨 (`inferSound`, `checkSound`, `checkedTyping`).
* *보조정리 20.4.* 자체 진술. Lean으로 검사됨 (비공개 보조정리 `emptyVarUntyped`).
* *§20.2의 거부된 입력.* Lean으로 검사됨 (`badContext`, `wrongSubstitution`, `freeResult`, `rejectCapture`, `badConversion`, `rejectContext`, `rejectUniverse`, `rejectConversion`. 자기 소속에 관한 진술은 18장의 `noSelf`).
