import DTBook.Diagrams.Style

namespace DTBook.Diagrams

private def ch01CircuitStep (scope : String) (ko : Bool) : String :=
  let title := if ko then "조건문 AST의 결정적 한 걸음 계산과 비결정적 분기" else "Deterministic step trace on a conditional AST versus a faulty branch rule"
  let desc := if ko then
    "중첩된 스위치 식 if m then false else true는 If-Cond와 If-False를 거쳐 유일한 다음 항으로 진행하지만, If-Then 지름길 규칙을 추가하면 한 항이 두 갈래로 갈라져 step과 어긋난다."
    else "The nested switch if m then false else true advances uniquely via If-Cond and If-False, whereas adding the shortcut rule If-Then forks one term into two distinct reducts."
  diagram scope 316 title desc (
    panelCard 4 4 672 186 1 (if ko then "신호 스위치 m = if false then false else true의 결정적 작은 걸음"
      else "Deterministic small-step path for switch m = if false then false else true") ++
    stateBox 122 92 204 54 "focus" ++
    textAt 122 80 "if m then false" "code key focus" ++
    textAt 122 102 "else true" "code focus" ++
    labeledArrow scope 224 274 92 72 "If-Cond" "focus" ++
    stateBox 368 92 188 54 "soft" ++
    textAt 368 80 "if true then false" "code key" ++
    textAt 368 102 "else true" "code" ++
    labeledArrow scope 462 522 92 72 "If-True" "accent" ++
    stateBox 592 92 132 54 "positive" ++
    textAt 592 82 "false" "code key good" ++
    textAt 592 103 (if ko then "최종 값 (step = none)" else "value (step = none)") "note" ++
    textAt 340 156 (if ko then "보조정리 1.3 · 정리 1.4: step t = some u ⟺ Step t u (각 단계에서 활성 초점이 유일함)"
      else "Lemma 1.3 · Theorem 1.4: step t = some u ⟺ Step t u (unique active redex at every step)") "good" ++
    panelCard 4 200 672 112 2 (if ko then "반례: 조건보다 먼저 참 가지를 줄이는 If-Then을 추가하면 결정성이 깨진다"
      else "Counterexample: adding If-Then reduces the branch early and breaks determinism") true ++
    verdict 186 270 296 true (if ko then "If-Cond만 허용: 유일한 다음 항" else "If-Cond only: unique next reduct") false ++
    verdict 500 270 296 false (if ko then "If-Then 추가: 한 항에서 두 갈래 분기" else "With If-Then: one term forks two ways") false)

private def ch02DebruijnSubst (scope : String) (ko : Bool) : String :=
  let title := if ko then "de Bruijn 바인더 망원경과 포획 회피 lift σ 대입" else "De Bruijn binder depth and capture-avoiding substitution via lift σ"
  let desc := if ko then
    "(λ. λ. #1) (#0)에서 바깥 인자 자유 변수 #0이 안쪽 바인더 λ 아래로 들어갈 때 lift(single #0)가 인덱스를 #1로 밀어 올려 변수 포획을 막는다."
    else "When reducing (λ. λ. #1) (#0), passing under the inner λ shifts the outer free variable #0 to #1 via lift(single #0), preventing variable capture."
  diagram scope 324 title desc (
    panelCard 4 4 672 194 1 (if ko then "안쪽 바인더 λ를 통과할 때 lift σ는 새 바인더 #0을 보존하고 바깥 자유 변수를 +1 이동한다"
      else "Crossing an inner λ: lift σ keeps local #0 bound and shifts outer free variables by +1") ++
    stateBox 126 98 206 60 "focus" ++
    textAt 126 85 "(λx. λy. x) z" "code focus" ++
    textAt 126 109 "≡ (λ. λ. #1) (#0)" "code key" ++
    labeledArrow scope 229 295 98 76 "β · sub(single #0)" "focus" ++
    stateBox 400 98 210 60 "soft" ++
    textAt 400 85 "λ. sub(lift σ) #1" "code key" ++
    textAt 400 109 "(lift σ)(1) = ren(+1)(#0)" "code" ++
    labeledArrow scope 505 553 98 76 "ren(+1)" "accent" ++
    stateBox 608 98 110 60 "positive" ++
    textAt 608 86 "λ. #1" "code key good" ++
    textAt 608 109 "≡ λy. z" "code good" ++
    textAt 340 164 (if ko then "바인더 깊이 1 안쪽에서 #0은 안쪽 매개변수 y, #1은 바깥 자유 변수 z를 정확히 가리킨다"
      else "Inside depth 1, #0 still names inner parameter y while #1 points outward to free z") "good" ++
    panelCard 4 208 672 112 2 (if ko then "이름 이동(ren Nat.succ)을 생략했을 때 벌어지는 변수 포획"
      else "Variable capture if lift omitted the shift ren Nat.succ") true ++
    verdict 186 278 302 true "lift σ: (λ. λ. #1) #0 → λ. #1 (λy. z)" ++
    verdict 502 278 302 false "no shift: (λ. λ. #1) #0 ↦ λ. #0 (λy. y)")

private def ch03SafetyChain (scope : String) (ko : Bool) : String :=
  let title := if ko then "진행·보존이 만드는 실행 안전성 사슬과 논리 관계식 종료 증명" else "Progress and Preservation along execution, plus logical-relation termination"
  let desc := if ko then
    "정타입 닫힌 항 t₀는 각 단계에서 값(종료)이거나 다음 항 tᵢ₊₁로 진행하며(Progress), 같은 타입 A를 유지하므로(Preservation) 막힌 상태 Stuck에 절대 도달하지 않는다."
    else "A closed well-typed term t₀ either is a value or steps by Progress, and keeps type A by Preservation, ruling out Stuck states; Good_A additionally bounds execution to halt."
  diagram scope 322 title desc (
    panelCard 4 4 672 192 1 (if ko then "정리 3.2(진행) + 정리 3.4(보존) ⟹ 따름정리 3.5(타입 안전성 ¬Stuck)"
      else "Theorem 3.2 (Progress) + Theorem 3.4 (Preservation) ⟹ Corollary 3.5 (Type Safety ¬Stuck)") ++
    stateBox 116 96 176 58 "focus" ++
    textAt 116 84 "⊢ t₀ : A" "code key focus" ++
    textAt 116 108 (if ko then "값 또는 한 걸음" else "Value ∨ ∃ t₁, Step") "note" ++
    labeledArrow scope 204 268 96 75 "Step + Pres." "accent" ++
    stateBox 356 96 176 58 "soft" ++
    textAt 356 84 "⊢ t₁ : A" "code key" ++
    textAt 356 108 "HasType.inst" "code" ++
    labeledArrow scope 444 508 96 75 "Steps*" "accent" ++
    stateBox 590 96 144 58 "positive" ++
    textAt 590 84 "⊢ v : A" "code key good" ++
    textAt 590 108 "Value v (Halts)" "code good" ++
    textAt 340 162 (if ko then "정리 3.9(종료): 구조 귀납만으로 안 되는 함수 적용을 논리 관계식 Good_A로 강화해 Halts t₀까지 증명"
      else "Theorem 3.9 (Normalization): logical relation Good_A strengthens induction across application to prove Halts t₀") "good" ++
    panelCard 4 206 672 112 2 (if ko then "단순 타입의 보장 범위와 1부의 표현력 한계"
      else "What simple types guarantee—and the expressiveness wall of Part 1") true ++
    verdict 186 276 300 true (if ko then "실행 안전성 + 종료: Stuck (true false) 원천 배제" else "Safety + Halts: Stuck (true false) impossible") false ++
    verdict 502 276 300 false (if ko then "한계: if b then true else flip에 단일 단순 타입 불가" else "Limit: no single simple type for if b then true else flip") false)

def renderPart1 (name : String) (ko : Bool) (scope : String) : Option String :=
  match name with
  | "ch01-circuit-step" => some (ch01CircuitStep scope ko)
  | "ch02-debruijn-subst" => some (ch02DebruijnSubst scope ko)
  | "ch03-safety-chain" => some (ch03SafetyChain scope ko)
  | _ => none

end DTBook.Diagrams
