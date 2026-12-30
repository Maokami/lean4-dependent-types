import DTBook.Diagrams.Style

namespace DTBook.Diagrams

private def ch08BidirStepper (scope : String) (ko : Bool) : String :=
  let steps := if ko then [
    ("1. 주석 합성 ⇒",
     "<strong>infer [] (read : Πb:Bool. T(b))</strong><br/>1) 목표 타입 확인: checkUniverse [] (Πb:Bool. T(b)) ⟹ ok 0<br/>2) 본문 하향 확인: check [Bool] (if #0 return z.T(z) then true else flip) T(#0) ⟹ ok<br/>결과: <strong>ok (Πb:Bool. T(b))</strong>"),
    ("2. 첫 적용 & whnf",
     "<strong>infer [] ((read : Πb:Bool. T(b)) false)</strong><br/>1) 함수 합성 ⇒ Πb:Bool. T(b), whnf로 머리 생성자 Π 확인<br/>2) 인자 하향 확인: check [] false Bool ⟹ ok<br/>3) 공역 대입: inst T(#0) false = T(false)<br/>결과: <strong>ok (if false then Bool else (Bool → Bool))</strong>"),
    ("3. 둘째 적용 & 변환",
     "<strong>infer [] ((read : Πb:Bool. T(b)) false true)</strong><br/>1) 앞 단계 출력 T(false)에 whnf(연료 k)를 적용 ⟹ <strong>Bool → Bool</strong> (Π 노출!)<br/>2) 둘째 인자 확인: check [] true Bool ⟹ compare fuel Bool Bool = ok (.refl Bool)<br/>결과: <strong>ok Bool</strong>"),
    ("4. 무주석/연료 한계",
     "<strong>경계 사례 비교</strong><br/>• <code>infer [] read</code> ⟹ <strong>mismatch</strong> (주석 없는 λ는 도메인 타입을 추측하지 않음)<br/>• <code>infer (fuel := 0) [] ((read : …) false true)</code> ⟹ <strong>exhausted</strong> (whnf 연료 부족 ≠ 타입 오류)")
  ] else [
    ("1. Annotation ⇒",
     "<strong>infer [] (read : Πb:Bool. T(b))</strong><br/>1) Validate target type: checkUniverse [] (Πb:Bool. T(b)) ⟹ ok 0<br/>2) Push expected type into λ: check [Bool] (if #0 return z.T(z) then true else flip) T(#0) ⟹ ok<br/>Result: <strong>ok (Πb:Bool. T(b))</strong>"),
    ("2. 1st App & inst",
     "<strong>infer [] ((read : Πb:Bool. T(b)) false)</strong><br/>1) Synthesize function ⇒ Πb:Bool. T(b); whnf exposes head Π<br/>2) Check argument downward: check [] false Bool ⟹ ok<br/>3) Instantiate codomain: inst T(#0) false = T(false)<br/>Result: <strong>ok (if false then Bool else (Bool → Bool))</strong>"),
    ("3. 2nd App & whnf",
     "<strong>infer [] ((read : Πb:Bool. T(b)) false true)</strong><br/>1) Run whnf(fuel) on synthesized T(false) ⟹ exposes <strong>Bool → Bool</strong> (head Π!)<br/>2) Check second argument: check [] true Bool ⟹ compare fuel Bool Bool = ok (.refl Bool)<br/>Result: <strong>ok Bool</strong>"),
    ("4. Bare λ vs Fuel 0",
     "<strong>Boundary outcomes</strong><br/>• <code>infer [] read</code> ⟹ <strong>mismatch</strong> (unannotated λ never guesses a domain)<br/>• <code>infer (fuel := 0) [] ((read : …) false true)</code> ⟹ <strong>exhausted</strong> (out of fuel ≠ type error)")
  ]
  let legend := if ko then "단계별 추적기 · (read : Πb:Bool. T(b)) false true의 양방향 타입 검사"
    else "Interactive trace · Bidirectional checking of (read : Πb:Bool. T(b)) false true"
  traceChoices (scope ++ "-step") legend steps

private def ch08BidirTrace (scope : String) (ko : Bool) : String :=
  let title := if ko then "양방향 타입 합성(⇒)과 타입 확인(⇐), whnf 및 인증서 기반 compare" else "Bidirectional synthesis (⇒) and checking (⇐) mediated by whnf and certificate compare"
  let desc := if ko then
    "합성 모드는 변수·주석·제거 형태에서 타입을 위로 끌어올리고 whnf로 머리 생성자를 드러내며, 확인 모드는 기대 타입을 도입 형태(λ, pair, refl) 안으로 밀어 넣고 전환 지점에서만 compare로 인증서를 만든다."
    else "Synthesis pulls types upward from variables, annotations, and eliminations (using whnf to expose head constructors); checking pushes expected types downward into introductions and calls compare at mode switches."
  diagram scope 232 title desc (
    panelCard 4 4 672 224 1 (if ko then "양방향 정보 흐름: 도입 형태는 아래로 확인(⇐), 제거 형태는 위로 합성(⇒)"
      else "Bidirectional flow: check introductions downward (⇐), synthesize eliminations upward (⇒)") ++
    stateBox 128 96 200 64 "focus" ++
    textAt 128 80 (if ko then "합성 모드  Γ ⊢ t ⇒ A" else "Synthesis  Γ ⊢ t ⇒ A") "code key focus" ++
    textAt 128 102 "var, (t : A), app, fst, snd" "code" ++
    textAt 128 119 "ite, transport, natrec" "code" ++
    labeledArrow scope 228 318 82 48 "whnf+compare" "accent" ++
    curvedArrow scope "M318 112 H228" "focus" ++
    textAt 273 128 (if ko then "주석 (t : A)" else "ann (t : A)") "note" ++
    stateBox 418 96 200 64 "positive" ++
    textAt 418 80 (if ko then "확인 모드  Γ ⊢ t ⇐ B" else "Checking  Γ ⊢ t ⇐ B") "code key good" ++
    textAt 418 102 "λx. body  ⇐  Π(x:A), B" "code" ++
    textAt 418 119 "⟨a, b⟩ ⇐ Σ  |  refl ⇐ Id" "code" ++
    curvedArrow scope "M518 96 H552" "accent" ++
    stateBox 612 96 112 78 "soft" ++
    textAt 612 72 "Result α" "code key" ++
    textAt 612 94 "✓ ok v" "code good" ++
    textAt 612 111 "✗ mismatch" "code bad" ++
    textAt 612 128 "⏳ exhausted" "code warn" ++
    textAt 340 186 (if ko then "전환 규칙 Check-Synth: 합성된 A와 기대 타입 B를 연료 제한 compare로 비교하여 Certificate 생성"
      else "Mode switch Check-Synth: compare fuel A B produces an explicit Certificate witnessing A ≡ B") "good") ++
  ch08BidirStepper scope ko

private def ch09SoundnessBridge (scope : String) (ko : Bool) : String :=
  let title := if ko then "알고리즘적 검사 결과에서 선언적 정타입성(Has)으로 건너가는 건전성 다리" else "The soundness bridge from algorithmic ok and certificates to declarative Has"
  let desc := if ko then
    "WF Γ와 목표 타입 분류(Γ ⊢ B : Uᵢ)가 주어진 상태에서 compare_sound가 Certificate를 Conv A B로 번역하고, infer_ok와 check_ok 상호 귀납이 선언적 Has Γ t B를 복원한다."
    else "Given WF Γ and target classification Γ ⊢ B : Uᵢ, compare_sound turns a Certificate into Conv A B so mutual induction (infer_ok / check_ok) reconstructs Has Γ t B."
  diagram scope 324 title desc (
    panelCard 4 4 672 194 1 (if ko then "정리 9.1–9.4: 인증서 복원(compare_sound)과 목표 타입 적격성 위에서 성립하는 건전성"
      else "Theorems 9.1–9.4: certificate soundness and target classification power mutual soundness") ++
    stateBox 120 92 184 60 "focus" ++
    textAt 120 79 "check fuel Γ t B = ok" "code key focus" ++
    textAt 120 103 "+ Certificate c" "code" ++
    labeledArrow scope 212 276 92 70 "compare_sound" "focus" ++
    stateBox 368 92 184 60 "caution" ++
    textAt 368 79 "WF Γ  ∧  Γ ⊢ B : Uᵢ" "code key warn" ++
    textAt 368 103 "Conv A B" "code" ++
    labeledArrow scope 460 520 92 70 "Has.conv" "accent" ++
    stateBox 594 92 140 60 "positive" ++
    textAt 594 81 "Has Γ t B" "code key good" ++
    textAt 594 103 (if ko then "선언적 파생 완성" else "declarative proof") "note" ++
    textAt 340 164 (if ko then "infer_wellTyped: 합성 성공 Γ ⊢ t ⇒ A는 출력 타입 A 자체가 어떤 세계 Uᵢ에 속함(Γ ⊢ A : Uᵢ)을 함께 보장한다"
      else "infer_wellTyped: whenever Γ ⊢ t ⇒ A succeeds under WF Γ, the synthesized A itself satisfies Γ ⊢ A : Uᵢ") "good" ++
    panelCard 4 208 672 112 2 (if ko then "왜 check_ok에 목표 타입 분류 전제(Γ ⊢ B : Uᵢ)가 반드시 필요한가?"
      else "Why check_ok requires the target-classification invariant Γ ⊢ B : Uᵢ") true ++
    verdict 186 278 302 true "checkTarget 먼저 수행 ⟹ 목표 B : Uᵢ 확보" ++
    verdict 502 278 302 false "생략 시: B = if true then Bool else true 통과 위험!")

def renderPart3 (name : String) (ko : Bool) (scope : String) : Option String :=
  match name with
  | "ch08-bidir-trace" => some (ch08BidirTrace scope ko)
  | "ch09-soundness-bridge" => some (ch09SoundnessBridge scope ko)
  | _ => none

end DTBook.Diagrams
