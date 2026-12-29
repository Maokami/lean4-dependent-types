import DTBook.Diagrams.Style

namespace DTBook.Diagrams

private def ch10NatrecMotive (scope : String) (ko : Bool) : String :=
  let title := if ko then "하나의 제거자 natrec[z.P]가 수행하는 큰 제거(타입 가족 계산)와 의존 귀납 증명" else "One eliminator natrec[z.P] unifies large elimination (computing types) and dependent induction"
  let desc := if ko then
    "동기 z.P가 상수 세계 U₀이면 natrec은 Tuple n 같은 길이 의존 타입을 계산하고, 동기 z.P가 등식 타입 Id_Nat(0+z, z)이면 2-바인더 단계 문맥 [ih : P(k), k : Nat]에서 귀납 증명을 계산한다."
    else "Choosing constant universe motive P = U₀ computes length-indexed types like Tuple n; choosing dependent motive P(z) = Id_Nat(0+z, z) proves open equalities using the 2-binder step context [ih : P(k), k : Nat]."
  diagram scope 328 title desc (
    panelCard 4 4 672 198 1 (if ko then "natrec[z.P] b (k r. s) t : P[t/z] — 동기 z.P의 선택이 재귀와 귀납을 가른다"
      else "natrec[z.P] b (k r. s) t : P[t/z] — the motive z.P selects type recursion or induction") ++
    stateBox 130 104 208 66 "focus" ++
    textAt 130 86 "natrec[z. P] b (k r. s) t" "code key focus" ++
    textAt 130 108 "b : P[0/z]" "code" ++
    textAt 130 126 "k : Nat (#1), r : P(k) (#0)" "code" ++
    curvedArrow scope "M234 86 H298" "focus" ++
    stateBox 478 72 344 48 "soft" ++
    textAt 478 62 (if ko then "큰 제거 · P(z) = U₀ : U₁" else "Large elimination · P(z) = U₀ : U₁") "code key focus" ++
    textAt 478 82 "Tuple 2 ≡ Bool × (Bool × Unit)" "code" ++
    curvedArrow scope "M234 124 H298" "accent" ++
    stateBox 478 136 344 48 "positive" ++
    textAt 478 126 (if ko then "의존 귀납 · P(z) = Id Nat (0 + z) z" else "Dependent induction · P(z) = Id Nat (0 + z) z") "code key good" ++
    textAt 478 146 "zeroPlus : Π(n : Nat), Id Nat (0 + n) n" "code good" ++
    panelCard 4 212 672 112 2 (if ko then "닫힌 계산(refl로 해결)과 열린 변수에 대한 귀납(natrec 필수)의 차이"
      else "Closed evaluation (solved by refl) versus open induction (requires natrec)") true ++
    verdict 186 282 300 true "n + 0 ≡ n (우측 기저): refl만으로 증명 완료" ++
    verdict 502 282 300 false "0 + n ≢ n (열린 n에서 막힘): natrec 귀납 필수")

private def ch11ConfluenceStepper (scope : String) (ko : Bool) : String :=
  let steps := if ko then [
    ("1. 다이아몬드 분기",
     "<strong>시작 항: t = (λx. x) (0 : Nat)</strong><br/>• 왼갈래(바깥 β 먼저): <code>t ⇒ (0 : Nat)</code> (<code>Par.beta</code>)<br/>• 오른갈래(안쪽 주석 소거 먼저): <code>t ⇒ (λx. x) 0</code> (<code>Par.app Par.refl Par.ann</code>)<br/>동시에 완전 전개는 한 번에 <code>cd(t) = 0</code>을 계산합니다."),
    ("2. 삼각형 보조정리",
     "<strong>보조정리 11.2 (Takahashi Triangle): u ⇒ cd(t)</strong><br/>• 왼갈래 합류: <code>(0 : Nat) ⇒ 0 = cd(t)</code> (<code>Par.ann</code>)<br/>• 오른갈래 합류: <code>(λx. x) 0 ⇒ 0 = cd(t)</code> (<code>Par.beta</code>)<br/>어떤 병렬 한 걸음 <code>t ⇒ u</code>를 택하든 한 걸음 더 가중하면 동일한 <code>cd(t)</code>에서 만납니다!"),
    ("3. 합류성 & 분리",
     "<strong>정리 11.4–11.6: Conv A B ⟺ ∃ D, A ⇒* D ∧ B ⇒* D</strong><br/>병렬 환원은 머리 생성자(<code>Bool</code>, <code>Nat</code>, <code>Π</code>, <code>Σ</code>, <code>Id</code>, <code>Uᵢ</code>)를 절대 바꾸지 않습니다.<br/>따라서 <code>Bool ≢ (A → B)</code>(머리 분리)이고, <code>Π(x:A₁)B₁ ≡ Π(x:A₂)B₂ ⟹ A₁ ≡ A₂ ∧ B₁ ≡ B₂</code>(Π-단사성)가 성립합니다."),
    ("4. 의존 실행 안전성",
     "<strong>정리 11.7–11.9: check_safe & compare_mismatch_correct</strong><br/>• 정준 형태 + Π/Σ/Id 단사성 ⟹ 의존 <code>progress</code> 및 <code>preservation</code> ⟹ 검사기 승인 닫힌 프로그램은 절대 막히지 않음(<code>¬Stuck</code>)<br/>• <code>whnf</code> 뒤 서로 다른 머리 생성자를 보고 낸 <code>mismatch</code>는 실제 비동치(<code>¬Conv A B</code>)를 보장!")
  ] else [
    ("1. Forking steps",
     "<strong>Source term: t = (λx. x) (0 : Nat)</strong><br/>• Left branch (outer β first): <code>t ⇒ (0 : Nat)</code> (<code>Par.beta</code>)<br/>• Right branch (inner annotation erasure first): <code>t ⇒ (λx. x) 0</code> (<code>Par.app Par.refl Par.ann</code>)<br/>Meanwhile complete development contracts all visible redexes at once: <code>cd(t) = 0</code>."),
    ("2. cd(t) Triangle",
     "<strong>Lemma 11.2 (Takahashi Triangle): u ⇒ cd(t)</strong><br/>• Left branch joins: <code>(0 : Nat) ⇒ 0 = cd(t)</code> (<code>Par.ann</code>)<br/>• Right branch joins: <code>(λx. x) 0 ⇒ 0 = cd(t)</code> (<code>Par.beta</code>)<br/>Every single parallel reduct <code>u</code> of <code>t</code> steps in one parallel move to the same target <code>cd(t)</code>!"),
    ("3. Confluence & Π-Inj",
     "<strong>Theorems 11.4–11.6: Conv A B ⟺ ∃ D, A ⇒* D ∧ B ⇒* D</strong><br/>Parallel reduction preserves head type constructors (<code>Bool</code>, <code>Nat</code>, <code>Π</code>, <code>Σ</code>, <code>Id</code>, <code>Uᵢ</code>).<br/>Hence <code>Bool ≢ Π(x:A), B</code> (head separation) and <code>Π(x:A₁)B₁ ≡ Π(x:A₂)B₂ ⟹ A₁ ≡ A₂ ∧ B₁ ≡ B₂</code> (Π-injectivity)."),
    ("4. Dependent Safety",
     "<strong>Theorems 11.7–11.9: check_safe & compare_mismatch_correct</strong><br/>• Head separation + Π/Σ/Id injectivity ⟹ dependent <code>progress</code> & <code>preservation</code> ⟹ any checker-accepted closed term never gets stuck (<code>¬Stuck</code>)<br/>• Any <code>compare</code> <code>mismatch</code> on distinct rigid heads refutes <code>Conv A B</code>!")
  ]
  let legend := if ko then "단계별 추적기 · 완전 전개 cd(t) 다이아몬드에서 의존 실행 안전성까지"
    else "Interactive trace · From the cd(t) confluence diamond to dependent runtime safety"
  traceChoices (scope ++ "-step") legend steps

private def ch11ConfluenceDiamond (scope : String) (ko : Bool) : String :=
  let title := if ko then "병렬 환원 완전 전개 다이아몬드와 의존 언어 실행 안전성 사슬" else "Parallel-reduction complete-development diamond and the dependent safety chain"
  let desc := if ko then
    "임의의 분기 u₁ ⇐ t ⇒ u₂는 완전 전개 cd(t)로 한 걸음에 합류하여 Church–Rosser 정리(≡ ⟺ 공통 환원)를 낳고, 이로부터 머리 분리·Π-단사성·의존 진행·보존·check_safe가 도출된다."
    else "Any diverging parallel steps u₁ ⇐ t ⇒ u₂ join in one step at complete development cd(t), yielding Church–Rosser (≡ ⟺ joinability), head separation, Π-injectivity, and check_safe."
  diagram scope 236 title desc (
    panelCard 4 4 672 228 1 (if ko then "Takahashi 삼각형(t ⇒ u ⇒ cd(t))이 여는 의존 타입 안전성 사슬"
      else "Takahashi's triangle (t ⇒ u ⇒ cd(t)) unlocks the dependent safety chain") ++
    stateBox 112 72 172 40 "focus" ++
    textAt 112 72 "t = (λx.x)(0:Nat)" "code key focus" ++
    curvedArrow scope "M76 92 L58 118" "focus" ++
    curvedArrow scope "M148 92 L166 118" "focus" ++
    curvedArrow scope "M112 92 V162" "caution" ++
    stateBox 64 136 106 34 "soft" ++
    textAt 64 136 "(0 : Nat)" "code" ++
    stateBox 176 136 106 34 "soft" ++
    textAt 176 136 "(λx.x) 0" "code" ++
    curvedArrow scope "M64 153 L94 176" "accent" ++
    curvedArrow scope "M176 153 L130 176" "accent" ++
    stateBox 112 186 136 34 "positive" ++
    textAt 112 186 "cd(t) = 0" "code key good" ++
    labeledArrow scope 234 294 128 108 "Church–Rosser" "accent" ++
    stateBox 388 128 184 74 "focus" ++
    textAt 388 106 "A ≡ B ⟺ A ⇒* D *⇐ B" "code key focus" ++
    textAt 388 129 "Bool ≢ Π  (분리)" "code" ++
    textAt 388 150 "Π-inj · Σ-inj · Id-inj" "code" ++
    labeledArrow scope 480 526 128 108 "Prog.+Pres." "accent" ++
    stateBox 596 128 136 74 "positive" ++
    textAt 596 108 "check_safe" "code key good" ++
    textAt 596 130 "¬Stuck u" "code good" ++
    textAt 596 151 "mismatch ⇒ ¬≡" "code good") ++
  ch11ConfluenceStepper scope ko

def renderPart4 (name : String) (ko : Bool) (scope : String) : Option String :=
  match name with
  | "ch10-natrec-motive" => some (ch10NatrecMotive scope ko)
  | "ch11-confluence-diamond" => some (ch11ConfluenceDiamond scope ko)
  | _ => none

end DTBook.Diagrams
