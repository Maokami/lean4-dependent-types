import DTBook.Diagrams.Style

namespace DTBook.Diagrams

private def ch04UniverseConv (scope : String) (ko : Bool) : String :=
  let title := if ko then "세계 계층 U₀ : U₁과 타입 수준 계산을 연결하는 변환 규칙 Conv" else "Universe hierarchy U₀ : U₁ and type-level computation in the Conv rule"
  let desc := if ko then
    "단일 문법 Dep.E에서 응답 규격 T(m)은 U₀에 속하는 타입 표현식이며, m ≡ true를 따라 T(m) ≡ Bool로 변환되어 Has.conv의 세 전제를 통해 true의 타입이 T(m)으로 승격된다."
    else "In unified syntax Dep.E, specification T(m) : U₀ converts along m ≡ true to Bool, allowing Has.conv with its universe-checked target premise to assign true : T(m)."
  diagram scope 326 title desc (
    panelCard 4 4 672 196 1 (if ko then "단일 표현식 문법 Dep.E: 값 수준 항과 타입 수준 규격이 같은 변환 ≡ 아래서 만난다"
      else "Unified syntax Dep.E: value terms and type specifications meet through conversion ≡") ++
    stateBox 118 88 184 52 "soft" ++
    textAt 118 77 "Γ ⊢ true : Bool" "code key" ++
    textAt 118 99 (if ko then "1. 원래 항의 타이핑" else "1. Source typing") "note" ++
    stateBox 344 88 196 52 "focus" ++
    textAt 344 77 "Bool ≡ T(true) ≡ T(m)" "code key focus" ++
    textAt 344 99 (if ko then "2. 타입 수준 정의적 변환" else "2. Type-level conversion") "note" ++
    stateBox 568 88 180 52 "caution" ++
    textAt 568 77 "Γ ⊢ T(m) : U₀" "code key warn" ++
    textAt 568 99 (if ko then "3. 목표가 진짜 타입임" else "3. Target lives in Uᵢ") "note" ++
    curvedArrow scope "M118 114 V146 H244" "accent" ++
    curvedArrow scope "M344 114 V134" "focus" ++
    curvedArrow scope "M568 114 V146 H444" "caution" ++
    stateBox 344 156 200 40 "positive" ++
    textAt 344 156 "Has.conv ⟹ Γ ⊢ true : T(m)" "code key good" ++
    panelCard 4 210 672 112 2 (if ko then "세계 계층과 목표 세계 전제 Γ ⊢ B : Uᵢ가 막아 주는 두 가지 붕괴"
      else "Two collapses prevented by stratified universes and the target premise Γ ⊢ B : Uᵢ") true ++
    verdict 186 280 300 true "Bool : U₀ : U₁ : U₂ (Girard 역설 차단)" ++
    verdict 502 280 300 false "B : Uᵢ 생략 시: true : if false then Bool else false")

private def ch05PiReader (scope : String) (ko : Bool) : String :=
  let title := if ko then "모드 의존 신호 판독기 read : Π(b : Bool), T(b)와 인자 대입 B[a/x]" else "Mode-dependent signal reader read : Π(b : Bool), T(b) and argument instantiation B[a/x]"
  let desc := if ko then
    "의존 함수 read는 모드 비트 b에 따라 반환 타입 T(b)가 Bool 또는 Bool → Bool로 갈라지며, 적용 규칙 App은 공역 B 안의 바인더 #0에 인자 a를 대입해 B[a/x]를 만든다."
    else "Signal reader read has return type T(b) varying with mode bit b: true yields Bool while false yields Bool → Bool. Rule App substitutes argument a into codomain B[a/x]."
  diagram scope 328 title desc (
    panelCard 4 4 672 198 1 (if ko then "하나의 의존 함수 read : Π(b : Bool), T(b)가 인자 값에 따라 서로 다른 타입을 반환한다"
      else "One dependent function read : Π(b : Bool), T(b) returns distinct types depending on its argument") ++
    stateBox 132 104 212 64 "focus" ++
    textAt 132 88 "read : Π(b : Bool), T(b)" "code key focus" ++
    textAt 132 110 "λb. if b return z.T(z)" "code" ++
    textAt 132 127 "then true else flip" "code" ++
    curvedArrow scope "M238 86 H312" "accent" ++
    textAt 275 70 "a = true" "code good" ++
    stateBox 484 74 336 46 "positive" ++
    textAt 484 65 "read true : T(true) ≡ Bool" "code key good" ++
    textAt 484 85 "→* true" "code good" ++
    curvedArrow scope "M238 124 H312" "focus" ++
    textAt 275 142 "a = false" "code focus" ++
    stateBox 484 136 336 46 "positive" ++
    textAt 484 127 "read false : T(false) ≡ Bool → Bool" "code key good" ++
    textAt 484 147 "→* flip  (read false true →* false)" "code good" ++
    panelCard 4 212 672 112 2 (if ko then "적용 규칙 App에서 공역 대입 B[a/x]를 빼먹는 App-Shortcut 반례"
      else "Why App must instantiate B[a/x]: the App-Shortcut scope-escape counterexample") true ++
    verdict 186 282 300 true "Has.app: f a : B[a/x] (#0에 인자 a 대입)" ++
    verdict 502 282 300 false "App-Shortcut: [] ⊢ read true : T(#0) (자유 변수 탈출!)")

private def ch06SigmaPacket (scope : String) (ko : Bool) : String :=
  let title := if ko then "자기 서술 패킷 Packet = Σ(b : Bool), T(b)의 포장·사영·소비" else "Self-describing Packet = Σ(b : Bool), T(b): pairing, dependent projections, and consumption"
  let desc := if ko then
    "의존 순서쌍 ⟨a, b⟩ : Σ(x : A), B에서 첫 사영 fst p : A는 모드 태그를 꺼내고, 둘째 사영 snd p : B[fst p/x]는 그 첫 사영에 의존하는 타입의 페이로드를 꺼내 consume으로 전달한다."
    else "In dependent pair p : Σ(x : A), B, first projection fst p : A extracts the mode tag while second projection snd p : B[fst p/x] types the payload via fst p for consume."
  diagram scope 324 title desc (
    panelCard 4 4 672 194 1 (if ko then "패킷 p : Σ(b : Bool), T(b)에서 둘째 성분의 타입은 첫 사영 fst p에 의존한다"
      else "In p : Σ(b : Bool), T(b), the second projection's type mentions the first projection fst p") ++
    stateBox 128 102 204 60 "focus" ++
    textAt 128 90 "p = ⟨false, flip⟩" "code key focus" ++
    textAt 128 114 ": Σ(b : Bool), T(b)" "code" ++
    curvedArrow scope "M230 84 H292" "focus" ++
    stateBox 404 72 216 42 "soft" ++
    textAt 404 72 "fst p : Bool  (→ false)" "code key" ++
    curvedArrow scope "M230 120 H292" "accent" ++
    stateBox 404 132 216 44 "caution" ++
    textAt 404 123 "snd p : T(fst p)" "code key warn" ++
    textAt 404 142 "≡ Bool → Bool  (→ flip)" "code" ++
    curvedArrow scope "M512 72 H554 V92" "focus" ++
    curvedArrow scope "M512 132 H554 V112" "accent" ++
    stateBox 602 102 118 54 "positive" ++
    textAt 602 91 "consume p" "code key good" ++
    textAt 602 113 ": Bool (→ false)" "code good" ++
    panelCard 4 208 672 112 2 (if ko then "둘째 사영 규칙 Sigma-Snd에서 B[fst p/x] 대입이 필수인 이유"
      else "Why Sigma-Snd must substitute fst p into B[fst p/x]") true ++
    verdict 186 278 300 true "Sigma-Snd: snd p : B[fst p/x] (닫힌 적격 타입)" ++
    verdict 502 278 300 false "Snd-Shortcut: [] ⊢ snd p : T(#0) (문맥 밖 #0 참조)")

private def ch07IdTransport (scope : String) (ko : Bool) : String :=
  let title := if ko then "명제적 등식 증거 h : Id_Bool(b, c)를 따른 섬유 T 수송과 refl 계산" else "Transporting a reply across fibre T along h : Id_Bool(b, c) and computing on refl"
  let desc := if ko then
    "열린 변수 b, c 사이에서는 T(b) ≡ T(c)가 성립하지 않으므로 Has.conv를 쓸 수 없지만, 등식 증거 h : Id_Bool(b, c)가 주어지면 transport[T] h r : T(c)로 수송하고 h = refl일 때 r로 계산된다."
    else "Open variables b, c do not satisfy T(b) ≡ T(c), blocking Has.conv; given witness h : Id_Bool(b, c), transport[T] h r has type T(c) and reduces to r when h is refl."
  diagram scope 326 title desc (
    panelCard 4 4 672 196 1 (if ko then "moveReply: 정의적 변환이 막힌 열린 모드 변수 사이를 등식 증거 h로 건너기"
      else "moveReply: crossing between open mode fibres T(b) and T(c) with equality witness h") ++
    stateBox 122 92 184 56 "soft" ++
    textAt 122 80 "r : T(b)" "code key" ++
    textAt 122 103 (if ko then "출발 섬유 (모드 b)" else "source fibre at b") "note" ++
    labeledArrow scope 214 316 92 70 "h : Id Bool b c" "focus" ++
    stateBox 422 92 204 56 "focus" ++
    textAt 422 80 "transport[z.T(z)] h r" "code key focus" ++
    textAt 422 103 ": T(c)" "code focus" ++
    labeledArrow scope 524 574 92 70 "h = refl" "accent" ++
    stateBox 620 92 90 56 "positive" ++
    textAt 620 82 "r" "code key good" ++
    textAt 620 103 ": T(b)" "code good" ++
    textAt 340 164 (if ko then "계산 규칙 Transport-Refl: transport[P] refl r →ᵥ r (구체 모드 b = c일 때 값 수준에서 즉시 소거)"
      else "Computation rule Transport-Refl: transport[P] refl r →ᵥ r (vanishes at runtime once h evaluates to refl)") "good" ++
    panelCard 4 210 672 112 2 (if ko then "무증거 정의적 변환(≡)과 증거 기반 명제적 수송(Id / transport)의 경계"
      else "Boundary between zero-witness conversion (≡) and witness-carrying transport (Id)") true ++
    verdict 186 280 300 true "닫힌 항 T(m) ≡ T(true): Has.conv로 즉시 교체" ++
    verdict 502 280 300 false "열린 변수 b, c: T(b) ≢ T(c) ⟹ transport[T] h 필수")

def renderPart2 (name : String) (ko : Bool) (scope : String) : Option String :=
  match name with
  | "ch04-universe-conv" => some (ch04UniverseConv scope ko)
  | "ch05-pi-reader" => some (ch05PiReader scope ko)
  | "ch06-sigma-packet" => some (ch06SigmaPacket scope ko)
  | "ch07-id-transport" => some (ch07IdTransport scope ko)
  | _ => none

end DTBook.Diagrams
