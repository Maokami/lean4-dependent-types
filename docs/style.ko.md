# 새 판 원고의 표기와 문체

새 판(4부 11장, [커리큘럼 제안](curriculum-redesign.ko.md)) 원고를 쓰고 번역하고 검토할 때 따르는 공유 규칙이다. 작성 총괄이 소유하며, 장 담당은 바꿀 필요가 생기면 근거와 함께 요청한다. 공통 지침(owner 확정, 2026-12-07)의 2절 서술 순서와 3절 문체를 이 책에 맞춰 구체화했다.

## 판 사이의 관계

영어 원고 `verso/DTBook/ChNN.lean`이 정본이고 한국어 원고 `verso/DTBook/Translations/ChNN.lean`은 그 번역이다(2026-12-08 owner 결정). 한국어판은 영어의 문장 구조를 옮기는 대신 한국어 독자가 처음 읽는 글로 다듬는다. 다만 기존 번역 검사(`check_translation.py --strict`)가 요구하는 단위 대응은 지킨다. 원고의 빈 줄이 아닌 한 줄이 한 단위이고, 같은 단위 안에서 수식·코드·링크 목적지·결과 번호가 같아야 한다. 그래서 영어 원고는 문단 하나를 한 줄로 쓰고, 한국어는 그 줄 안에서 문장을 자유롭게 나누고 순서를 바꾼다.

## 관통 언어와 예제

1부의 언어는 공유 모듈 `verso/DTBook/Lang/Simple.lean`(단순 문법, 값 호출 실행, 단순 타입 판단)과 `Lang/SimpleMeta.lean`(약화, 정리 2.3)에, 2–4부의 언어는 `Lang/Dep.lean`(최종 문법 전체와 판단, Σ·Id·수송·주석·자연수 제거 포함)과 `Lang/DepMeta.lean`(이름 바꾸기·치환 법칙, 약화, 보조정리 5.4)에 한 번 정의한다. 두 언어 모듈은 서로 가져오지 않는다. 장은 이 모듈을 가져오고 그 장에서 가르치는 규칙을 본문에 펼쳐 보인다. 공유 모듈과 이 문서는 작성 총괄만 고친다([집필 진행](writing-plan.ko.md)).

장치는 처음에 **signal reader / 신호 판독기**, 이후에는 문맥에 따라 **signal reader / 판독기**로 부른다. 장치의 출력은 **reply / 응답**, 함수를 돌려주는 모드는 **query mode / 질의 모드**, 대상 언어 제거자의 타입 가족은 **family / 가족**으로 쓴다. **motive / 모티브**는 Lean 제거자의 인자를 설명할 때 쓴다. 검사기의 실행 결과나 학습자의 답은 판독기의 응답과 다르다.

| 산문의 이름 | 정의 | Lean 이름 | 처음 나오는 장 |
|---|---|---|---|
| `m` | `if false then false else true` | `Simple.m`(1부), `Dep.m`(2–3부) | 1 |
| `flip` | `λx. if x then false else true` | `Simple.flipBit`(1부), `Dep.flipBit`(2–3부) | 2 |
| `T(b)` | `if b then Bool else (Bool → Bool)` | `Dep.T b` | 4 |
| `read` | `λb. case b return z.T(z) of true ⇒ true \| false ⇒ flip` | `Dep.read`(5장 본문) | 5 |
| `R(b)` | 역모드 가족 `if b then (Bool → Bool) else Bool`(4장의 `unless b then Bool else (Bool → Bool)`) | 시트에만 둔다: 4장 과제 `Dep.revFamily`, 5장 과제 `Dep.R`(공리 감사가 두 해답을 함께 가져오므로 이름이 달라야 한다) | 4 |
| `post` | `Πb:Bool. T(b) → T(b)`의 원소 | 5장 과제 시트 | 5 |
| `Packet` | `Σb:Bool.T(b)` | `Dep.Packet`(공유, `Packet_typed`) | 6 |
| `consume` | `λp. (case fst p return z.(T(z)→Bool) of true ⇒ λx.x \| false ⇒ λg. g true) (snd p)` | `Dep.consume`(6장 본문) | 6 |
| 응답 옮기기 | `⟨c, transport[T] h r⟩` | `Dep.moveReply`(7장 본문) | 7 |
| `send` | `λb. ⟨b, read b⟩` | 8장 과제 시트 | 8 |

새 예제 이름을 장 밖으로 내보내지 않는다. 앞 장의 예를 다시 쓸 때는 위 이름과 정의를 그대로 쓴다.

## 기호

| 뜻 | 산문(TeX) | Lean |
|---|---|---|
| 타입 판단(1부) | $`\Gamma\vdash t:A` | `Simple.HasType Γ t A` |
| 단순 타입 | $`\mathsf{Bool}`, $`A\to B` | `.bool`, `.arr A B` |
| 타입 판단(2–4부) | $`\Gamma\vdash t:A` | `Has Γ t A` |
| 적형 문맥 | $`\vdash\Gamma` 또는 “Γ는 적형이다” | `WF Γ` |
| 변환 | $`A\equiv B` | `Conv A B` |
| 한 걸음 실행(값 호출) | $`t\to_v u`, 여러 걸음 $`t\to_v^{*} u` | `Step t u`, `Steps t u` |
| 의존 곱 | $`\Pi x{:}A.\,B` | `.pi A B` |
| 비의존 화살표 | $`A\to B` | `arr A B` = `.pi A (ren Nat.succ B)` |
| 우주 | $`\mathsf{U}_0`, $`\mathsf{U}_1` | `.univ 0`, `.univ 1` |
| 불 타입과 리터럴 | $`\mathsf{Bool}`, $`\mathsf{true}`, $`\mathsf{false}` | `.bool`, `.lit true`, `.lit false` |
| 변수(de Bruijn) | $`\#0`, $`\#1` | `.var 0`, `.var 1` |
| 대입 | $`B[a/x]` | `inst B a` |
| 의존 제거자 | $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t \mid \mathsf{false}\Rightarrow e` | `.elim P q t e` |
| 의존 쌍 타입 | $`\Sigma x{:}A.\,B` | `.sigma A B` |
| 쌍과 사영 | $`\langle a,b\rangle`, $`\mathsf{fst}\ p`, $`\mathsf{snd}\ p` | `.pair a b`, `.fst p`, `.snd p` |
| 동일성 타입과 반사성 | $`\mathrm{Id}_A(a,b)`, $`\mathsf{refl}\ a` | `.id A a b`, `.refl a` |
| 수송 | $`\mathsf{transport}[P]\ h\ r` | `.transport P h r` |
| 타입 주석 | $`(t:A)` | `.ann t A` |
| 합성과 검사(8장) | $`\Gamma\vdash t\Rightarrow A`, $`\Gamma\vdash t\Leftarrow A` | `Dep.Check.infer`, `Dep.Check.check`(8장 데모) |

번호 붙은 결과는 `*Definition 5.1 (…).*`, `*Theorem 5.3 (…).*`처럼 문단 첫머리에 쓴다(한국어는 `*정의 5.1 (…).*`, `*정리 5.3 (…).*`). 장 n의 원고는 `verso/DTBook/ChNN.lean`(NN은 두 자리 장 번호), 사이트 주소는 `chapter-NN/`이다. 절 tag는 `chNN-v2-sK`(K는 절 번호)로 쓴다. `v2`는 1판 주소와 겹치지 않게 하는 판 표시이므로 새 절에도 붙인다. 1판에만 있던 `chapter-12/`–`chapter-21/` 주소에는 관련 내용을 읽을 2판 장을 알리는 안내 쪽이 있다.

## 영어 원고의 문체

- 산문이 본문을 이끈다. 글머리표는 규칙 이름이나 분류처럼 진짜 목록에만 쓴다. 코드 블록 앞뒤에는 산문이 있다.
- 독자에게 말을 거는 담백한 대학 교재 어조로 쓴다. 과장(“powerful”, “elegant”), 모호한 연결(“by this law”, “as shown above”로 근거를 대신하기), 상투적 요약, 학습 목표 목록을 쓰지 않는다.
- 기호는 처음 쓸 때 한 문장으로 읽어 준다. 어려운 규칙은 “(1) …이고 (2) …이면 …이다”로 풀어 읽는다.
- 성질에는 그것이 깨지는 실수 사례를 동기로 붙이고, 그 사례를 실제로 계산하거나 Lean으로 확인한다.
- 의도적 단순화는 밝히고 어디서 바로잡는지 말한다. 범위 밖은 “이 책의 범위를 넘는다”와 읽을 곳으로 정직하게 쓴다.
- 분량은 설명과 예로 채운다. 실행 명령, 검사기 안내, “Checked in Lean” 같은 편집 메타데이터를 본문에 두지 않는다.
- 장 제목은 개념명이다. Lean 기능 이름을 제목으로 쓰지 않는다.

## Lean 기능을 가르치는 규칙

[제안서의 Lean 기능 표](curriculum-redesign.ko.md#장마다-처음-가르치는-lean-기능)에 적힌 장에서 그 기능을 정식으로 가르친다. 처음 쓰는 자리에서 구문, 하는 일, 위험한 경우를 산문으로 설명하고, 장 끝 「New Lean Constructs in This Chapter」 절에 이름과 한 줄 설명으로 모은다. 표에서 뒤 장에 있는 기능을 앞 장에서 쓰지 않고, 이미 가르친 기능을 다시 설명하지 않는다.

## 연습과 과제

장 본문에는 연습문제 절이 없다. 연습 시트와 과제 시트, 해답은 `verso/DTBook/Sheets/ChNN/{Exercise,Homework,Solutions}.lean`(한국어는 `Translations/Sheets/ChNN/`)에 둔다. 시트의 진술은 `sorry`로 끝나고, 해답은 같은 선언 머리를 `sorry` 없이 증명한다. 문제 번호는 장 번호를 따른다(5장의 5.1, 5.2, …). 한국어 시트는 주석만 번역하고 Lean 코드는 영어 시트와 같다. 검사는 `python3 verso/sheets.py --check`.

## 한국어 번역을 다듬는 규칙

- 용어는 [영한 용어집](../verso/DTBook/Glossary.lean)을 따른다. 용어집에 없는 새 용어는 근거와 함께 총괄에게 제안한다.
- embedding(4장의 번역 $`\ulcorner\cdot\urcorner`와 정리 4.4)은 **매장**으로 옮긴다(대한수학회 수학용어: embedding 매장·매입). ‘포함’은 inclusion과 ‘contains’의 번역과 겹치므로 이 뜻으로 쓰지 않는다. 정리 4.4의 한국어 이름은 ‘매장’이고, `embed`·`embed_typed` 같은 Lean 이름은 그대로 둔다.
- 한 문장에는 한 주장을 담는다. 영어의 긴 관계절은 문장을 나눠 앞에서부터 읽히게 쓴다.
- 번역투를 피한다. 예: “~에 대해”의 반복, “~를 가진다”(→ “~이다”, “~가 있다”), “~되어진다”, “그것은”으로 시작하는 문장, 영어 어순을 따른 긴 관형절, 불필요한 “우리는”.
- 수식과 코드는 영어 원고와 바이트 단위로 같게 두고, 그 둘레의 조사와 어순만 한국어에 맞춘다.
- 기호를 처음 읽어 주는 문장은 한국어로 자연스럽게 다시 쓴다(“$`\Gamma\vdash t:A`는 ‘문맥 Γ의 가정 아래에서 t의 타입은 A다’로 읽는다”).
- 문체는 이 저장소의 한국어 원고와 같은 ‘~다’체다.
