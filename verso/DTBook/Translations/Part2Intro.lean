-- English SHA-256: bd5584600711bb435199ee21089286cccbb1880bfca500bf90ec631d9542cd6d
-- Terminology SHA-256: f3ff6e3ca6a81ab3e4ebfb9357688a5f1cf51aa8e33c4edaff4e39b513d137e7

import VersoManual
import DTBook.Disclosure

open Verso.Genre Manual

#doc (Manual) "2부 · 의존 타입" =>
%%%
tag := "part-2"
file := "part-2"
number := false
%%%

:::chapterGuide
*이 부에서.* 항과 타입을 우주 $`\mathsf{U}_i`로 계층화된 단일 표현식 문법 `Dep.E`로 통합하고 정의적 변환 $`A \equiv B`를 더한 뒤, 의존 타입의 세 핵심 연결자인 의존 곱 $`\Pi x{:}A.\,B`, 의존 쌍 $`\Sigma x{:}A.\,B`, 그리고 `transport`를 갖춘 동일성 타입 $`\mathrm{Id}_A(a,b)`를 건설한다.

*1부의 한계.* 단순 타입은 타입을 프로그램 변수나 `if` 계산을 담을 수 없는 별도의 정적 문법 `Simple.Ty`에 가두므로, 모드에 따라 반환 타입이 달라지는 단일 신호 판독기에 타입을 부여할 수 없다.

*이어지는 내용.* 2부는 구문 지향적이지 않은 변환 규칙을 포함하여 *어떤* 유도가 존재하는지를 선언적으로 명세하며(`Has`, `Conv`, `WF`), [3부](part-3/index.html)는 이 규칙들을 유한한 양방향 타입 검사 알고리즘으로 바꾸고 건전성을 증명한다.
:::

2부에서 마침내 모드 의존 신호 판독기가 완성된다. 4장은 모드별 응답 규격 $`T(b) = \mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool}) : \mathsf{U}_0`를 정의하고 변환으로 $`T(m)`과 $`\mathsf{Bool}`을 같다고 본다. 5장은 하나의 판독기 $`\mathsf{read} : \Pi b{:}\mathsf{Bool}.\,T(b)`를 작성한다. 6장은 모드 태그와 페이로드를 자기 서술 패킷 $`\mathsf{Packet} = \Sigma b{:}\mathsf{Bool}.\,T(b)`로 묶어 낸다. 7장은 계산만으로는 멈춰 있는 열린 모드 등식 $`h : \mathrm{Id}_{\mathsf{Bool}}(b,c)`를 따라 응답 값을 안전하게 수송한다.

# 2부의 중심 질문
%%%
tag := "part-2-questions"
number := false
%%%

1. *계산하는 타입 ([4장](chapter-04/index.html)).* 항과 타입이 단일 문법 `Dep.E`를 공유할 때 계층화된 우주 $`\mathsf{U}_0 : \mathsf{U}_1 : \cdots`는 어떻게 `Type : Type` 역설을 피하며, 왜 변환 규칙 `Has.conv`는 목표 $`B` 자신이 어떤 우주 $`\mathsf{U}_i`에 속하는지 확인해야 하는가?
2. *의존 함수와 적형 문맥 ([5장](chapter-05/index.html)).* 의존 적형 문맥 `WF Γ`는 가정들을 어떻게 망원경 순서로 배열하며, 의존 제거자 `if ... return z.P`는 각 가지에서 모티브를 어떻게 `true`와 `false`로 특수화하고, 치환 `Has.subst`는 어떻게 항과 타입을 동시에 변환하는가?
3. *의존 쌍과 명제적 등식 ([6장](chapter-06/index.html), [7장](chapter-07/index.html)).* $`\mathsf{snd}\ p : B[\mathsf{fst}\ p/x]`는 쌍의 태그와 페이로드 사이의 의존 관계를 어떻게 복원하며, 열린 변수가 정의적 변환 $`\equiv`을 가로막을 때 수송 `transport`는 어떻게 등식 증거 $`h : \mathrm{Id}_A(a,b)`를 따라 값을 옮기는가?

# 장별 의존 관계와 판단 규칙의 진화
%%%
tag := "part-2-map"
number := false
%%%

:::table +header
*
  * 장
  * `Dep.E`에 추가되는 식과 규칙
  * 신호 판독기 이정표 및 메타이론
  * 선수 장
*
  * [4장](chapter-04/index.html)
  * $`\mathsf{U}_i`, `WF Γ`, `Conv` ($`A \equiv B`), `Has.conv`, 매장 $`\ulcorner\cdot\urcorner`
  * $`T(m) \equiv \mathsf{Bool}` 및 1부 단순 언어 매장 정리 (`embed_typed`)
  * ● 2장, ○ 3장
*
  * [5장](chapter-05/index.html)
  * $`\Pi x{:}A.\,B`, 의존 `ite P c t e`, `Has.app` ($`B[a/x]`)
  * $`\mathsf{read} : \Pi b{:}\mathsf{Bool}.\,T(b)`, `Has.rename`, `Has.subst`, `App-Shortcut` 반박
  * ● 4장
*
  * [6장](chapter-06/index.html)
  * $`\Sigma x{:}A.\,B`, $`\langle a,b\rangle`, `fst`, `snd` ($`B[\mathsf{fst}\ p/x]`)
  * `Packet`과 `consume : Packet → Bool`, `Snd-Shortcut` 반박, $`\eta` 유무 비교
  * ● 4장, ● 5장
*
  * [7장](chapter-07/index.html)
  * $`\mathrm{Id}_A(a,b)`, `refl`, `transport[z.P] h r`, `Transport-Refl`
  * `moveReply`, 네 가지 같음($`=`, Lean `=`, $`\equiv`, `Id`) 비교, `Refl-Shortcut` 반박
  * ● 4장, ● 5장, ○ 6장
:::

# 네 가지 같음과 의존 동시 치환의 비교
%%%
tag := "part-2-techniques"
number := false
%%%

:::table +header
*
  * 장치
  * 판단 / 구문
  * 적용 시점
  * 실행 비용과 증명 의무
*
  * 구문적 일치
  * 동일한 de Bruijn 트리 `t = u`
  * 바인더 깊이까지 완전히 같은 추상 구문 트리
  * 실행 비용 없음, 즉시 반사적으로 성립
*
  * 정의적 변환
  * `Has.conv`에서 쓰는 `Conv A B` ($`A \equiv B`)
  * $`T(\mathsf{false}) \equiv \mathsf{Bool}\to\mathsf{Bool}`처럼 닫혀 있거나 계산으로 줄어드는 식
  * 런타임 증거 불필요, 목표 분류 $`\Gamma \vdash B : \mathsf{U}_i` 전제 필수
*
  * 동일성 타입과 수송
  * $`h : \mathrm{Id}_A(a,b)`와 `transport[z.P] h r`
  * $`b, c : \mathsf{Bool}`이나 $`0 + n` 대 $`n`처럼 열린 변수 때문에 $`\equiv`이 멈추는 등식
  * 명시적 항 `transport`가 남으며 `h`가 `refl`로 계산될 때 `r`로 줄어듦
*
  * 동시 치환
  * `Has.subst` (`SubOK Δ σ Γ`)
  * 공역 $`B[a/x]`, 모티브 $`P[c/z]`, 둘째 사영 $`B[\mathsf{fst}\ p/x]` 인스턴스화
  * 하나의 귀납 정리에서 항 $`t[\sigma]`와 타입 $`A[\sigma]` *양쪽*에 동시에 작용함
:::
