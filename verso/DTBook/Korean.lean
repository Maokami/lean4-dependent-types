import DTBook.Glossary
import DTBook.Sources
import DTBook.Translations.Ch01
import DTBook.Translations.Ch02
import DTBook.Translations.Ch03
import DTBook.Translations.Ch04
import DTBook.Translations.Ch05
import DTBook.Translations.Ch06
import DTBook.Translations.Ch07
import DTBook.Translations.Ch08
import DTBook.Translations.Ch09

-- The complete Korean manuscript, rendered by MainKo.lean. Its preface mirrors Translations/home.html.
open Verso.Genre Manual

#doc (Manual) "만들며 배우는 의존 타입: 단순 타입 언어에서 검증된 타입 검사기까지" =>
%%%
shortTitle := "만들며 배우는 의존 타입"
tag := "dt-book-ko"
%%%

프로그램은 입력에 따라 타입이 달라지는 결과를 약속할 수 있다. 한 모드에서는 불 값을, 다른 모드에서는 함수를 돌려주는 판독기가 그렇고, 자기 모드를 함께 담은 패킷도 그렇다. 이 책은 작은 언어가 그런 프로그램을 실행 전에 어떻게 검사할 수 있는지, 그리고 성공한 검사를 규칙으로 어떻게 정당화할 수 있는지 묻는다. 그 답으로 Lean 안에서 언어를 만들고, 규칙을 귀납 정의로 적고, 규칙이 보장하는 것을 증명한다.

책은 3부 9장이고, 신호 판독기라는 예 하나가 모든 장을 거치며 자란다. 1부(1–3장)는 단순한 언어를 실행하고 타입을 붙인다. 한 걸음 의미론과 결정성, 함수와 포획을 피하는 치환, 타입 안전성을 다룬다. 2부(4–7장)는 타입이 값에 의존하게 한다. 타입 안의 계산과 우주, 의존 함수, 의존 쌍, 동일성과 수송을 다룬다. 3부(8–9장)는 규칙을 양방향 검사기로 바꾸고, 검사기의 성공 응답이 모두 유도라는 것을 증명한다.

프로그래밍 경험은 있되 증명은 처음인 독자를 대상으로 한다. Lean은 1장부터 소개하며 Lean 핵심 라이브러리만 쓰고, 각 Lean 구성 요소는 처음 쓰는 장에서 설명한다. 함께 읽을 주교재는 Samuel Mimram의 _Program = Proof_와 _The Hitchhiker's Guide to Logical Verification_이다. 각 장이 인용하는 모든 저작과 절·쪽 링크, 이용 조건은 [원서와 이용 조건](sources/index.html)에 정리했다. 이 책의 본문은 CC BY 4.0, 모든 Lean 블록과 연습 파일을 포함한 코드는 Apache License 2.0으로 이용할 수 있다.

*이 책을 읽는 방법.* 장은 순서대로 읽는다. 각 장은 앞 장의 정의와 결과 위에 선다. 장은 *이 장에서 새로 나온 Lean 구성 요소*로 끝나며, 그 장이 소개한 Lean 기능을 모아 둔다. 연습 시트, 과제 시트, 해답은 장 아래 패널에 있는 별도의 Lean 파일이다. 연습은 그 장의 계산과 증명을 손에 익히고, 과제는 언어를 확장하며, 해답은 같은 명제를 증명한다. [영한 용어집](glossary/index.html)에서 전문 용어의 한국어 표기를 찾을 수 있다.

오프라인에서 실습하려면 [elan](https://lean-lang.org/install/)으로 Lean을 설치하고 `leanprover/lean4:v4.36.0` 툴체인을 쓴다. 각 시트는 필요한 정의를 모두 담은 독립 파일이므로 `lean`으로 바로 검사할 수 있다. 직접 증명할 명제는 `sorry`로 비어 있으므로, `lean`은 그 자리마다 “declaration uses 'sorry'” 경고와 함께 성공한다. 그런 경고가 남지 않고 오류도 없으면 그 시트를 다 푼 것이다.

[1장](chapter-01/index.html)에서는 신호를 읽는 회로에서 출발해, 그 회로의 다음 걸음이 왜 언제나 하나로 정해지는지 묻는다.

{include 1 DTBook.Translations.Ch01}

{include 1 DTBook.Translations.Ch02}

{include 1 DTBook.Translations.Ch03}

{include 1 DTBook.Translations.Ch04}

{include 1 DTBook.Translations.Ch05}

{include 1 DTBook.Translations.Ch06}

{include 1 DTBook.Translations.Ch07}

{include 1 DTBook.Translations.Ch08}

{include 1 DTBook.Translations.Ch09}

{include 1 DTBook.Glossary}

{include 1 DTBook.Sources}
