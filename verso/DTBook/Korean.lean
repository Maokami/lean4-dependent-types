import DTBook.Translations.Ch01
import DTBook.Translations.Ch02
import DTBook.Translations.Ch03
import DTBook.Translations.Ch04
import DTBook.Translations.Ch05
import DTBook.Translations.Ch06
import DTBook.Translations.Ch07
import DTBook.Translations.Ch08
import DTBook.Translations.Ch09
import DTBook.Translations.Ch10
import DTBook.Translations.Ch11
import DTBook.Translations.Ch12
import DTBook.Translations.Ch13
import DTBook.Translations.Ch14
import DTBook.Translations.Ch15
import DTBook.Translations.Ch16
import DTBook.Translations.Ch17
import DTBook.Translations.Ch18
import DTBook.Translations.Ch19
import DTBook.Translations.Ch20
import DTBook.Translations.Ch21
import DTBook.Translations.Ch22
import DTBook.Translations.Ch23
import DTBook.Translations.Ch24
import DTBook.Translations.Ch25
import DTBook.Translations.Ch26
import DTBook.Translations.Ch27
import DTBook.Translations.Ch28
import DTBook.Translations.Ch29
import DTBook.Translations.Ch30
import DTBook.Glossary
import DTBook.Sources

-- The complete Korean edition, rendered by MainKo.lean. Its preface mirrors Translations/home.html.
open Verso.Genre Manual

#doc (Manual) "Lean 4 실습집 · 명세에서 증명까지" =>
%%%
shortTitle := "명세에서 증명까지"
tag := "dt-book-ko"
%%%

소포 스캔 기록을 읽고 그 소포를 출고해도 되는지 판단하는 프로그램은 하나의 약속을 한다. Lean에서는 그 약속을 함수의 타입으로 적고, 그 타입에 맞는 항을 만든다. 그 항이 곧 약속이 지켜진다는 증명이다. [6장](chapter-06/index.html)까지 읽으면 외부에서 받은 위치의 도장을 읽는 검사기를 작성하고, 범위 안의 요청은 반드시 성공하는지, 성공한 답이 요청한 위치와 같은지, 검사기가 정확히 언제 실패하는지를 모든 입력에 대해 증명한다.

책의 후반부에서는 Lean을 다른 언어를 기술하는 언어로 쓴다. 작은 객체언어의 문법과 규칙을 정의하고 그 언어의 평가, 바인딩, 타입에 관한 성질을 증명한다. 7–14장은 평가, 치환, 타입 안전성, 주석을 이용한 타입 추론, 정규화, 다형성을 다룬다. 15–20장은 의존 곱과 우주를 더하고, 작은 코어 타입 검사기를 만든 뒤 그 검사기의 성공 응답이 건전함을 증명하며 끝난다. 21장은 값에 관한 보충이다.

프로그래밍 경험, 가능하면 타입이 있는 함수형 언어의 경험이 있는 독자를 대상으로 한다. 증명과 Lean은 처음부터 소개하며 Lean 핵심 라이브러리만 사용한다. 함께 읽을 주교재는 Samuel Mimram의 _Program = Proof_이고, Pierce의 _Types and Programming Languages_, Nederpelt와 Geuvers의 _Type Theory and Formal Proof_, _The Little Typer_는 각 장이 안내하는 대목에서 참고한다. 판본, 쪽 링크, 이용 조건은 [원서와 이용 조건](sources/index.html)에 정리했다.

*이 책을 읽는 방법.* 1–6장은 하나로 이어지므로 순서대로 읽는다. 각 장은 세 절로 끝난다. *연습문제*는 문제를 말과 Lean으로 제시하고 접힌 힌트를 붙이며, 이 장과 이 장이 기대는 앞 장의 정의를 담은 시작 파일로 브라우저의 Lean 편집기를 연다. *해답과 더 읽을거리*는 같은 명제의 완전한 증명을 보여 주므로 연습문제를 먼저 풀어 본다. *출처와 형식화*는 각 정의와 연습문제의 출처와 책의 빌드가 Lean으로 검사하는 범위를 밝힌다. [영한 용어집](glossary/index.html)에서 전문 용어의 한국어 표기를 찾을 수 있다.

오프라인에서 실습하려면 [elan](https://lean-lang.org/install/)으로 Lean을 설치하고 `leanprover/lean4:v4.36.0` 툴체인을 쓴다. 각 장의 시작 파일은 연습문제에서 내려받아 `lean`으로 검사할 수 있다. 첫 오류가 나는 곳이 직접 증명할 첫 명제다.

[1장](chapter-01/index.html)에서는 출고 규칙을 Lean 명제로 적고 같은 명제를 항과 전술로 한 번씩 증명하며 시작한다.

{include 1 DTBook.Translations.Ch01}

{include 1 DTBook.Translations.Ch02}

{include 1 DTBook.Translations.Ch03}

{include 1 DTBook.Translations.Ch04}

{include 1 DTBook.Translations.Ch05}

{include 1 DTBook.Translations.Ch06}

{include 1 DTBook.Translations.Ch07}

{include 1 DTBook.Translations.Ch08}

{include 1 DTBook.Translations.Ch09}

{include 1 DTBook.Translations.Ch10}

{include 1 DTBook.Translations.Ch11}

{include 1 DTBook.Translations.Ch12}

{include 1 DTBook.Translations.Ch13}

{include 1 DTBook.Translations.Ch14}

{include 1 DTBook.Translations.Ch15}

{include 1 DTBook.Translations.Ch16}

{include 1 DTBook.Translations.Ch17}

{include 1 DTBook.Translations.Ch18}

{include 1 DTBook.Translations.Ch19}

{include 1 DTBook.Translations.Ch20}

{include 1 DTBook.Translations.Ch21}

{include 1 DTBook.Translations.Ch22}

{include 1 DTBook.Translations.Ch23}

{include 1 DTBook.Translations.Ch24}

{include 1 DTBook.Translations.Ch25}

{include 1 DTBook.Translations.Ch26}

{include 1 DTBook.Translations.Ch27}

{include 1 DTBook.Translations.Ch28}

{include 1 DTBook.Translations.Ch29}

{include 1 DTBook.Translations.Ch30}

{include 1 DTBook.Glossary}

{include 1 DTBook.Sources}
