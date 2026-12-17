import DTBook.Disclosure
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
import DTBook.Translations.Ch10
import DTBook.Translations.Ch11

-- The complete Korean manuscript, rendered by MainKo.lean. Its preface mirrors Translations/home.html.
open Verso.Genre Manual

#doc (Manual) "만들며 배우는 의존 타입: 단순 타입 언어에서 검증된 타입 검사기까지" =>
%%%
shortTitle := "만들며 배우는 의존 타입"
tag := "dt-book-ko"
%%%

신호 판독기는 한 모드에서는 불 값을 돌려주고, 다른 모드에서는 함수를 돌려준다. 응답의 타입이 입력에 따라 달라지는 호출을 실행 전에 검사할 수 있을까? Lean으로 판독기의 언어를 만들고, 검사 성공이 무엇을 보장하는지 증명한다.

:::firstExercise
*시트를 연다.* [elan](https://lean-lang.org/install/)을 설치한다. `chapter-01-exercise.lean`을 내려받아 Lean 편집기나 텍스트 편집기로 연다. 내려받은 폴더에서 `elan run leanprover/lean4:v4.36.0 lean chapter-01-exercise.lean`을 실행한다. 처음 실행할 때 elan이 도구를 내려받을 수 있다.

*연습 1.1을 푼다.* `composeTerm`을 찾는다. `a : A`, `f : A → B`, `g : B → C`가 주어졌을 때 `g`에는 무엇을 넘겨야 할까? [1.4절](chapter-01/index.html#ch01-v2-s10)을 참고해 이 선언의 `sorry`를 증명항으로 바꾸고 명령을 다시 실행한다.

*결과를 읽는다.* `composeTerm`에서 `sorry`를 쓴다는 경고가 사라져야 한다. 아직 풀지 않은 문제의 경고는 남는다. 일부러 `g a`라고 써 보면 `g`가 `B`를 요구하는데 `a`의 타입은 `A`라는 오류가 뜬다. 확인한 뒤 증명을 복구한다.
:::

프로그래밍 경험이 있는 독자를 대상으로 하며 증명은 필요한 자리에서 소개한다. Lean이 처음이라면 [1장의 스위치 두 개](chapter-01/index.html#ch01-v2-s1)에서 시작해 [규칙을 귀납 술어로 쓰는 법](chapter-01/index.html#ch01-v2-s4)과 [증명을 만드는 법](chapter-01/index.html#ch01-v2-s5)을 읽는다. Lean에 익숙하다면 [두 걸음을 손으로 계산](chapter-01/index.html#ch01-v2-s3)하고 1–3장의 단순 언어를 훑은 뒤 [4장의 계산하는 타입](chapter-04/index.html#ch04-v2-s1)으로 넘어간다.

불 회로였던 판독기를 모드에 따라 결과 타입이 달라지는 함수로 키운다. 이어 모드와 응답을 한데 담고, 동일성의 증거를 써서 같은 모드를 가리키는 두 이름 사이에서 응답을 옮긴다. 8장과 9장은 검사기를 만들고 성공 응답에서 유도를 얻는다. [10장](chapter-10/index.html)에서는 개수와 길이 색인 응답열을 다루고 귀납 증명을 만든다.

단순 언어에서는 진행·보존·안전성과 닫힌 적형 항의 약정규화를 증명한다. [11장](chapter-11/index.html)은 의존 언어의 합류성과 실행 안전성을 증명한다. 검사에 성공한 닫힌 항은 유한한 실행 뒤 막히지 않는다. 완료된 비교는 변환 불가능성을 판정할 수 있다. [보증 지도](chapter-09/index.html#ch09-v2-s7)에서 각 근거와 의존 언어의 적형 프로그램이 종료하는지 등 남은 질문을 확인할 수 있다.

Codespaces에서 열리는 첫 파일은 영어 시트 `learn/DTBook/Sheets/Ch01/Exercise.lean`이다. 한국어 시트는 `learn/DTBook/Translations/Sheets/Ch01/Exercise.lean`에서 연다. 함께 읽을 교재와 이용 조건은 [원서와 이용 조건](sources/index.html)에 있다. [1장에서 질문하거나 정정을 제안할 수 있다](chapter-01/index.html#study-together).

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

{include 1 DTBook.Glossary}

{include 1 DTBook.Sources}
