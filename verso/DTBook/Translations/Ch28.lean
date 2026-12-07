-- English SHA-256: d687bb9ab599528be3e84d151c7ada47a16b2beafe9b0ee07818aac54a9e7a46
-- Terminology SHA-256: 14e8df48fe8a1eb349a241c75e08f3b0b74435710e0b05a91bdcf88ecc62ca84
import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "동일성과 수송" =>
%%%
tag := "ch28"
file := "chapter-28"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch28-s1"
number := false
%%%

프로그램이 두 모드가 같다는 증거를 받으면 한 모드의 응답을 다른 모드에 어떻게 전달하는가?

이 장은 동일성 타입, 반사성, 가족을 따라가는 수송과 그 계산 규칙을 더한다. 같음의 증거는 프로그램이 주고받는 값이 된다. 검사기가 계산으로 알아보는 변환과는 다르다.

저장한 응답을 다른 이름의 모드로 옮길 수 있음을 증명하고, 규칙을 Lean으로 쓰고, Lean의 등식과 다시 쓰기와 비교한다. 한 절은 네 가지 같음을 누가 확인하는가로 가른다.

지금까지 모든 판단을 손으로 내렸다. 3부에서는 프로그램이 판단을 내린다.
