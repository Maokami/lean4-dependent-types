-- English SHA-256: fbb047b00cae4c370894092f2734e1decf48035670fbb5cbdac3207357637b94
-- Terminology SHA-256: f729ec95a1903cddf6bbb83e7b7a84cc2df4ef490b149a7bfff3a310f6cf41c1
import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "양방향 타입 검사" =>
%%%
tag := "ch29"
file := "chapter-29"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch29-s1"
number := false
%%%

규칙을 어떤 순서로 적용하면 사람이 유도를 고르지 않고도 기계가 판단을 내릴 수 있는가?

이 장은 타입 판단을 타입을 돌려주는 합성과 기대 타입에 맞는지 보는 검사로 나누고, 타입 주석을 더한다. 타입을 머리가 곱을 드러낼 때까지 줄이고, 두 타입을 비교하면서 변환의 증거를 남긴다.

검사기는 예산을 받고 세 응답을 돌려주는 Lean 함수다. 세 응답은 성공, 불일치, 예산 소진이다. 판독기에서 검사기를 따라가고, 비교가 성공하면 변환 증거가 나온다는 것을 증명한다.

검사기의 성공이 4–7장 규칙의 유도를 준다는 보증은 아직 없다. 9장이 그것을 증명한다.
