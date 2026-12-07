-- English SHA-256: a3bf0ee2e13494e123f025d27a6302c2e1e1aecc21a6790b00f689174827266b
-- Terminology SHA-256: 6c01aa67d5ea4d89e22d0f02f75cf2601ebae0e62394d1bd2a1b5071ee1f694c
import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "검사기의 건전성" =>
%%%
tag := "ch30"
file := "chapter-30"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch30-s1"
number := false
%%%

어떤 항에서 검사기가 성공하면 사람이 규칙만으로 같은 타입을 유도할 수 있는가?

이 장은 합성과 검사의 건전성을 진술한다. 성공하면 적형 문맥과 유도가 나오고, 검사에서는 분류된 기대 타입도 나온다. 적용 경우를 조립하는데, 여기서 검사기는 도착 곱 자체가 타입임도 보여야 한다.

증명은 예산에 대한 귀납으로 검사기의 정의를 따라간다. 판독기에 대한 검사기의 성공에서 5장이 손으로 그린 유도를 되찾는다.

건전성은 한 방향이다. 거부는 유도가 없다는 증명이 아니며, 완전성은 이 책의 범위를 넘는다.
