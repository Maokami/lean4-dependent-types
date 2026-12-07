-- English SHA-256: 4f1919ba78588af0ed17c2a0a11704fea11e15e3de65e068bba562792540499a
-- Terminology SHA-256: ac12a41f9a990b8588a1b2ffc2c75f4a8f6ec7fce5422c6fb5efd620ac1bc6f1
import VersoManual
import DTBook.Lang.SimpleMeta
open Verso.Genre Manual

#doc (Manual) "한 걸음 의미론" =>
%%%
tag := "ch22"
file := "chapter-22"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch22-s1"
number := false
%%%

중첩된 회로가 한 걸음 갈 때 다음 식은 왜 하나로 정해지는가?

이 장은 신호 판독기의 첫 회로, 곧 조건 자리에 다시 조건식이 들어간 조건식을 읽는다. 한 걸음 계산은 세 규칙으로 정한다. 조건이 리터럴이면 고른 가지로 가고, 조건이 한 걸음 가면 그 걸음을 조건식 전체로 올린다.

걸음마다 유도를 그리고, 규칙을 Lean의 귀납 술어로 쓰고, 첫 유도에 대한 귀납으로 한 걸음 계산이 결정적임을 증명한다. Lean은 여기서 처음부터 가르친다. 귀납 타입, 정리, 첫 전술들이다.

장은 규칙이 멈추는 곳에서 끝난다. 함수를 입력에 적용하는 식에는 아직 규칙이 없고, 2장이 거기서 시작한다.
