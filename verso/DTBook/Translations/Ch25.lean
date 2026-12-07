-- English SHA-256: 433786d4b1111fbc0a4796b51574770229b6b60040ade11b8691148a03e55fac
-- Terminology SHA-256: ac12a41f9a990b8588a1b2ffc2c75f4a8f6ec7fce5422c6fb5efd620ac1bc6f1
import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "타입 안의 계산" =>
%%%
tag := "ch25"
file := "chapter-25"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch25-s1"
number := false
%%%

어느 모드인지 아직 몰라도 판독기가 돌려줄 값의 타입을 써 둘 수 있는가?

이 장은 항과 타입을 한 문법에 넣고, 우주와 적형 문맥을 더하고, 변환을 정의한다. 변환은 계산 규칙을 포함하는 가장 작은 합동 동치 관계다. 변환이 있으면 조건식으로 두 타입 중 하나를 고를 수 있다.

Bool 타입의 모든 조건에 대해 응답 타입의 가족이 타입임을 증명하고, 두 리터럴에서 그 가족을 계산한다. 또 1부의 모든 유도가 새 문법의 유도로 옮겨진다는 것을 증명해 앞의 예를 버리지 않는다. 한 절은 세 가지 같음을 가른다. 구문 트리에 대한 Lean의 등식, 변환, Lean의 정의상 같음이다.

이제 타입은 고를 수 있지만 고른 타입의 값을 돌려주는 항은 아직 없다. 5장이 그 항을 만든다.
