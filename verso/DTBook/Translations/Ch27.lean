-- English SHA-256: ddf76570afbc885808e3e38bc8119a34c646eb35b51c8e25d5a919588c87307b
-- Terminology SHA-256: fe7cfed5b427c84d9e0738d28fe660398f00d343f586d54682205b54c0eef0ff
import VersoManual
import DTBook.Lang.DepMeta
open Verso.Genre Manual

#doc (Manual) "의존 쌍" =>
%%%
tag := "ch27"
file := "chapter-27"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch27-s1"
number := false
%%%

어느 호출에서 왔는지 모르는 응답을 꺼낼 때, 그 응답의 타입은 어디서 얻는가?

이 장은 모드와 응답을 의존 쌍에 함께 저장한다. 의존 쌍에서는 첫 성분이 둘째 성분의 타입을 정한다. 쌍과 두 사영, 그 계산 규칙을 정한다.

패킷 소비 함수가 패킷에서 Bool로 가는 타입을 가짐을 증명하고, 규칙을 Lean으로 쓰고, Lean 자신의 의존 쌍과 비교한다. 벡터와 범위가 있는 위치의 응용으로 값이 둘보다 많은 태그를 보인다.

응답은 같은 이름의 같은 모드로만 옮길 수 있다. 7장은 두 모드가 같다는 증거를 따라 응답을 옮긴다.
