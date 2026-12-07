-- English SHA-256: 70262faa016844bfe9f6c6f08d8fe8c66cc3cc1e50c0836df7f239de6dd056af
-- Terminology SHA-256: 669fbc24c94b8b0def04f41cf34bc68588ab231ab56c92ff10c043b66e784a05
import VersoManual
import DTBook.Lang.SimpleMeta
open Verso.Genre Manual

#doc (Manual) "함수와 치환" =>
%%%
tag := "ch23"
file := "chapter-23"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch23-s1"
number := false
%%%

함수를 호출할 때 어떻게 해야 안쪽 함수가 바깥 입력을 가로채지 않는가? 그 함수에는 어떤 타입을 주는가?

이 장은 회로의 입력에 이름을 주어 입력 단자를 만든다. 변수는 de Bruijn 인덱스로 쓰고, 추상화와 적용, 그리고 묶인 변수를 값으로 바꾸는 값 호출 β를 정한다. 이름 바꾸기와 동시 치환은 구조적 재귀로 정의한다. 바인더 아래에서 치환을 올리지 않으면 생기는 포획도 보인다.

이어서 함수에 단순 타입을 주고, 치환이 타입을 보존함을 증명한다. 먼저 이름 바꾸기에 대해, 다음에 알맞은 타입의 항을 보내는 모든 치환에 대해 증명한다. 1장의 결정성은 새 규칙까지 넓힌다.

타입 판단과 실행은 아직 따로 있다. 실행 중에도 타입이 지켜지는지는 3장의 질문이다.
