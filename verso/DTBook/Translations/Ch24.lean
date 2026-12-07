-- English SHA-256: d6ffa031d3d17ec9dfb058e59b68ea8600ed66dc58b199d695b81c435a46cf74
-- Terminology SHA-256: 4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945
import VersoManual
import DTBook.Lang.SimpleMeta
open Verso.Genre Manual

#doc (Manual) "타입 안전성" =>
%%%
tag := "ch24"
file := "chapter-24"
number := false
%%%

새 판의 이 장은 집필 중이다. 원고가 이 쪽을 대신하기 전까지 아래에 장이 담을 내용을 적어 둔다.

# 이 장의 계획
%%%
tag := "ch24-s1"
number := false
%%%

타입 검사를 통과한 닫힌 프로그램은 실행 중에 막히지 않는가?

이 장은 막힌 항과 값을 구별하고, 지역 이름을 적용된 추상화의 약기로 도입하고, 실행 경로를 따라 모든 중간 식의 타입을 추적한다.

정준형 보조정리, 진행과 보존, 그리고 따름정리인 안전성을 증명한다. 닫히고 타입이 있는 항에서 도달한 어느 항도 막히지 않는다. Lean 절은 논리합과 존재의 제거, 그리고 이 증명들에 필요한 전술을 설명한다.

안전성은 값에 도달한다고 말하지 않는다. 또 두 가지가 같은 타입이어야 한다는 규칙은 판독기의 두 모드를 금지한다. 이 제약이 2부를 연다.
