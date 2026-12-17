import DTBook.Translations.Ch11

/-! # 11장 · 연습 -/

namespace Dep.Ch11Sheets
open Check

def fork11 : E := .ite (.lit true) (.ann .tt .unit) .tt

def left11 : E := .ann .tt .unit

def right11 : E := .ite (.lit true) .tt .tt

/-! ## 11.1

먼저 조건식을 뿌리에서 줄이고, 다른 경로에서는 참 가지의 주석만 지운다. 두 걸음과 tt에서 만나는 두 경로를 직접 적는다. -/

theorem forkLeft11 : Par fork11 left11 := sorry

theorem forkRight11 : Par fork11 right11 := sorry

theorem forkJoin11 : ParStar left11 .tt ∧ ParStar right11 .tt := sorry

/-! ## 11.2

두 응답 타입을 각각 줄인다. 불 타입과 얻은 곱 타입을 머리 분리로 구별한 뒤, 계산 등식을 따라 원래 두 타입으로 돌아간다. -/

theorem replyHeads11 (h : Conv .bool (arr .bool .bool)) : False := sorry

theorem repliesDifferent11 : ¬ Conv (T (.lit true)) (T (.lit false)) := sorry

/-! ## 11.3

정준형 표에서 불 타입, 곱 타입, 자연수의 행을 채운다. 값에 주어진 타입 A에는 변환이 필요할 수 있다. -/

theorem boolValue11 (h : Has [] t A) (v : Value t) (c : Conv A .bool) :
    ∃ b, t = .lit b := sorry

theorem functionValue11 (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    ∃ b, t = .lam b := sorry

theorem natValue11 (h : Has [] t A) (v : Value t) (c : Conv A .nat) :
    t = .zero ∨ ∃ k, t = .succ k ∧ Value k := sorry

/-! ## 11.4

9장의 분류되지 않는 목표로 돌아간다. 유도가 있으면 따라오는 변환을 얻고 분리로 모순을 보인다. -/

theorem badTarget11 : ¬ Has [] (.lit true) (.ite (.lit true) .bool (.lit true)) := sorry

end Dep.Ch11Sheets
