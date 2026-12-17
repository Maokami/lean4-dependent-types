import DTBook.Translations.Ch10

/-! # 10장 · 연습

아래 빈칸을 채운다. -/

namespace Dep.Ch10Sheets
open NatExamples Check

/-! ## 10.1

double 3을 손으로 줄인다. β 걸음과 제거 규칙을 적용하는 모든 걸음을 적고, 후속자 안에서 계산할 때 쓴 합동도 표시한다. 그 뒤 변환 유도를 적는다. -/

theorem doubleThree : Conv (.app double (num 3)) (num 6) := sorry

/-! ## 10.2

제거자로 앞수 함수를 정의한다. 영에서는 영을 돌려준다. 후속자에서는 앞수 자체를 고르고, 작성한 정의가 두 계산 등식을 만족함을 증명한다. -/

def pred10 (t : E) : E := sorry

theorem predZero10 : Conv (pred10 .zero) .zero := sorry

theorem predSucc10 (t : E) : Conv (pred10 (.succ t)) t := sorry

/-! ## 10.3

참 응답 하나를 담는 값을 적고 타입을 유도한다. 먼저 Tuple 1을 계산한다. Σ-Intro와 변환을 쓰거나, 검사에 성공한 뒤 건전성으로 유도를 얻는다. -/

def trueReply10 : E := sorry

theorem trueReplyShape10 : trueReply10 = .pair (.lit true) .tt := sorry

theorem trueReplyTyped10 : Has [] trueReply10 (Tuple (num 1)) := sorry

/-! ## 10.4

IsTrue false를 계산한다. 이 타입의 증거를 가정하는 함수에서 빈 타입 제거로 불 값을 돌려준다. 본체를 적고 검사기로 결과를 확인한다. -/

def fromFalse10 : E := sorry

theorem fromFalseChecked10 :
    check 16 [] fromFalse10 (arr (IsTrue (.lit false)) .bool) = .ok () := sorry

end Dep.Ch10Sheets
