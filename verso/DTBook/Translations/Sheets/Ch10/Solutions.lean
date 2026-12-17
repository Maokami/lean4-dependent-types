import DTBook.Translations.Ch10

/-! # 10장 · 해답

각 선언의 해답이다. -/

namespace Dep.Ch10Sheets
open NatExamples Check

/-! ## 10.1

후속자 등식 세 번이 각각 후속자 두 개를 더한다. 마지막 영은 영 등식에서 얻는다. -/

theorem doubleThree : Conv (.app double (num 3)) (num 6) := by
  refine .trans .beta (.trans .natrecSucc (.succ (.succ ?_)))
  refine .trans .natrecSucc (.succ (.succ ?_))
  exact .trans .natrecSucc (.succ (.succ .natrecZero))

/-! ## 10.2

단계는 재귀 결과를 쓰지 않으므로 #1을 읽는다. -/

def pred10 (t : E) : E := .natrec .nat .zero (.var 1) t

theorem predZero10 : Conv (pred10 .zero) .zero := .natrecZero

theorem predSucc10 (t : E) : Conv (pred10 (.succ t)) t := .natrecSucc

/-! ## 10.3

검사기는 두 성분을 검사할 때 Tuple 1을 Bool × Unit으로 계산한다. -/

def trueReply10 : E := .pair (.lit true) .tt

theorem trueReplyShape10 : trueReply10 = .pair (.lit true) .tt := rfl

theorem trueReplyTyped10 : Has [] trueReply10 (Tuple (num 1)) := (check_sound (fuel := 16) rfl).2.2

/-! ## 10.4

If-False가 빈 타입을 드러내므로 제거 규칙의 전제를 얻는다. -/

def fromFalse10 : E := .lam (.absurd .bool (.var 0))

theorem fromFalseChecked10 :
    check 16 [] fromFalse10 (arr (IsTrue (.lit false)) .bool) = .ok () := rfl

/-! ## 10.5

규칙 선택은 둘째 인자가 정한다. 그 자리가 변수이면 머리는 그대로이며 가족은 그 변수에서의 동일성을 말한다. -/

theorem rightZero10 (n : E) : Conv (plus n .zero) n := .natrecZero

def leftZeroProof10 : E := .lam (.natrec motive (.refl .zero) zstep (.var 0))

theorem leftZeroChecked10 : check 17 [] leftZeroProof10 (.pi .nat motive) = .ok () := rfl

def predForCancel (t : E) : E := .natrec .nat .zero (.var 1) t

def cancelSuccType : E :=
  .pi .nat (.pi .nat (.pi (.id .nat (.succ (.var 1)) (.succ (.var 0)))
    (.id .nat (.var 2) (.var 1))))

/-! ## 10.6

가족 안에서 z는 #0이고 a는 #3이다. 앞수 등식으로 두 끝점을 필요한 끝점으로 바꾼다. -/

def cancelSucc10 : E := .lam (.lam (.lam (.transport
    (.id .nat (predForCancel (.succ (.var 3))) (predForCancel (.var 0)))
    (.var 0) (.refl (predForCancel (.succ (.var 2)))))))

theorem cancelSuccChecked10 : check 64 [] cancelSucc10 cancelSuccType = .ok () := rfl

theorem cancelSuccTyped10 : Has [] cancelSucc10 cancelSuccType := (check_sound cancelSuccChecked10).2.2

/-! ## 10.7

첫 실행은 한도를 소진한다. 마지막 실행은 불 타입 가정을 두고 람다 안으로 들어간 뒤 비교에 실패한다. -/

theorem doubleBudgetNine10 : check 9 [] double (arr .nat .nat) = .exhausted := rfl

theorem doubleBudgetTen10 : check 10 [] double (arr .nat .nat) = .ok () := rfl

theorem doubleWrongDomain10 : check 10 [] double (arr .bool .nat) = .mismatch := rfl

end Dep.Ch10Sheets
