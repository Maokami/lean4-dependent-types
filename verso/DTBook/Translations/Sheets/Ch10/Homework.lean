import DTBook.Translations.Ch10

/-! # 10장 · 과제

아래 빈칸을 채운다. -/

namespace Dep.Ch10Sheets
open NatExamples Check

/-! ## 10.5

n을 변수로 둔 채 n + 0의 변환을 적는다. 같은 논증으로 변수에서 0 + n이 계산되지 않는 이유를 설명한다. 가족, 영의 경우, 두 변수를 묶는 단계로 귀납 증명을 다시 만들고 검사한다. -/

theorem rightZero10 (n : E) : Conv (plus n .zero) n := sorry

def leftZeroProof10 : E := sorry

theorem leftZeroChecked10 : check 17 [] leftZeroProof10 (.pi .nat motive) = .ok () := sorry

def predForCancel (t : E) : E := .natrec .nat .zero (.var 1) t

def cancelSuccType : E :=
  .pi .nat (.pi .nat (.pi (.id .nat (.succ (.var 1)) (.succ (.var 0)))
    (.id .nat (.var 2) (.var 1))))

/-! ## 10.6

a, b와 두 후속자의 동일성 증거 아래에서 가족 z ↦ Id Nat (pred (succ a)) (pred z)를 따라 반사성 증명을 수송한다. 람다 항을 쓰고 검사해 타이핑 유도를 얻는다. 수송 가족에 들어갈 때 a의 지표가 어떻게 밀리는지 표시한다. -/

def cancelSucc10 : E := sorry

theorem cancelSuccChecked10 : check 64 [] cancelSucc10 cancelSuccType = .ok () := sorry

theorem cancelSuccTyped10 : Has [] cancelSucc10 cancelSuccType := sorry

/-! ## 10.7

계산 전에 한도 9와 10의 결과를 예측한다. 한도 10에서 목표를 Bool → Nat으로 바꾼다. 어떤 결과가 한도 소진이고 어떤 결과가 검사 불일치인지 설명한다. -/

theorem doubleBudgetNine10 : check 9 [] double (arr .nat .nat) = .exhausted := sorry

theorem doubleBudgetTen10 : check 10 [] double (arr .nat .nat) = .ok () := sorry

theorem doubleWrongDomain10 : check 10 [] double (arr .bool .nat) = .mismatch := sorry

end Dep.Ch10Sheets
