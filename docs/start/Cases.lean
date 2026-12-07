variable {Seal Barcode Signed : Prop}

-- 봉인 증빙의 이름으로 mark를 쓸 수 있다. 소문자 seal은 예약어다.
theorem acceptRecord (record : Seal ∧ (Barcode ∨ Signed)) (stamp : Barcode → Signed) :
    Seal ∧ Signed := by
  skip

-- 확인 문제 · 서명으로 접수한 기록에서도 바코드 증빙이 필요한가?
theorem signedReceipt (s : Seal) (sig : Signed) (stamp : Barcode → Signed) : Signed := by
  skip
