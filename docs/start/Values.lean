def nextTray (filled : Nat) : Nat := filled + 2
def fits (filled : Nat) : Bool := decide (nextTray filled ≤ 8)

-- 실행 전에 두 식의 타입과 값을 여기에 기록한다.
-- nextTray 7 :
-- fits 7 :
-- 각 식에 대해 #check와 #eval을 한 줄씩 추가한다.

-- 마지막 실험: fits 7을 Nat 타입의 이름으로 정의해 본다.
-- 진단을 기록한 뒤 그 줄을 다시 주석 처리한다.
