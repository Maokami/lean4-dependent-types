def nextTray (filled : Nat) : Nat := filled + 2
def fits (filled : Nat) : Bool := decide (nextTray filled ≤ 8)
#check nextTray 7
#eval nextTray 7
#check fits 7
#eval fits 7
example : nextTray 7 = 9 := rfl
example : fits 7 = false := rfl
