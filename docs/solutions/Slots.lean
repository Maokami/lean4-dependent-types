def stamps := #v[11, 23, 47]
def readStamp {n : Nat} (row : Vector Nat n) (pos : Fin n) := row.get pos
def lastSlot : Fin 3 := ⟨2, by decide⟩
#eval readStamp stamps lastSlot
def longer := stamps.push 59
#check longer
def newLast : Fin 4 := ⟨3, by decide⟩
#eval readStamp longer newLast
example : readStamp stamps lastSlot = 47 := rfl
example : readStamp longer newLast = 59 := rfl

theorem previousLast : readStamp longer ⟨2, by decide⟩ = 47 :=
  rfl
