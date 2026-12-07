def stamps := #v[11, 23, 47]
def readStamp {n : Nat} (row : Vector Nat n) (pos : Fin n) := row.get pos

-- 채점에 사용할 이름은 lastSlot, longer, newLast다.
-- 길이 3에서 마지막 위치의 val과 증명을 채우고 그 칸을 읽는다.
-- def lastSlot : Fin 3 := ⟨_, by decide⟩
-- #eval readStamp stamps lastSlot

-- 같은 방식으로 바로 다음 위치를 만들고 진단을 기록한다.
-- 새 벡터 stamps.push 59의 타입을 확인한다.
-- 같은 위치 숫자를 새 길이의 Fin으로 만들어 추가된 칸을 읽는다.

-- 확인 문제 · 길이가 4가 된 뒤 위치 2를 다시 읽으면 어떤 값인가?
-- longer를 정의한 뒤 아래 두 줄의 주석을 풀고 증명한다.
-- theorem previousLast : readStamp longer ⟨2, by decide⟩ = 47 := by
--   skip
