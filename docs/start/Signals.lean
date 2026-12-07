namespace Signals

inductive Term where
  | lit (b : Bool)
  | gate (test yes no : Term)
  deriving DecidableEq, Repr

inductive Step : Term → Term → Prop where
  | yes : Step (.gate (.lit true) y n) y
  | no : Step (.gate (.lit false) y n) n
  | test : Step c d → Step (.gate c y n) (.gate d y n)

def probe := Term.gate (.gate (.lit false) (.lit false) (.lit true)) (.lit false) (.lit true)
def middle := Term.gate (.lit true) (.lit false) (.lit true)

theorem firstTick : Step probe middle := by
  skip

theorem lastTick : Step middle (.lit false) := by
  skip

theorem literalStops {b u} : ¬ Step (.lit b) u := by
  skip

theorem noShortcut : ¬ Step probe (.lit false) := by
  skip

theorem deterministic {t u v} (left : Step t u) (right : Step t v) : u = v := by
  skip

-- 확인 문제 · probe에서 한 걸음으로 갈 수 있는 임의의 u는 middle과 어떤 관계인가?
theorem firstTarget (h : Step probe u) : u = middle := by
  skip

end Signals
