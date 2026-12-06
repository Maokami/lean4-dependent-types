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
  exact .test .no

theorem lastTick : Step middle (.lit false) := by
  exact .yes

theorem literalStops {b u} : ¬ Step (.lit b) u := by
  intro h
  cases h

theorem noShortcut : ¬ Step probe (.lit false) := by
  intro h
  cases h

theorem deterministic {t u v} (left : Step t u) (right : Step t v) : u = v := by
  induction left generalizing v with
  | yes =>
    cases right with
    | yes => rfl
    | test h => exact (literalStops h).elim
  | no =>
    cases right with
    | no => rfl
    | test h => exact (literalStops h).elim
  | test h ih =>
    cases right with
    | yes => exact (literalStops h).elim
    | no => exact (literalStops h).elim
    | test k => rw [ih k]

theorem firstTarget (h : Step probe u) : u = middle :=
  deterministic h firstTick

end Signals
