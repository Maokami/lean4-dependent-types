import Transport
namespace Workbook

inductive Value : Tm → Prop where
  | lit : Value (.lit b)
  | lam : Value (.lam A b)

inductive Step : Tm → Tm → Prop where
  | yes : Step (.gate (.lit true) y n) y
  | no : Step (.gate (.lit false) y n) n
  | test : Step c d → Step (.gate c y n) (.gate d y n)
  | fn : Step f g → Step (.app f a) (.app g a)
  | arg : Value f → Step a b → Step (.app f a) (.app f b)
  | beta : Value a → Step (.app (.lam A b) a) (subst (plug a) b)

inductive Steps : Tm → Tm → Prop where
  | refl : Steps t t
  | next : Step t u → Steps u v → Steps t v

theorem progressAux (t : HasType Γ e A) (closed : Γ = []) :
    Value e ∨ ∃ u, Step e u := by
  skip

theorem progress (t : HasType [] e A) : Value e ∨ ∃ u, Step e u :=
  progressAux t rfl

theorem preservation (s : Step e u) (t : HasType Γ e A) : HasType Γ u A := by
  skip

theorem reachableType (ss : Steps e v) (h : HasType Γ e A) : HasType Γ v A := by
  skip

theorem safe (ss : Steps e v) (h : HasType [] e A) : Value v ∨ ∃ u, Step v u := by
  skip

-- 확인 문제 · 항등 함수에 true를 넣은 뒤 남는 항은 어떤 유도를 물려받는가?
theorem betaBit (h : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit) : HasType [] (.lit true) .bit := by
  skip

end Workbook
