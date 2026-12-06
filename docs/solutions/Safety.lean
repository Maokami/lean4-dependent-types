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
  induction t with
  | var look => subst_vars; simp at look
  | lit => exact .inl .lit
  | lam => exact .inl .lam
  | gate hc _ _ ic _ _ =>
    rcases ic closed with v | ⟨_, s⟩
    · cases v with
      | lit =>
        rename_i b
        cases b with
        | false => exact .inr ⟨_, .no⟩
        | true => exact .inr ⟨_, .yes⟩
      | lam => cases hc
    · exact .inr ⟨_, .test s⟩
  | app hf _ ih ik =>
    rcases ih closed with vf | ⟨_, s⟩
    · rcases ik closed with va | ⟨_, s⟩
      · cases vf with
        | lam => exact .inr ⟨_, .beta va⟩
        | lit => cases hf
      · exact .inr ⟨_, .arg vf s⟩
    · exact .inr ⟨_, .fn s⟩

theorem progress (t : HasType [] e A) : Value e ∨ ∃ u, Step e u :=
  progressAux t rfl

theorem preservation (s : Step e u) (t : HasType Γ e A) : HasType Γ u A := by
  induction s generalizing Γ A with
  | yes => cases t with | gate _ y _ => exact y
  | no => cases t with | gate _ _ n => exact n
  | test _ ih => cases t with | gate c y n => exact .gate (ih c) y n
  | fn _ ih => cases t with | app f a => exact .app (ih f) a
  | arg _ _ ih => cases t with | app f a => exact .app f (ih a)
  | beta =>
    cases t with
    | app f a => cases f with | lam body => exact betaType body a

theorem reachableType (ss : Steps e v) (h : HasType Γ e A) : HasType Γ v A := by
  induction ss with
  | refl => exact h
  | next s _ ih => exact ih (preservation s h)

theorem safe (ss : Steps e v) (h : HasType [] e A) : Value v ∨ ∃ u, Step v u :=
  progress (reachableType ss h)

theorem betaBit (h : HasType [] (.app (.lam .bit (.var 0)) (.lit true)) .bit) : HasType [] (.lit true) .bit :=
  preservation (.beta .lit) h

end Workbook
