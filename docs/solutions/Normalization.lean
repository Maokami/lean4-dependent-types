import Safety
namespace Workbook

private theorem liftRen_comp (ρ τ : Nat → Nat) :
    liftRen τ ∘ liftRen ρ = liftRen (τ ∘ ρ) := by
  funext i; cases i <;> rfl

private theorem rename_comp (t : Tm) (ρ τ : Nat → Nat) :
    rename τ (rename ρ t) = rename (τ ∘ ρ) t := by
  induction t generalizing ρ τ <;> simp_all [rename, liftRen_comp]

private theorem subst_rename (t : Tm) (ρ : Nat → Nat) (σ : Nat → Tm) :
    subst σ (rename ρ t) = subst (σ ∘ ρ) t := by
  have lift : ∀ ρ σ, liftSub σ ∘ liftRen ρ = liftSub (σ ∘ ρ) := by
    intro r s; funext i; cases i <;> rfl
  induction t generalizing ρ σ <;> simp_all [subst, rename]

private theorem rename_subst (t : Tm) (σ : Nat → Tm) (ρ : Nat → Nat) :
    rename ρ (subst σ t) = subst (rename ρ ∘ σ) t := by
  have lift : ∀ r s, rename (liftRen r) ∘ liftSub s = liftSub (rename r ∘ s) := by
    intro r s; funext i; cases i with
    | zero => rfl
    | succ i => change rename _ (rename _ _) = rename _ (rename _ _)
                simp only [rename_comp]; rfl
  induction t generalizing ρ σ <;> simp_all [subst, rename]

private theorem subst_comp (t : Tm) (σ τ : Nat → Tm) :
    subst τ (subst σ t) = subst (subst τ ∘ σ) t := by
  have lift : ∀ s r, subst (liftSub r) ∘ liftSub s = liftSub (subst r ∘ s) := by
    intro s r; funext i; cases i with
    | zero => rfl
    | succ i => change subst _ (rename _ _) = rename _ (subst _ _)
                rw [subst_rename, rename_subst]; rfl
  induction t generalizing σ τ <;> simp_all [subst]

private theorem subst_id (t : Tm) : subst Tm.var t = t := by
  have lift : liftSub Tm.var = Tm.var := by funext i; cases i <;> rfl
  induction t <;> simp_all [subst]

private def extend (a : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => a
  | i+1 => σ i

private theorem plug_lift (b a : Tm) (σ : Nat → Tm) :
    subst (plug a) (subst (liftSub σ) b) = subst (extend a σ) b := by
  rw [subst_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change subst (plug a) (rename Nat.succ (σ i)) = σ i
    rw [subst_rename]
    exact subst_id _

def Halts (t : Tm) := ∃ v, Steps t v ∧ Value v

def Good : Ty → Tm → Prop
  | .bit, t => ∃ b, Steps t (.lit b)
  | .arr A B, t => Halts t ∧ ∀ a, Value a → Good A a → Good B (.app t a)

private theorem halts_of_good (h : Good A t) : Halts t := by
  cases A with
  | bit => obtain ⟨b, ss⟩ := h; exact ⟨_, ss, .lit⟩
  | arr => exact h.1

private theorem appendSteps (h : Steps t u) (k : Steps u v) : Steps t v := by
  induction h with
  | refl => exact k
  | next s _ ih => exact .next s (ih k)

private theorem mapSteps {F : Tm → Tm} (rule : ∀ {x y}, Step x y → Step (F x) (F y))
    (h : Steps t u) : Steps (F t) (F u) := by
  induction h with
  | refl => exact .refl
  | next s _ ih => exact .next (rule s) ih

private theorem backward (h : Steps t u) (g : Good A u) : Good A t := by
  induction A generalizing t u with
  | bit => obtain ⟨b, k⟩ := g; exact ⟨b, appendSteps h k⟩
  | arr A B _ ih =>
    obtain ⟨⟨v, k, hv⟩, app⟩ := g
    exact ⟨⟨v, appendSteps h k, hv⟩, fun a va ga =>
      ih (mapSteps (F := fun x => .app x a) Step.fn h) (app a va ga)⟩

private theorem valueStops (v : Value t) (s : Step t u) : False := by
  cases v <;> cases s

private theorem step_unique (s : Step t u) (k : Step t v) : u = v := by
  induction s generalizing v <;> cases k <;> first
    | rfl
    | solve_by_elim [congrArg, valueStops, False.elim, Value.lam, Value.lit]
    | grind [valueStops, Value.lam, Value.lit]

private theorem afterStep (g : Good A t) (s : Step t u) : Good A u := by
  have tail : ∀ {t u v}, Step t u → Steps t v → Value v → Steps u v := by
    intro t u v h k vval; cases k with
    | refl => exact (valueStops vval h).elim
    | next first rest => cases step_unique h first; exact rest
  induction A generalizing t u with
  | bit => obtain ⟨b,k⟩ := g; exact ⟨b, tail s k .lit⟩
  | arr A B _ ih =>
    obtain ⟨⟨v,k,vv⟩, app⟩ := g
    exact ⟨⟨v, tail s k vv, vv⟩, fun a va ga => ih (app a va ga) (.fn s)⟩

private theorem afterSteps (g : Good A t) (s : Steps t u) : Good A u := by
  induction s with
  | refl => exact g
  | next k _ ih => exact ih (afterStep g k)

theorem fundamental (h : HasType Γ t A) (σ : Nat → Tm)
    (env : ∀ {i T}, Γ[i]? = some T → Good T (σ i)) : Good A (subst σ t) := by
  induction h generalizing σ with
  | var look => exact env look
  | lit => exact ⟨_, .refl⟩
  | gate _ _ _ ic iy ineg =>
    obtain ⟨b,k⟩ := ic σ env
    apply backward (mapSteps (F := fun c => .gate c _ _) Step.test k)
    cases b with
    | true => exact backward (.next .yes .refl) (iy σ env)
    | false => exact backward (.next .no .refl) (ineg σ env)
  | app _ _ ih ik =>
    have arg := ik σ env
    obtain ⟨v,k,vv⟩ := halts_of_good arg
    obtain ⟨⟨f,j,vf⟩,_⟩ := ih σ env
    have gf := afterSteps (ih σ env) j
    exact backward (mapSteps (F := fun x => .app x _) Step.fn j)
      (backward (mapSteps (F := fun x => .app f x) (Step.arg vf) k)
        (gf.2 v vv (afterSteps arg k)))
  | lam body ih =>
    refine ⟨⟨_, .refl, .lam⟩, ?_⟩
    intro a va ga
    apply backward (.next (.beta va) .refl)
    rw [plug_lift]
    apply ih
    intro i T look
    cases i with
    | zero => simp at look; cases look; exact ga
    | succ i => exact env look

theorem normalize (h : HasType [] t A) : ∃ v, Steps t v ∧ Value v := by
  have g := fundamental h Tm.var (by intro i T look; simp at look)
  rw [subst_id] at g
  exact halts_of_good g

theorem literalHalts : ∃ v, Steps (.lit true) v ∧ Value v :=
  normalize (HasType.lit (b := true))

end Workbook
