import DTBook.Demo.Ch11Parallel

namespace Dep

/-! ## Confluence for finite paths and the conversion judgment -/

/-- Finite paths of parallel reduction, including the empty path. -/
inductive ParStar : E → E → Prop where
  | refl : ParStar a a
  | head : Par a b → ParStar b c → ParStar a c

theorem Par.star (h : Par a b) : ParStar a b := .head h .refl

theorem ParStar.trans (h : ParStar a b) (k : ParStar b c) : ParStar a c := by
  induction h with
  | refl => exact k
  | head hab _ ih => exact .head hab (ih k)

theorem ParStar.conv (h : ParStar a b) : Conv a b := by
  induction h with
  | refl => exact .refl
  | head hab _ ih => exact .trans hab.conv ih

/-- Tile one step against a path with a row of diamonds. -/
theorem Par.strip (hu : Par t u) (hv : ParStar t v) :
    ∃ w, ParStar u w ∧ Par v w := by
  induction hv generalizing u with
  | refl => exact ⟨_, .refl, hu⟩
  | head h _ ih =>
    obtain ⟨p, up, hp⟩ := hu.diamond h
    obtain ⟨w, pw, vw⟩ := ih hp
    exact ⟨w, .head up pw, vw⟩

theorem ParStar.confluent (hu : ParStar t u) (hv : ParStar t v) :
    ∃ w, ParStar u w ∧ ParStar v w := by
  induction hu generalizing v with
  | refl => exact ⟨_, hv, .refl⟩
  | head h _ ih =>
    obtain ⟨p, hp, vp⟩ := h.strip hv
    obtain ⟨w, uw, pw⟩ := ih hp
    exact ⟨w, uw, .head vp pw⟩

theorem ParStar.map (f : E → E) (hf : ∀ {x y}, Par x y → Par (f x) (f y))
    (h : ParStar a b) : ParStar (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | head hab _ ih => exact .head (hf hab) ih

/-- Joinability uses two forward paths. Confluence is what makes it transitive. -/
def Join (a b : E) : Prop := ∃ w, ParStar a w ∧ ParStar b w

theorem Par.join (h : Par a b) : Join a b := ⟨_, h.star, .refl⟩

theorem Join.refl : Join a a := ⟨_, .refl, .refl⟩

theorem Join.symm (h : Join a b) : Join b a := by
  obtain ⟨w, ha, hb⟩ := h
  exact ⟨w, hb, ha⟩

theorem Join.trans (h : Join a b) (k : Join b c) : Join a c := by
  obtain ⟨_, ha, hb⟩ := h
  obtain ⟨_, hb', hc⟩ := k
  obtain ⟨w, hw, hw'⟩ := hb.confluent hb'
  exact ⟨w, ha.trans hw, hc.trans hw'⟩

theorem Join.conv (h : Join a b) : Conv a b := by
  obtain ⟨_, ha, hb⟩ := h
  exact .trans ha.conv (.symm hb.conv)

theorem Join.map (f : E → E) (hf : ∀ {x y}, Par x y → Par (f x) (f y))
    (h : Join a b) : Join (f a) (f b) := by
  obtain ⟨w, ha, hb⟩ := h
  exact ⟨f w, ha.map f hf, hb.map f hf⟩

-- Vary one argument at a time. This works even when the two paths
-- in a premise have different lengths.
theorem Join.map₂ (f : E → E → E)
    (hf : ∀ {a a' b b'}, Par a a' → Par b b' → Par (f a b) (f a' b'))
    (ha : Join a a') (hb : Join b b') : Join (f a b) (f a' b') :=
  .trans (ha.map (fun x => f x b) (fun hx => hf hx (Par.rfl _)))
    (hb.map (f a') (fun hy => hf (Par.rfl _) hy))

theorem Join.map₃ (f : E → E → E → E)
    (hf : ∀ {a a' b b' c c'}, Par a a' → Par b b' → Par c c' → Par (f a b c) (f a' b' c'))
    (ha : Join a a') (hb : Join b b') (hc : Join c c') : Join (f a b c) (f a' b' c') :=
  .trans (ha.map (fun x => f x b c) (fun hx => hf hx (Par.rfl _) (Par.rfl _)))
    (map₂ (f a') (fun hy hz => hf (Par.rfl _) hy hz) hb hc)

theorem Join.map₄ (f : E → E → E → E → E)
    (hf : ∀ {a a' b b' c c' d d'}, Par a a' → Par b b' → Par c c' → Par d d' →
      Par (f a b c d) (f a' b' c' d'))
    (ha : Join a a') (hb : Join b b') (hc : Join c c') (hd : Join d d') :
    Join (f a b c d) (f a' b' c' d') :=
  .trans (ha.map (fun x => f x b c d) (fun hx => hf hx (Par.rfl _) (Par.rfl _) (Par.rfl _)))
    (map₃ (f a') (fun hy hz hw => hf (Par.rfl _) hy hz hw) hb hc hd)

/-- Every equation and congruence of the shared conversion relation has
a common reduct. The transitive case uses path confluence above. -/
theorem Conv.join (h : Conv a b) : Join a b := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | beta => exact Par.join (.beta (Par.rfl _) (Par.rfl _))
  | iteTrue => exact Par.join (.iteTrue (Par.rfl _))
  | iteFalse => exact Par.join (.iteFalse (Par.rfl _))
  | elimTrue => exact Par.join (.elimTrue (Par.rfl _))
  | elimFalse => exact Par.join (.elimFalse (Par.rfl _))
  | fstPair => exact Par.join (.fstPair (Par.rfl _))
  | sndPair => exact Par.join (.sndPair (Par.rfl _))
  | transportRefl => exact Par.join (.transportRefl (Par.rfl _))
  | annErase => exact Par.join (.annErase (Par.rfl _))
  | natrecZero => exact Par.join (.natrecZero (Par.rfl _))
  | natrecSucc => exact Par.join (.natrecSucc (Par.rfl _) (Par.rfl _) (Par.rfl _) (Par.rfl _))
  | pi _ _ i j => exact Join.map₂ E.pi Par.pi i j
  | lam _ i => exact i.map E.lam Par.lam
  | app _ _ i j => exact Join.map₂ E.app Par.app i j
  | ite _ _ _ i j k => exact Join.map₃ E.ite Par.ite i j k
  | elim _ _ _ _ i j k l => exact Join.map₄ E.elim Par.elim i j k l
  | sigma _ _ i j => exact Join.map₂ E.sigma Par.sigma i j
  | pair _ _ i j => exact Join.map₂ E.pair Par.pair i j
  | fst _ i => exact i.map E.fst Par.fst
  | snd _ i => exact i.map E.snd Par.snd
  | id _ _ _ i j k => exact Join.map₃ E.id Par.id i j k
  | reflCong _ i => exact i.map E.refl Par.refl
  | transport _ _ _ i j k => exact Join.map₃ E.transport Par.transport i j k
  | ann _ _ i j => exact Join.map₂ E.ann Par.ann i j
  | succ _ i => exact i.map E.succ Par.succ
  | natrec _ _ _ _ i j k l => exact Join.map₄ E.natrec Par.natrec i j k l
  | absurd _ _ i j => exact Join.map₂ E.absurd Par.absurd i j

theorem conv_iff_join : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w :=
  ⟨Conv.join, Join.conv⟩

/-! ## Separation and injectivity of type constructors -/

/-- Heads that a parallel step cannot erase. Universe levels are retained. -/
inductive Form where
  | univ (i : Nat) | bool | pi | sigma | id | nat | unit | empty

def form : E → Option Form
  | .univ i => some (.univ i)
  | .bool => some .bool
  | .pi .. => some .pi
  | .sigma .. => some .sigma
  | .id .. => some .id
  | .nat => some .nat
  | .unit => some .unit
  | .empty => some .empty
  | _ => none

theorem Par.form_eq (h : Par a b) (ha : form a = some k) : form b = some k := by
  cases h <;> first | exact ha | cases ha

theorem ParStar.form_eq (h : ParStar a b) (ha : form a = some k) : form b = some k := by
  induction h with
  | refl => exact ha
  | head h _ ih => exact ih (h.form_eq ha)

/-- Both heads must already be visible. A conditional can convert to a type with a different head. -/
theorem Conv.separation (h : Conv a b) (ha : form a = some k) (hb : form b = some l) :
    k = l := by
  obtain ⟨_, p, q⟩ := h.join
  exact Option.some.inj ((p.form_eq ha).symm.trans (q.form_eq hb))

theorem Conv.univ_inj (h : Conv (.univ i) (.univ j)) : i = j :=
  Form.univ.inj (h.separation (k := .univ i) (l := .univ j) rfl rfl)

theorem ParStar.pi_inv (h : ParStar (.pi A B) w) :
    ∃ C D, w = .pi C D ∧ ParStar A C ∧ ParStar B D := by
  generalize e : E.pi A B = t at h
  induction h generalizing A B with
  | refl => exact ⟨_, _, e.symm, .refl, .refl⟩
  | head step _ ih =>
    cases e
    cases step with
    | pi a b =>
      obtain ⟨_, _, rfl, p, q⟩ := ih rfl
      exact ⟨_, _, rfl, .head a p, .head b q⟩

theorem Conv.pi_inj (h : Conv (.pi A B) (.pi C D)) : Conv A C ∧ Conv B D := by
  obtain ⟨_, p, q⟩ := h.join
  obtain ⟨_, _, rfl, a, b⟩ := p.pi_inv
  obtain ⟨_, _, eq, c, d⟩ := q.pi_inv
  cases eq
  exact ⟨.trans a.conv (.symm c.conv), .trans b.conv (.symm d.conv)⟩

theorem ParStar.sigma_inv (h : ParStar (.sigma A B) w) :
    ∃ C D, w = .sigma C D ∧ ParStar A C ∧ ParStar B D := by
  generalize e : E.sigma A B = t at h
  induction h generalizing A B with
  | refl => exact ⟨_, _, e.symm, .refl, .refl⟩
  | head step _ ih =>
    cases e
    cases step with
    | sigma a b =>
      obtain ⟨_, _, rfl, p, q⟩ := ih rfl
      exact ⟨_, _, rfl, .head a p, .head b q⟩

theorem Conv.sigma_inj (h : Conv (.sigma A B) (.sigma C D)) : Conv A C ∧ Conv B D := by
  obtain ⟨_, p, q⟩ := h.join
  obtain ⟨_, _, rfl, a, b⟩ := p.sigma_inv
  obtain ⟨_, _, eq, c, d⟩ := q.sigma_inv
  cases eq
  exact ⟨.trans a.conv (.symm c.conv), .trans b.conv (.symm d.conv)⟩

theorem ParStar.id_inv (h : ParStar (.id A x y) w) :
    ∃ B u v, w = .id B u v ∧ ParStar A B ∧ ParStar x u ∧ ParStar y v := by
  generalize e : E.id A x y = t at h
  induction h generalizing A x y with
  | refl => exact ⟨_, _, _, e.symm, .refl, .refl, .refl⟩
  | head step _ ih =>
    cases e
    cases step with
    | id a b c =>
      obtain ⟨_, _, _, rfl, p, q, r⟩ := ih rfl
      exact ⟨_, _, _, rfl, .head a p, .head b q, .head c r⟩

theorem Conv.id_inj (h : Conv (.id A x y) (.id B u v)) : Conv A B ∧ Conv x u ∧ Conv y v := by
  obtain ⟨_, p, q⟩ := h.join
  obtain ⟨_, _, _, rfl, a, b, c⟩ := p.id_inv
  obtain ⟨_, _, _, eq, d, e, f⟩ := q.id_inv
  cases eq
  exact ⟨.trans a.conv (.symm d.conv), .trans b.conv (.symm e.conv), .trans c.conv (.symm f.conv)⟩

theorem ParStar.succ_inv (h : ParStar (.succ a) w) : ∃ b, w = .succ b ∧ ParStar a b := by
  generalize e : E.succ a = t at h
  induction h generalizing a with
  | refl => exact ⟨_, e.symm, .refl⟩
  | head step _ ih =>
    cases e
    cases step with
    | succ n =>
      obtain ⟨_, rfl, p⟩ := ih rfl
      exact ⟨_, rfl, .head n p⟩

theorem Conv.succ_inj (h : Conv (.succ a) (.succ b)) : Conv a b := by
  obtain ⟨_, p, q⟩ := h.join
  obtain ⟨_, rfl, x⟩ := p.succ_inv
  obtain ⟨_, e, y⟩ := q.succ_inv
  cases e
  exact .trans x.conv (.symm y.conv)

end Dep
