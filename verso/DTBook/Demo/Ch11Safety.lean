import DTBook.Demo.Ch11
import DTBook.Demo.Ch09

namespace Dep

/-! ## Inversion, validity and canonical forms -/

theorem Has.pi_parts (h : Has Γ (.pi A B) X) :
    ∃ i j, Has Γ A (.univ i) ∧ Has (A :: Γ) B (.univ j) := by
  generalize eq : E.pi A B = t at h
  induction h with
  | pi a b => cases eq; exact ⟨_, _, a, b⟩
  | conv _ _ _ ih _ => exact ih eq
  | _ => cases eq

theorem Has.sigma_parts (h : Has Γ (.sigma A B) X) :
    ∃ i j, Has Γ A (.univ i) ∧ Has (A :: Γ) B (.univ j) := by
  generalize eq : E.sigma A B = t at h
  induction h with
  | sigma a b => cases eq; exact ⟨_, _, a, b⟩
  | conv _ _ _ ih _ => exact ih eq
  | _ => cases eq

theorem Has.id_parts (h : Has Γ (.id A a b) X) :
    (∃ i, Has Γ A (.univ i)) ∧ Has Γ a A ∧ Has Γ b A := by
  generalize eq : E.id A a b = t at h
  induction h with
  | id hA ha hb => cases eq; exact ⟨⟨_, hA⟩, ha, hb⟩
  | conv _ _ _ ih _ => exact ih eq
  | _ => cases eq

/-- Retain the formation premise as well as the body typing from Chapter 5.
The beta case uses it to convert the argument before substitution. -/
theorem Has.lam_inv_typed (h : Has Γ (.lam b) X) :
    ∃ A B i, Has Γ (.pi A B) (.univ i) ∧ Has (A :: Γ) b B ∧ Conv (.pi A B) X := by
  generalize eq : E.lam b = t at h
  induction h with
  | lam hT hb => cases eq; exact ⟨_, _, _, hT, hb, .refl⟩
  | conv _ c _ ih _ =>
    obtain ⟨_, _, _, hT, hb, p⟩ := ih eq
    exact ⟨_, _, _, hT, hb, .trans p c⟩
  | _ => cases eq

theorem Has.pair_inv (h : Has Γ (.pair a b) X) :
    ∃ A B, Has Γ a A ∧ Has Γ b (Dep.inst B a) ∧ Conv (.sigma A B) X := by
  generalize eq : E.pair a b = t at h
  induction h with
  | pair _ ha hb => cases eq; exact ⟨_, _, ha, hb, .refl⟩
  | conv _ c _ ih _ =>
    obtain ⟨_, _, ha, hb, p⟩ := ih eq
    exact ⟨_, _, ha, hb, .trans p c⟩
  | _ => cases eq

theorem Has.refl_inv (h : Has Γ (.refl a) X) : ∃ A, Has Γ a A ∧ Conv (.id A a a) X := by
  generalize eq : E.refl a = t at h
  induction h with
  | refl ha => cases eq; exact ⟨_, ha, .refl⟩
  | conv _ c _ ih _ =>
    obtain ⟨_, ha, p⟩ := ih eq
    exact ⟨_, ha, .trans p c⟩
  | _ => cases eq

theorem Has.succ_inv (h : Has Γ (.succ a) X) : Has Γ a .nat := by
  generalize eq : E.succ a = t at h
  induction h with
  | succ ha => cases eq; exact ha
  | conv _ _ _ ih _ => exact ih eq
  | _ => cases eq

/-- In a well-formed context every derived type itself inhabits a universe. -/
theorem Has.valid (h : Has Γ t A) (wf : WF Γ) : ∃ i, Has Γ A (.univ i) := by
  induction h with
  | var h => exact Check.Lookup.typed wf h
  | univ | bool | pi | sigma | id | nat | unit | empty => exact ⟨_, .univ⟩
  | lit => exact ⟨_, .bool⟩
  | lam h _ | pair h _ _ | ann h _ | absurd h _ => exact ⟨_, h⟩
  | app _ a ih _ =>
    obtain ⟨_, h⟩ := ih wf
    obtain ⟨_, _, _, b⟩ := h.pi_parts
    exact ⟨_, a.inst_type b⟩
  | ite _ _ _ _ ih _ => exact ih wf
  | elim p c _ _ => exact ⟨_, c.inst_type p⟩
  | fst _ ih =>
    obtain ⟨_, h⟩ := ih wf
    obtain ⟨_, _, a, _⟩ := h.sigma_parts
    exact ⟨_, a⟩
  | snd p ih =>
    obtain ⟨_, h⟩ := ih wf
    obtain ⟨_, _, _, b⟩ := h.sigma_parts
    exact ⟨_, (Has.fst p).inst_type b⟩
  | refl a ih =>
    obtain ⟨_, h⟩ := ih wf
    exact ⟨_, .id h a a⟩
  | transport p _ _ _ ih _ =>
    obtain ⟨_, h⟩ := ih wf
    exact ⟨_, h.id_parts.2.2.inst_type p⟩
  | conv _ _ h => exact ⟨_, h⟩
  | zero | succ => exact ⟨_, .nat⟩
  | natrec p _ _ n => exact ⟨_, n.inst_type p⟩
  | tt => exact ⟨_, .unit⟩

inductive Canonical : Form → E → Prop where
  | type : form t = some f → Canonical (.univ i) t
  | lit : Canonical .bool (.lit b)
  | lam : Canonical .pi (.lam b)
  | pair : Value a → Value b → Canonical .sigma (.pair a b)
  | refl : Value a → Canonical .id (.refl a)
  | zero : Canonical .nat .zero
  | succ : Value n → Canonical .nat (.succ n)
  | tt : Canonical .unit .tt

theorem Has.value_form (h : Has Γ t A) (v : Value t) :
    ∃ X k, Conv X A ∧ form X = some k ∧ Canonical k t := by
  induction h with
  | conv _ c _ ih _ =>
    obtain ⟨_, _, p, q, r⟩ := ih v
    exact ⟨_, _, .trans p c, q, r⟩
  | univ | bool | pi | sigma | id | nat | unit | empty =>
    exact ⟨_, _, .refl, rfl, .type rfl⟩
  | lit => exact ⟨_, _, .refl, rfl, .lit⟩
  | lam => exact ⟨_, _, .refl, rfl, .lam⟩
  | pair => cases v with | pair a b => exact ⟨_, _, .refl, rfl, .pair a b⟩
  | refl => cases v with | refl a => exact ⟨_, _, .refl, rfl, .refl a⟩
  | zero => exact ⟨_, _, .refl, rfl, .zero⟩
  | succ => cases v with | succ n => exact ⟨_, _, .refl, rfl, .succ n⟩
  | tt => exact ⟨_, _, .refl, rfl, .tt⟩
  | _ => cases v

theorem Has.canonical (h : Has Γ t A) (v : Value t) (c : Conv A B) (hb : form B = some k) :
    Canonical k t := by
  obtain ⟨_, _, p, q, r⟩ := h.value_form v
  exact (p.trans c).separation q hb ▸ r

theorem Has.no_empty_value (h : Has Γ t .empty) (v : Value t) : False := by
  cases h.canonical v .refl (show form .empty = some .empty from rfl)

/-! ## Progress for closed terms -/

/-- A closed, typable term is a value or can take a call-by-value step. -/
theorem progress (h : Has [] t A) : Value t ∨ ∃ u, Step t u := by
  generalize e : ([] : List E) = Γ at h
  induction h with
  | var l => cases e; cases l
  | univ => exact .inl .univ
  | bool => exact .inl .bool
  | lit => exact .inl .lit
  | pi => exact .inl .pi
  | lam => exact .inl .lam
  | app f _ ihf iha =>
    rcases ihf e with vf | ⟨_, s⟩
    · rcases iha e with va | ⟨_, s⟩
      · cases f.canonical vf .refl (k := .pi) rfl
        exact .inr ⟨_, .beta va⟩
      · exact .inr ⟨_, .appArg vf s⟩
    · exact .inr ⟨_, .appFun s⟩
  | ite c _ _ ih _ _ =>
    rcases ih e with v | ⟨_, s⟩
    · cases c.canonical v .refl (k := .bool) rfl with
      | @lit b =>
        cases b
        · exact .inr ⟨_, .iteFalse⟩
        · exact .inr ⟨_, .iteTrue⟩
    · exact .inr ⟨_, .iteCond s⟩
  | elim _ c _ _ _ ih _ _ =>
    rcases ih e with v | ⟨_, s⟩
    · cases c.canonical v .refl (k := .bool) rfl with
      | @lit b =>
        cases b
        · exact .inr ⟨_, .elimFalse⟩
        · exact .inr ⟨_, .elimTrue⟩
    · exact .inr ⟨_, .elimCond s⟩
  | sigma => exact .inl .sigma
  | pair _ _ _ _ iha ihb =>
    rcases iha e with va | ⟨_, s⟩
    · rcases ihb e with vb | ⟨_, s⟩
      · exact .inl (.pair va vb)
      · exact .inr ⟨_, .pairR va s⟩
    · exact .inr ⟨_, .pairL s⟩
  | fst p ih =>
    rcases ih e with v | ⟨_, s⟩
    · cases p.canonical v .refl (k := .sigma) rfl with
      | pair a b => exact .inr ⟨_, .fstPair a b⟩
    · exact .inr ⟨_, .fstArg s⟩
  | snd p ih =>
    rcases ih e with v | ⟨_, s⟩
    · cases p.canonical v .refl (k := .sigma) rfl with
      | pair a b => exact .inr ⟨_, .sndPair a b⟩
    · exact .inr ⟨_, .sndArg s⟩
  | id => exact .inl .id
  | refl _ ih =>
    rcases ih e with v | ⟨_, s⟩
    · exact .inl (.refl v)
    · exact .inr ⟨_, .reflArg s⟩
  | transport _ p _ _ ih ir =>
    rcases ih e with v | ⟨_, s⟩
    · rcases ir e with vr | ⟨_, s⟩
      · cases p.canonical v .refl (k := .id) rfl with
        | refl va => exact .inr ⟨_, .transportRefl va vr⟩
      · exact .inr ⟨_, .transportArg v s⟩
    · exact .inr ⟨_, .transportProof s⟩
  | ann => exact .inr ⟨_, .annErase⟩
  | conv _ _ _ ih _ => exact ih e
  | nat => exact .inl .nat
  | zero => exact .inl .zero
  | succ _ ih =>
    rcases ih e with v | ⟨_, s⟩
    · exact .inl (.succ v)
    · exact .inr ⟨_, .succArg s⟩
  | natrec _ _ _ n _ _ _ ih =>
    rcases ih e with v | ⟨_, s⟩
    · cases n.canonical v .refl (k := .nat) rfl with
      | zero => exact .inr ⟨_, .natrecZero⟩
      | succ k => exact .inr ⟨_, .natrecSucc k⟩
    · exact .inr ⟨_, .natrecArg s⟩
  | unit => exact .inl .unit
  | tt => exact .inl .tt
  | empty => exact .inl .empty
  | absurd _ a _ ih =>
    rcases ih e with v | ⟨_, s⟩
    · exact (a.no_empty_value v).elim
    · exact .inr ⟨_, .absurdArg s⟩

/-- The alternatives of progress are disjoint for execution. -/
theorem Value.no_step (v : Value t) (s : Step t u) : False := by
  induction v generalizing u with
  | pair _ _ ia ib =>
    cases s with
    | pairL d => exact ia d
    | pairR _ d => exact ib d
  | refl _ ih => cases s with | reflArg d => exact ih d
  | succ _ ih => cases s with | succArg d => exact ih d
  | _ => cases s

/-! ## Preservation and safety of call-by-value execution -/

/-- Execution contracts a subset of conversion's redexes, in fewer positions. -/
theorem Step.conv (h : Step t u) : Conv t u := by
  induction h with
  | appFun _ ih => exact .app ih .refl
  | appArg _ _ ih => exact .app .refl ih
  | beta => exact .beta
  | iteCond _ ih => exact .ite ih .refl .refl
  | iteTrue => exact .iteTrue
  | iteFalse => exact .iteFalse
  | elimCond _ ih => exact .elim .refl ih .refl .refl
  | elimTrue => exact .elimTrue
  | elimFalse => exact .elimFalse
  | pairL _ ih => exact .pair ih .refl
  | pairR _ _ ih => exact .pair .refl ih
  | fstArg _ ih => exact .fst ih
  | fstPair => exact .fstPair
  | sndArg _ ih => exact .snd ih
  | sndPair => exact .sndPair
  | reflArg _ ih => exact .reflCong ih
  | transportProof _ ih => exact .transport .refl ih .refl
  | transportArg _ _ ih => exact .transport .refl .refl ih
  | transportRefl => exact .transportRefl
  | annErase => exact .annErase
  | succArg _ ih => exact .succ ih
  | natrecArg _ ih => exact .natrec .refl .refl .refl ih
  | natrecZero => exact .natrecZero
  | natrecSucc => exact .natrecSucc
  | absurdArg _ ih => exact .absurd .refl ih

/-- Expand to an application, change its argument, and contract again.
Conversion's beta rule does not require the argument to be a value. -/
theorem Conv.inst_arg (P : E) (c : Conv a b) : Conv (inst P a) (inst P b) :=
  .trans (.symm .beta) (.trans (.app .refl c) .beta)

theorem Has.castTo (h : Has Γ t A) (wf : WF Γ) (u' : Has Γ u B) (c : Conv B A) :
    Has Γ u A := by
  obtain ⟨_, hA⟩ := h.valid wf
  exact .conv u' c hA

/-- The original type is preserved even when a step changes an index occurring in the type. -/
theorem preservation (wf : WF Γ) (h : Has Γ t A) (s : Step t u) : Has Γ u A := by
  induction h generalizing u with
  | app f a ihf iha =>
    cases s with
    | appFun d => exact .app (ihf wf d) a
    | appArg _ d =>
      exact (Has.app f a).castTo wf (.app f (iha wf d)) (d.conv.symm.inst_arg _)
    | beta =>
      obtain ⟨_, _, _, hT, hb, hpi⟩ := f.lam_inv_typed
      obtain ⟨_, _, hA, _⟩ := hT.pi_parts
      have arg := Has.conv a hpi.pi_inj.1.symm hA
      exact (Has.app f a).castTo wf (arg.inst hb) hpi.pi_inj.2.sub
  | ite c t e ih _ _ =>
    cases s with
    | iteCond d => exact .ite (ih wf d) t e
    | iteTrue => exact t
    | iteFalse => exact e
  | elim p c t e _ ih _ _ =>
    cases s with
    | elimCond d =>
      exact .conv (.elim p (ih wf d) t e) (d.conv.symm.inst_arg _) (c.inst_type p)
    | elimTrue => exact t
    | elimFalse => exact e
  | pair ht a b _ ia ib =>
    cases s with
    | pairL d =>
      obtain ⟨_, _, _, hB⟩ := ht.sigma_parts
      have a' := ia wf d
      exact .pair ht a' (.conv b (d.conv.inst_arg _) (a'.inst_type hB))
    | pairR _ d => exact .pair ht a (ib wf d)
  | fst p ih =>
    cases s with
    | fstArg d => exact .fst (ih wf d)
    | fstPair =>
      obtain ⟨_, _, a, _, c⟩ := p.pair_inv
      exact (Has.fst p).castTo wf a c.sigma_inj.1
  | snd p ih =>
    cases s with
    | sndArg d =>
      exact (Has.snd p).castTo wf (.snd (ih wf d)) ((Conv.fst d.conv.symm).inst_arg _)
    | sndPair =>
      obtain ⟨_, _, _, b, c⟩ := p.pair_inv
      exact (Has.snd p).castTo wf b
        (.trans c.sigma_inj.2.sub (Conv.inst_arg _ (.symm .fstPair)))
  | refl a ih =>
    cases s with
    | reflArg d =>
      exact (Has.refl a).castTo wf (.refl (ih wf d)) (.id .refl d.conv.symm d.conv.symm)
  | transport p h r _ ih ir =>
    cases s with
    | transportProof d => exact .transport p (ih wf d) r
    | transportArg _ d => exact .transport p h (ir wf d)
    | transportRefl =>
      obtain ⟨_, _, c⟩ := h.refl_inv
      obtain ⟨_, ca, cb⟩ := c.id_inj
      exact (Has.transport p h r).castTo wf r ((ca.symm.trans cb).inst_arg _)
  | ann _ t => cases s; exact t
  | conv _ c ty ih _ => exact .conv (ih wf s) c ty
  | succ _ ih =>
    cases s with
    | succArg d => exact .succ (ih wf d)
  | natrec p z b n _ _ _ ih =>
    cases s with
    | natrecArg d =>
      exact .conv (.natrec p z b (ih wf d)) (d.conv.symm.inst_arg _) (n.inst_type p)
    | natrecZero => exact z
    | natrecSucc =>
      have k := n.succ_inv
      exact k.instantiateStep (.natrec p z b k) b
  | absurd a _ _ ih =>
    cases s with
    | absurdArg d => exact .absurd a (ih wf d)
  | _ => cases s

theorem Steps.preservation (run : Steps t u) (wf : WF Γ) (h : Has Γ t A) : Has Γ u A := by
  induction run with
  | refl => exact h
  | head s _ ih => exact ih (Dep.preservation wf h s)

theorem safety (h : Has [] t A) (run : Steps t u) : Value u ∨ ∃ v, Step u v :=
  progress (run.preservation .nil h)

theorem empty_never_value (h : Has [] t .empty) (run : Steps t u) : ¬ Value u :=
  (run.preservation .nil h).no_empty_value

/-- After any finite execution from a closed term accepted by synthesis, the result
is a value or can take another step. This makes no termination assumption. -/
theorem Check.infer_safe (h : Check.infer fuel [] t = .ok A) (run : Steps t u) :
    Value u ∨ ∃ v, Step u v :=
  safety (Check.infer_sound h).2 run

/-- The same safety guarantee holds when the checker accepts a closed term at a given type. -/
theorem Check.check_safe (h : Check.check fuel [] t A = .ok ()) (run : Steps t u) :
    Value u ∨ ∃ v, Step u v :=
  safety (Check.check_sound h).2.2 run

end Dep
