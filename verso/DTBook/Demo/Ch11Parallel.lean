import DTBook.Lang.DepMeta

namespace Dep

/-! ## Parallel reduction under binders -/

/-- A root rule contracts a redex visible in the source. Only the subterms that survive
need parallel premises. Congruence also permits a step that leaves the root intact. -/
inductive Par : E → E → Prop where
  | var : Par (.var i) (.var i)
  | univ : Par (.univ l) (.univ l)
  | bool : Par .bool .bool
  | lit : Par (.lit b) (.lit b)
  | pi : Par A A' → Par B B' → Par (.pi A B) (.pi A' B')
  | lam : Par b b' → Par (.lam b) (.lam b')
  | app : Par f f' → Par a a' → Par (.app f a) (.app f' a')
  | ite : Par c c' → Par t t' → Par e e' → Par (.ite c t e) (.ite c' t' e')
  | elim : Par P P' → Par c c' → Par t t' → Par e e' → Par (.elim P c t e) (.elim P' c' t' e')
  | sigma : Par A A' → Par B B' → Par (.sigma A B) (.sigma A' B')
  | pair : Par a a' → Par b b' → Par (.pair a b) (.pair a' b')
  | fst : Par p p' → Par (.fst p) (.fst p')
  | snd : Par p p' → Par (.snd p) (.snd p')
  | id : Par A A' → Par a a' → Par b b' → Par (.id A a b) (.id A' a' b')
  | refl : Par a a' → Par (.refl a) (.refl a')
  | transport : Par P P' → Par h h' → Par r r' → Par (.transport P h r) (.transport P' h' r')
  | ann : Par t t' → Par A A' → Par (.ann t A) (.ann t' A')
  | nat : Par .nat .nat
  | zero : Par .zero .zero
  | succ : Par n n' → Par (.succ n) (.succ n')
  | natrec : Par P P' → Par z z' → Par s s' → Par n n' →
      Par (.natrec P z s n) (.natrec P' z' s' n')
  | unit : Par .unit .unit
  | tt : Par .tt .tt
  | empty : Par .empty .empty
  | absurd : Par A A' → Par e e' → Par (.absurd A e) (.absurd A' e')
  | natrecZero : Par z z' → Par (.natrec P z s .zero) z'
  | natrecSucc : Par P P' → Par z z' → Par s s' → Par n n' →
      Par (.natrec P z s (.succ n)) (inst2 s' n' (.natrec P' z' s' n'))
  | beta : Par b b' → Par a a' → Par (.app (.lam b) a) (inst b' a')
  | iteTrue : Par t t' → Par (.ite (.lit true) t e) t'
  | iteFalse : Par e e' → Par (.ite (.lit false) t e) e'
  | elimTrue : Par t t' → Par (.elim P (.lit true) t e) t'
  | elimFalse : Par e e' → Par (.elim P (.lit false) t e) e'
  | fstPair : Par a a' → Par (.fst (.pair a b)) a'
  | sndPair : Par b b' → Par (.snd (.pair a b)) b'
  | transportRefl : Par r r' → Par (.transport P (.refl a) r) r'
  | annErase : Par t t' → Par (.ann t A) t'

theorem Par.rfl : ∀ t, Par t t
  | .var _ => .var | .univ _ => .univ | .bool => .bool | .lit _ => .lit
  | .pi A B => .pi (Par.rfl A) (Par.rfl B)
  | .lam b => .lam (Par.rfl b)
  | .app f a => .app (Par.rfl f) (Par.rfl a)
  | .ite c t e => .ite (Par.rfl c) (Par.rfl t) (Par.rfl e)
  | .elim P c t e => .elim (Par.rfl P) (Par.rfl c) (Par.rfl t) (Par.rfl e)
  | .sigma A B => .sigma (Par.rfl A) (Par.rfl B)
  | .pair a b => .pair (Par.rfl a) (Par.rfl b)
  | .fst p => .fst (Par.rfl p)
  | .snd p => .snd (Par.rfl p)
  | .id A a b => .id (Par.rfl A) (Par.rfl a) (Par.rfl b)
  | .refl a => .refl (Par.rfl a)
  | .transport P h r => .transport (Par.rfl P) (Par.rfl h) (Par.rfl r)
  | .ann t A => .ann (Par.rfl t) (Par.rfl A)
  | .nat => .nat | .zero => .zero | .unit => .unit | .tt => .tt | .empty => .empty
  | .succ n => .succ (Par.rfl n)
  | .natrec P z s n => .natrec (Par.rfl P) (Par.rfl z) (Par.rfl s) (Par.rfl n)
  | .absurd A e => .absurd (Par.rfl A) (Par.rfl e)

/-- Parallel reduction is a conversion. -/
theorem Par.conv (h : Par a b) : Conv a b := by
  induction h with
  | var | univ | bool | lit | nat | zero | unit | tt | empty => exact .refl
  | pi _ _ i1 i2 => exact .pi i1 i2
  | lam _ i => exact .lam i
  | app _ _ i1 i2 => exact .app i1 i2
  | ite _ _ _ i1 i2 i3 => exact .ite i1 i2 i3
  | elim _ _ _ _ i1 i2 i3 i4 => exact .elim i1 i2 i3 i4
  | sigma _ _ i1 i2 => exact .sigma i1 i2
  | pair _ _ i1 i2 => exact .pair i1 i2
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | id _ _ _ i1 i2 i3 => exact .id i1 i2 i3
  | refl _ i => exact .reflCong i
  | transport _ _ _ i1 i2 i3 => exact .transport i1 i2 i3
  | ann _ _ i1 i2 => exact .ann i1 i2
  | succ _ i => exact .succ i
  | natrec _ _ _ _ iP iz is' in' => exact .natrec iP iz is' in'
  | absurd _ _ iA ie => exact .absurd iA ie
  | natrecZero _ iz => exact .trans .natrecZero iz
  | natrecSucc _ _ _ _ iP iz is' in' =>
    exact .trans (.natrec iP iz is' (.succ in')) .natrecSucc
  | beta _ _ i1 i2 => exact .trans (.app (.lam i1) i2) .beta
  | iteTrue _ i => exact .trans .iteTrue i
  | iteFalse _ i => exact .trans .iteFalse i
  | elimTrue _ i => exact .trans .elimTrue i
  | elimFalse _ i => exact .trans .elimFalse i
  | fstPair _ i => exact .trans .fstPair i
  | sndPair _ i => exact .trans .sndPair i
  | transportRefl _ i => exact .trans .transportRefl i
  | annErase _ i => exact .trans .annErase i

theorem Par.ren {ρ : Nat → Nat} (h : Par a b) : Par (Dep.ren ρ a) (Dep.ren ρ b) := by
  induction h generalizing ρ with
  | var | univ | bool | lit | nat | zero | unit | tt | empty => exact Par.rfl _
  | pi _ _ i1 i2 => exact .pi i1 i2
  | lam _ i => exact .lam i
  | app _ _ i1 i2 => exact .app i1 i2
  | ite _ _ _ i1 i2 i3 => exact .ite i1 i2 i3
  | elim _ _ _ _ i1 i2 i3 i4 => exact .elim i1 i2 i3 i4
  | sigma _ _ i1 i2 => exact .sigma i1 i2
  | pair _ _ i1 i2 => exact .pair i1 i2
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | id _ _ _ i1 i2 i3 => exact .id i1 i2 i3
  | refl _ i => exact .refl i
  | transport _ _ _ i1 i2 i3 => exact .transport i1 i2 i3
  | ann _ _ i1 i2 => exact .ann i1 i2
  | succ _ i => exact .succ i
  | natrec _ _ _ _ iP iz is' in' => exact .natrec iP iz is' in'
  | absurd _ _ iA ie => exact .absurd iA ie
  | natrecZero _ iz => exact .natrecZero iz
  | natrecSucc _ _ _ _ iP iz is' in' =>
    rw [ren_inst2]
    exact .natrecSucc iP iz is' in'
  | beta _ _ i1 i2 => rw [ren_inst]; exact .beta i1 i2
  | iteTrue _ i => exact .iteTrue i
  | iteFalse _ i => exact .iteFalse i
  | elimTrue _ i => exact .elimTrue i
  | elimFalse _ i => exact .elimFalse i
  | fstPair _ i => exact .fstPair i
  | sndPair _ i => exact .sndPair i
  | transportRefl _ i => exact .transportRefl i
  | annErase _ i => exact .annErase i

theorem Par.lift {σ τ : Nat → E} (h : ∀ i, Par (σ i) (τ i)) : ∀ i, Par (Dep.lift σ i) (Dep.lift τ i)
  | 0 => .var
  | i+1 => (h i).ren

/-- Substitutivity: parallel reduction of the term and of every substituted variable. -/
theorem Par.sub {σ τ : Nat → E} (h : Par a b) (hs : ∀ i, Par (σ i) (τ i)) :
    Par (Dep.sub σ a) (Dep.sub τ b) := by
  induction h generalizing σ τ with
  | var => exact hs _
  | univ | bool | lit | nat | zero | unit | tt | empty => exact Par.rfl _
  | pi _ _ i1 i2 => exact .pi (i1 hs) (i2 (Par.lift hs))
  | lam _ i => exact .lam (i (Par.lift hs))
  | app _ _ i1 i2 => exact .app (i1 hs) (i2 hs)
  | ite _ _ _ i1 i2 i3 => exact .ite (i1 hs) (i2 hs) (i3 hs)
  | elim _ _ _ _ i1 i2 i3 i4 => exact .elim (i1 (Par.lift hs)) (i2 hs) (i3 hs) (i4 hs)
  | sigma _ _ i1 i2 => exact .sigma (i1 hs) (i2 (Par.lift hs))
  | pair _ _ i1 i2 => exact .pair (i1 hs) (i2 hs)
  | fst _ i => exact .fst (i hs)
  | snd _ i => exact .snd (i hs)
  | id _ _ _ i1 i2 i3 => exact .id (i1 hs) (i2 hs) (i3 hs)
  | refl _ i => exact .refl (i hs)
  | transport _ _ _ i1 i2 i3 => exact .transport (i1 (Par.lift hs)) (i2 hs) (i3 hs)
  | ann _ _ i1 i2 => exact .ann (i1 hs) (i2 hs)
  | succ _ i => exact .succ (i hs)
  | natrec _ _ _ _ iP iz is' in' =>
    exact .natrec (iP (Par.lift hs)) (iz hs) (is' (Par.lift (Par.lift hs))) (in' hs)
  | absurd _ _ iA ie => exact .absurd (iA hs) (ie hs)
  | natrecZero _ iz => exact .natrecZero (iz hs)
  | natrecSucc _ _ _ _ iP iz is' in' =>
    rw [sub_inst2]
    exact .natrecSucc (iP (Par.lift hs)) (iz hs) (is' (Par.lift (Par.lift hs))) (in' hs)
  | beta _ _ i1 i2 => rw [sub_inst]; exact .beta (i1 (Par.lift hs)) (i2 hs)
  | iteTrue _ i => exact .iteTrue (i hs)
  | iteFalse _ i => exact .iteFalse (i hs)
  | elimTrue _ i => exact .elimTrue (i hs)
  | elimFalse _ i => exact .elimFalse (i hs)
  | fstPair _ i => exact .fstPair (i hs)
  | sndPair _ i => exact .sndPair (i hs)
  | transportRefl _ i => exact .transportRefl (i hs)
  | annErase _ i => exact .annErase (i hs)

theorem Par.inst (hb : Par b b') (ha : Par a a') : Par (Dep.inst b a) (Dep.inst b' a') :=
  hb.sub (fun | 0 => ha | _+1 => .var)

/-- The predecessor is #1 and the recursive result is #0. -/
theorem Par.inst2 (hs : Par s s') (hn : Par n n') (hi : Par ih ih') :
    Par (Dep.inst2 s n ih) (Dep.inst2 s' n' ih') :=
  hs.sub (fun | 0 => hi | 1 => hn | _+2 => .var)

/-! ## Complete development and the diamond property -/

/-- Complete development contracts the redexes visible in the original term.
A recursive call created by unfolding a successor waits for the next round. -/
def cd : E → E
  | .var i => .var i
  | .univ i => .univ i
  | .bool => .bool
  | .lit b => .lit b
  | .pi A B => .pi (cd A) (cd B)
  | .lam b => .lam (cd b)
  | .app (.lam b) a => inst (cd b) (cd a)
  | .app f a => .app (cd f) (cd a)
  | .ite (.lit true) t _ => cd t
  | .ite (.lit false) _ e => cd e
  | .ite c t e => .ite (cd c) (cd t) (cd e)
  | .elim _ (.lit true) t _ => cd t
  | .elim _ (.lit false) _ e => cd e
  | .elim P c t e => .elim (cd P) (cd c) (cd t) (cd e)
  | .sigma A B => .sigma (cd A) (cd B)
  | .pair a b => .pair (cd a) (cd b)
  | .fst (.pair a _) => cd a
  | .fst p => .fst (cd p)
  | .snd (.pair _ b) => cd b
  | .snd p => .snd (cd p)
  | .id A a b => .id (cd A) (cd a) (cd b)
  | .refl a => .refl (cd a)
  | .transport _ (.refl _) r => cd r
  | .transport P h r => .transport (cd P) (cd h) (cd r)
  | .ann t _ => cd t
  | .nat => .nat
  | .zero => .zero
  | .succ n => .succ (cd n)
  | .natrec _ z _ .zero => cd z
  | .natrec P z s (.succ n) => inst2 (cd s) (cd n) (.natrec (cd P) (cd z) (cd s) (cd n))
  | .natrec P z s n => .natrec (cd P) (cd z) (cd s) (cd n)
  | .unit => .unit
  | .tt => .tt
  | .empty => .empty
  | .absurd A e => .absurd (cd A) (cd e)

/-- Any parallel step can finish the development in one further parallel step. -/
theorem Par.triangle (h : Par t u) : Par u (cd t) := by
  induction h with
  | var => exact .var
  | univ => exact .univ
  | bool => exact .bool
  | lit => exact .lit
  | pi _ _ iA iB => exact .pi iA iB
  | lam _ ib => exact .lam ib
  | app hf _ iF ia =>
    cases hf <;> try exact .app iF ia
    cases iF with
    | lam ib => exact .beta ib ia
  | ite hc _ _ ic it ie =>
    cases hc <;> try exact .ite ic it ie
    rename_i b
    cases b
    · exact .iteFalse ie
    · exact .iteTrue it
  | elim _ hc _ _ iP ic it ie =>
    cases hc <;> try exact .elim iP ic it ie
    rename_i b
    cases b
    · exact .elimFalse ie
    · exact .elimTrue it
  | sigma _ _ iA iB => exact .sigma iA iB
  | pair _ _ ia ib => exact .pair ia ib
  | fst hp ip =>
    cases hp <;> try exact .fst ip
    cases ip with
    | pair ia _ => exact .fstPair ia
  | snd hp ip =>
    cases hp <;> try exact .snd ip
    cases ip with
    | pair _ ib => exact .sndPair ib
  | id _ _ _ iA ia ib => exact .id iA ia ib
  | refl _ ia => exact .refl ia
  | transport _ hh _ iP ih ir =>
    cases hh <;> try exact .transport iP ih ir
    exact .transportRefl ir
  | ann _ _ it _ => exact .annErase it
  | nat => exact .nat
  | zero => exact .zero
  | succ _ i => exact .succ i
  | natrec _ _ _ hn iP iz is' in' =>
    cases hn <;> try exact .natrec iP iz is' in'
    · exact .natrecZero iz
    · cases in' with
      | succ ik => exact .natrecSucc iP iz is' ik
  | unit => exact .unit
  | tt => exact .tt
  | empty => exact .empty
  | absurd _ _ iA ie => exact .absurd iA ie
  | beta _ _ ib ia => exact ib.inst ia
  | iteTrue _ it | elimTrue _ it | annErase _ it => exact it
  | iteFalse _ ie | elimFalse _ ie => exact ie
  | fstPair _ ia => exact ia
  | sndPair _ ib => exact ib
  | transportRefl _ ir => exact ir
  | natrecZero _ iz => exact iz
  | natrecSucc _ _ _ _ iP iz is' in' =>
    exact is'.inst2 in' (.natrec iP iz is' in')

theorem Par.develop (t : E) : Par t (cd t) := (Par.rfl t).triangle

theorem Par.diamond (hu : Par t u) (hv : Par t v) :
    ∃ w, Par u w ∧ Par v w :=
  ⟨cd t, hu.triangle, hv.triangle⟩

end Dep
