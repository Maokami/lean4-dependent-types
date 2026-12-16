import DTBook.Lang.DepMeta

namespace Dep.Check

/-- A successful answer, a failed test, or an unfinished search. -/
inductive Result (α : Type) where
  | ok (value : α)
  | mismatch
  | exhausted
  deriving DecidableEq, Repr

def Result.bind (r : Result α) (next : α → Result β) : Result β :=
  match r with
  | .ok a => next a
  | .mismatch => .mismatch
  | .exhausted => .exhausted

instance : Monad Result where
  pure := .ok
  bind := Result.bind

/-- One conversion step. With `deep = false`, only the head and its demands are visited. -/
def next (deep : Bool) (t : E) : Option {u // Conv t u} :=
  match t with
  | .ann t _ => some ⟨t, .annErase⟩
  | .app (.lam b) a => some ⟨inst b a, .beta⟩
  | .app f a =>
      match next deep f with
      | some ⟨f', hf⟩ => some ⟨.app f' a, .app hf .refl⟩
      | none =>
          if deep then (next deep a).map (fun ⟨a', ha⟩ => ⟨.app f a', .app .refl ha⟩)
          else none
  | .ite (.lit true) t _ => some ⟨t, .iteTrue⟩
  | .ite (.lit false) _ e => some ⟨e, .iteFalse⟩
  | .ite c t e =>
      match next deep c with
      | some ⟨c', hc⟩ => some ⟨.ite c' t e, .ite hc .refl .refl⟩
      | none =>
          if deep then
            match next deep t with
            | some ⟨t', ht⟩ => some ⟨.ite c t' e, .ite .refl ht .refl⟩
            | none => (next deep e).map (fun ⟨e', he⟩ => ⟨.ite c t e', .ite .refl .refl he⟩)
          else none
  | .elim _ (.lit true) t _ => some ⟨t, .elimTrue⟩
  | .elim _ (.lit false) _ e => some ⟨e, .elimFalse⟩
  | .elim P c t e =>
      match next deep c with
      | some ⟨c', hc⟩ => some ⟨.elim P c' t e, .elim .refl hc .refl .refl⟩
      | none =>
          if deep then
            match next deep P with
            | some ⟨P', hP⟩ => some ⟨.elim P' c t e, .elim hP .refl .refl .refl⟩
            | none =>
                match next deep t with
                | some ⟨t', ht⟩ => some ⟨.elim P c t' e, .elim .refl .refl ht .refl⟩
                | none => (next deep e).map (fun ⟨e', he⟩ => ⟨.elim P c t e', .elim .refl .refl .refl he⟩)
          else none
  | .fst (.pair a _) => some ⟨a, .fstPair⟩
  | .fst p => (next deep p).map (fun ⟨p', hp⟩ => ⟨.fst p', .fst hp⟩)
  | .snd (.pair _ b) => some ⟨b, .sndPair⟩
  | .snd p => (next deep p).map (fun ⟨p', hp⟩ => ⟨.snd p', .snd hp⟩)
  | .transport _ (.refl _) r => some ⟨r, .transportRefl⟩
  | .transport P h r =>
      match next deep h with
      | some ⟨h', hh⟩ => some ⟨.transport P h' r, .transport .refl hh .refl⟩
      | none =>
          if deep then
            match next deep P with
            | some ⟨P', hP⟩ => some ⟨.transport P' h r, .transport hP .refl .refl⟩
            | none => (next deep r).map (fun ⟨r', hr⟩ => ⟨.transport P h r', .transport .refl .refl hr⟩)
          else none
  | .pi A B =>
      if deep then
        match next deep A with
        | some ⟨A', hA⟩ => some ⟨.pi A' B, .pi hA .refl⟩
        | none => (next deep B).map (fun ⟨B', hB⟩ => ⟨.pi A B', .pi .refl hB⟩)
      else none
  | .sigma A B =>
      if deep then
        match next deep A with
        | some ⟨A', hA⟩ => some ⟨.sigma A' B, .sigma hA .refl⟩
        | none => (next deep B).map (fun ⟨B', hB⟩ => ⟨.sigma A B', .sigma .refl hB⟩)
      else none
  | .lam b =>
      if deep then (next deep b).map (fun ⟨b', hb⟩ => ⟨.lam b', .lam hb⟩)
      else none
  | .pair a b =>
      if deep then
        match next deep a with
        | some ⟨a', ha⟩ => some ⟨.pair a' b, .pair ha .refl⟩
        | none => (next deep b).map (fun ⟨b', hb⟩ => ⟨.pair a b', .pair .refl hb⟩)
      else none
  | .id A a b =>
      if deep then
        match next deep A with
        | some ⟨A', hA⟩ => some ⟨.id A' a b, .id hA .refl .refl⟩
        | none =>
            match next deep a with
            | some ⟨a', ha⟩ => some ⟨.id A a' b, .id .refl ha .refl⟩
            | none => (next deep b).map (fun ⟨b', hb⟩ => ⟨.id A a b', .id .refl .refl hb⟩)
      else none
  | .refl a =>
      if deep then (next deep a).map (fun ⟨a', ha⟩ => ⟨.refl a', .reflCong ha⟩)
      else none
  | .succ n =>
      if deep then (next deep n).map (fun ⟨n', hn⟩ => ⟨.succ n', .succ hn⟩)
      else none
  | .natrec _ z _ .zero => some ⟨z, .natrecZero⟩
  -- Conversion can unfold at any successor. Execution first needs a value.
  | .natrec P z s (.succ n) => some ⟨inst2 s n (.natrec P z s n), .natrecSucc⟩
  | .natrec P z s n =>
      match next deep n with
      | some ⟨n', hn⟩ => some ⟨.natrec P z s n', .natrec .refl .refl .refl hn⟩
      | none =>
          if deep then
            match next deep P with
            | some ⟨P', hP⟩ => some ⟨.natrec P' z s n, .natrec hP .refl .refl .refl⟩
            | none =>
                match next deep z with
                | some ⟨z', hz⟩ => some ⟨.natrec P z' s n, .natrec .refl hz .refl .refl⟩
                | none => (next deep s).map (fun ⟨s', hs⟩ =>
                    ⟨.natrec P z s' n, .natrec .refl .refl hs .refl⟩)
          else none
  | .absurd A e =>
      match next deep e with
      | some ⟨e', he⟩ => some ⟨.absurd A e', .absurd .refl he⟩
      | none =>
          if deep then (next deep A).map (fun ⟨A', hA⟩ => ⟨.absurd A' e, .absurd hA .refl⟩)
          else none
  | .var _ | .univ _ | .bool | .lit _ | .nat | .zero | .unit | .tt | .empty => none

/-- Compose at most `fuel` steps, then test whether the selected traversal has stopped. -/
def reduce (deep : Bool) (fuel : Nat) (t : E) : Result {u // Conv t u} :=
  match next deep t with
  | none => .ok ⟨t, .refl⟩
  | some ⟨u, h⟩ =>
      match fuel with
      | 0 => .exhausted
      | n+1 => (reduce deep n u).bind (fun ⟨v, k⟩ => .ok ⟨v, .trans h k⟩)

/-- Expose the head without traversing the children of a visible constructor. -/
def whnf (fuel : Nat) (t : E) : Result {u // Conv t u} :=
  reduce false fuel t

/-- A conversion in a success payload. The proof is erased during execution. -/
structure Certificate (A B : E) : Type where
  proof : Conv A B

/-- Use syntactic equality first, then bounded leftmost outermost reduction on both sides. -/
def compare (fuel : Nat) (A B : E) : Result (Certificate A B) :=
  if h : A = B then .ok ⟨h ▸ Conv.refl⟩
  else do
    let ⟨a, ha⟩ ← reduce true fuel A
    let ⟨b, hb⟩ ← reduce true fuel B
    if h : a = b then
      .ok ⟨.trans ha (.symm (h.symm ▸ hb))⟩
    else .mismatch

theorem compare_sound {fuel : Nat} {A B : E} {certificate : Certificate A B}
    (_h : compare fuel A B = .ok certificate) : Conv A B :=
  certificate.proof

/-- Context entries are stored before their own binder is added. -/
def lookup (Γ : List E) (i : Nat) : Result E :=
  match Γ, i with
  | [], _ => .mismatch
  | A :: _, 0 => .ok (ren Nat.succ A)
  | _ :: Γ, i+1 => (lookup Γ i).bind (fun A => .ok (ren Nat.succ A))

mutual

/-- Synthesis in a context whose entries have already been validated. -/
def inferCore (fuel : Nat) (Γ : List E) (t : E) : Result E :=
  match fuel with
  | 0 => .exhausted
  | n+1 =>
    match t with
    | .var i => lookup Γ i
    | .univ i => .ok (.univ (i+1))
    | .bool => .ok (.univ 0)
    | .lit _ => .ok .bool
    | .pi A B | .sigma A B => do
        let i ← classify n Γ A
        let j ← classify n (A :: Γ) B
        pure (.univ (max i j))
    | .ann t A => do
        let _ ← checkCore n Γ t A
        pure A
    | .app f a => do
        let F ← inferCore n Γ f
        let ⟨head, _⟩ ← whnf n F
        match head with
        | .pi A B =>
            let _ ← classify n Γ head
            let _ ← checkCore n Γ a A
            pure (inst B a)
        | _ => .mismatch
    | .ite c t e => do
        let _ ← checkCore n Γ c .bool
        let A ← inferCore n Γ t
        let _ ← checkCore n Γ e A
        pure A
    | .elim P c t e => do
        let _ ← checkCore n Γ c .bool
        let _ ← classify n (.bool :: Γ) P
        let _ ← checkCore n Γ t (inst P (.lit true))
        let _ ← checkCore n Γ e (inst P (.lit false))
        pure (inst P c)
    | .fst p => do
        let S ← inferCore n Γ p
        let ⟨head, _⟩ ← whnf n S
        match head with
        | .sigma A _ =>
            let _ ← classify n Γ head
            pure A
        | _ => .mismatch
    | .snd p => do
        let S ← inferCore n Γ p
        let ⟨head, _⟩ ← whnf n S
        match head with
        | .sigma _ B =>
            let _ ← classify n Γ head
            pure (inst B (.fst p))
        | _ => .mismatch
    | .id A a b => do
        let i ← classify n Γ A
        let _ ← checkCore n Γ a A
        let _ ← checkCore n Γ b A
        pure (.univ i)
    | .transport P h r => do
        let I ← inferCore n Γ h
        let ⟨head, _⟩ ← whnf n I
        match head with
        | .id A a b =>
            let _ ← classify n Γ head
            let _ ← classify n (A :: Γ) P
            let _ ← checkCore n Γ r (inst P a)
            pure (inst P b)
        | _ => .mismatch
    | .nat | .unit | .empty => .ok (.univ 0)
    | .zero => .ok .nat
    | .tt => .ok .unit
    | .succ k => do
        let _ ← checkCore n Γ k .nat
        pure .nat
    | .natrec P z s k => do
        let _ ← checkCore n Γ k .nat
        let _ ← classify n (.nat :: Γ) P
        let _ ← checkCore n Γ z (inst P .zero)
        let _ ← checkCore n (P :: .nat :: Γ) s (stepTy P)
        pure (inst P k)
    | .absurd A e => do
        let _ ← classify n Γ A
        let _ ← checkCore n Γ e .empty
        pure A
    | .lam _ | .pair _ _ | .refl _ => .mismatch

/-- Check the expected type's formation before using it. -/
def checkCore (fuel : Nat) (Γ : List E) (t A : E) : Result Unit :=
  match fuel with
  | 0 => .exhausted
  | n+1 => do
    let _ ← classify n Γ A
    match t with
    | .lam body =>
        let ⟨head, _⟩ ← whnf n A
        match head with
        | .pi dom cod =>
            let _ ← classify n Γ head
            checkCore n (dom :: Γ) body cod
        | _ => .mismatch
    | .pair a b =>
        let ⟨head, _⟩ ← whnf n A
        match head with
        | .sigma dom cod =>
            let _ ← classify n Γ head
            let _ ← checkCore n Γ a dom
            checkCore n Γ b (inst cod a)
        | _ => .mismatch
    | .refl a =>
        let ⟨head, _⟩ ← whnf n A
        match head with
        | .id carrier left right =>
            let _ ← classify n Γ head
            let _ ← checkCore n Γ a carrier
            let _ ← compare n a left
            let _ ← compare n a right
            pure ()
        | _ => .mismatch
    | .ite c t e =>
        let _ ← checkCore n Γ c .bool
        let _ ← checkCore n Γ t A
        checkCore n Γ e A
    | _ =>
        let B ← inferCore n Γ t
        let _ ← compare n B A
        pure ()

/-- Classify an expression by exposing a universe in its synthesized type. -/
def classify (fuel : Nat) (Γ : List E) (A : E) : Result Nat :=
  match fuel with
  | 0 => .exhausted
  | n+1 => do
    let U ← inferCore n Γ A
    let ⟨head, _⟩ ← whnf n U
    match head with
    | .univ i => pure i
    | _ => .mismatch

end

/-- Validate assumptions from oldest to newest. -/
def context (fuel : Nat) (Γ : List E) : Result Unit :=
  match fuel, Γ with
  | 0, _ => .exhausted
  | _+1, [] => .ok ()
  | n+1, A :: Γ => do
      let _ ← context n Γ
      let _ ← classify n Γ A
      pure ()

def infer (fuel : Nat) (Γ : List E) (t : E) : Result E := do
  let _ ← context fuel Γ
  inferCore fuel Γ t

def check (fuel : Nat) (Γ : List E) (t A : E) : Result Unit := do
  let _ ← context fuel Γ
  checkCore fuel Γ t A

end Dep.Check

