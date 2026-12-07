import Universes
namespace Core

inductive Failure where
  | mismatch
  | exhausted
  deriving DecidableEq, Repr

abbrev Result := Except Failure

def tick (t : E) : Option {u // Red t u} :=
  match t with
  | .name 0 => some ⟨_, .delta⟩
  | .app (.lam b) a => some ⟨instantiate b a, .beta⟩
  | .app f a => (tick f).map fun ⟨g, s⟩ => ⟨.app g a, .fn s⟩
  | _ => none

def head (fuel : Nat) (t : E) : Result {u // Path t u} := by
  skip

def compareHeads (fuel : Nat) (a b : E) : Result (PLift (Join Path a b)) := by
  skip

abbrev Synth (Γ : List E) (t : E) := {A // Has Path Γ t A}
abbrev Classifies (Γ : List E) (A : E) := {i // Has Path Γ A (.univ i)}

mutual
  def synth : (depth fuel : Nat) → (Γ : List E) → (t : E) → Result (Synth Γ t)
    | 0, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t =>
      match t with
      | .var i =>
        match h : lookup Γ i with
        | some A => .ok ⟨A, .var h⟩
        | none => .error .mismatch
      | .univ i => .ok ⟨.univ (i+1), .sort⟩
      | .name 0 => .ok ⟨.univ 1, .alias⟩
      | .name (_+1) | .lam _ => .error .mismatch
      | .pi A B => do
        let ⟨i,ha⟩ ← classify d fuel Γ A
        let ⟨j,hb⟩ ← classify d fuel (A :: Γ) B
        return ⟨.univ (max i j), .pi ha hb⟩
      | .app f a => by
        skip

  def checks : (depth fuel : Nat) → (Γ : List E) → (t A : E) → Result (PLift (Has Path Γ t A))
    | 0, _, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t, A =>
      match t with
      | .lam b => by
        skip
      | other => do
        let ⟨B,h⟩ ← synth d fuel Γ other
        let eq ← compareHeads fuel B A
        return ⟨.conv h eq.down⟩

  def classify : (depth fuel : Nat) → (Γ : List E) → (t : E) → Result (Classifies Γ t)
    | 0, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t => do
      let ⟨A,h⟩ ← synth d fuel Γ t
      let ⟨u,p⟩ ← head fuel A
      match eq : u with
      | .univ i => return ⟨i,.conv h ⟨_,eq ▸ p,.refl⟩⟩
      | _ => throw .mismatch
end

def context (depth fuel : Nat) : (Γ : List E) → Result (PLift (WF Path Γ))
  | [] => .ok ⟨.nil⟩
  | A :: Γ => do
    let w ← context depth fuel Γ
    let ⟨_,h⟩ ← classify depth fuel Γ A
    return ⟨.cons w.down h⟩

def inferCore (d k : Nat) (Γ : List E) (t : E) : Result E := do
  let _ ← context d k Γ
  let ans ← synth d k Γ t
  return ans.val

def checkCore (d k : Nat) (Γ : List E) (t A : E) : Result Unit := do
  let _ ← context d k Γ
  let _ ← classify d k Γ A
  let _ ← checks d k Γ t A
  return ()

theorem aliasAccepted : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := by
  skip

theorem aliasExhausted : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := by
  skip

theorem piResult : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) =
    .ok (.univ 0) := by
  skip

-- 확인 문제 · head의 연료가 0일 때 univ 1과 name 0이 같은 응답을 주는가?
theorem fuelBoundary : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted := by
  skip

end Core
