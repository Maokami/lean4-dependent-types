import DTBook.Ch06

/-!
# Chapter 6 · Solutions

Every declaration of the exercise sheet and the homework sheet, with the same header, proved.
-/

namespace Dep

/-! ## Exercise 6.1 -/

-- The packet is a value, so β puts it for `p`; then the first projection and the case select the
-- second branch `λg. g true`, the second projection returns `flip`, and two more β steps and the
-- conditional finish.
theorem consume_flip :
    Steps (.app consume (.pair (.lit false) flipBit)) (.lit false) :=
  .head (.beta (.pair .lit .lam))
   (.head (.appFun (.elimCond (.fstPair .lit .lam)))
    (.head (.appFun .elimFalse)
     (.head (.appArg .lam (.sndPair .lit .lam))
      (.head (.beta .lam) (.head (.beta .lit) (.head .iteTrue .refl))))))

-- Pair-L computes `m`; then the five steps of the consumer as in Example 6.1.
theorem consume_m_runs :
    Steps (.app consume (.pair m (.lit true))) (.lit true) :=
  .head (.appArg .lam (.pairL .iteFalse))
   (.head (.beta (.pair .lit .lit))
    (.head (.appFun (.elimCond (.fstPair .lit .lit)))
     (.head (.appFun .elimTrue)
      (.head (.appArg .lam (.sndPair .lit .lit)) (.head (.beta .lit) .refl)))))

-- The answer `true` has the type `T(m)`: `Bool ≡ T(true) ≡ T(m)`. Then Σ-Intro gives the packet
-- and Π-Elim with the arrow `Packet → Bool` the call.
theorem consume_m_typed : Has [] (.app consume (.pair m (.lit true))) .bool :=
  .app (B := .bool) consume_typed
    (.pair Packet_typed m_typed
      (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed)))

/-! ## Exercise 6.2 -/

def letPair (p e : E) : E := inst (sub (lift (single (.fst p))) e) (.snd p)

-- The proof of Lemma 5.4: `#0` goes to `a`, which has type `A`, and the other indices are
-- lowered; instantiating the raised entry `ren succ A` gives `A` back.
theorem single_ok (ha : Has Γ a A) : SubOK Γ (single a) (A :: Γ) := by
  intro i C hl
  cases hl with
  | here =>
    show Has Γ a (Dep.inst (ren Nat.succ A) a)
    rw [inst_ren_succ]
    exact ha
  | there hl =>
    show Has Γ (.var _) (Dep.inst (ren Nat.succ _) a)
    rw [inst_ren_succ]
    exact .var hl

-- First substitution: `fst p : Bool` for `b`, lifted under `r`. The new context starts with the
-- type of `r` after the substitution, which is `T(fst p)`. Second substitution: `snd p` has
-- that type by Σ-Snd, so `Has.inst` finishes.
theorem letPair_typed (hp : Has Γ p Packet) (he : Has (T (.var 0) :: .bool :: Γ) e C) :
    Has Γ (letPair p e) (inst (sub (lift (single (.fst p))) C) (.snd p)) := by
  have h1 := he.subst (SubOK.lift (A := T (.var 0)) (single_ok (Has.fst hp)))
  exact Has.inst (Has.snd (B := T (.var 0)) hp) h1

-- `sub (lift σ) (.var 0)` is `.var 0`, and instantiating `#0` gives `snd p`.
theorem letPair_answer : letPair pairTT (.var 0) = .snd pairTT := rfl

/-! ## Exercise 6.3 -/

-- Congruence of the conditional with `fst ⟨true, true⟩ ≡ true`, then `T(true) ≡ Bool`.
theorem T_fst_pairTT : Conv (T (.fst pairTT)) .bool :=
  .trans (.ite .fstPair .refl .refl) T_true

-- Σ-Snd gives `T(fst ⟨true, true⟩)`, which converts to `Bool`.
theorem sndTT_bool : Has [] (.snd pairTT) .bool :=
  .conv (.snd (A := .bool) (B := T (.var 0)) pairTT_typed) T_fst_pairTT .bool

-- The type of the component is `T(fst ⟨false, flip⟩) ≡ T(false) ≡ Bool → Bool`.
theorem sndFlip_call :
    Has [] (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) .bool :=
  .app (B := .bool)
    (.conv (.snd (A := .bool) (B := T (.var 0))
      (.pair Packet_typed .lit
        (.conv flipBit_typed (.symm T_false) (T_typed .lit))))
      (.trans (.ite .fstPair .refl .refl) T_false) arr_bool_typed) .lit

-- Snd-Pair in function position, then the call of Chapter 2.
theorem sndFlip_runs :
    Steps (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) (.lit false) :=
  .head (.appFun (.sndPair .lit .lam))
    (.head (.beta .lit) (.head .iteTrue .refl))

/-! ## Exercise 6.4 -/

def swap : E := .lam (.pair (.snd (.var 0)) (.fst (.var 0)))

-- In `Bool × Bool` both components are Booleans, so `snd p : Bool` after instantiation, and the
-- family `.bool` raised by one index is `.bool` again.
theorem swap_typed : Has Γ swap (arr (.sigma .bool .bool) (.sigma .bool .bool)) := by
  have hS : Has Γ (.sigma .bool .bool) (.univ 0) :=
    Has.sigma (i := 0) (j := 0) .bool .bool
  have hS' : Has (.sigma .bool .bool :: Γ) (.sigma .bool .bool) (.univ 0) :=
    Has.sigma (i := 0) (j := 0) .bool .bool
  have hp : Has (.sigma .bool .bool :: Γ) (.var 0) (.sigma .bool .bool) := .var .here
  exact .lam (Has.pi (i := 0) (j := 0) hS hS')
    (.pair hS' (.snd (B := .bool) hp) (.fst hp))

-- β puts the pair for `p`; both projections then compute inside the new pair, left to right.
theorem swap_runs :
    Steps (.app swap (.pair (.lit true) (.lit false))) (.pair (.lit false) (.lit true)) :=
  .head (.beta (.pair .lit .lit))
   (.head (.pairL (.sndPair .lit .lit))
    (.head (.pairR .lit (.fstPair .lit .lit)) .refl))


/-! ## Homework 6.5 -/

def Packet2 : E := .sigma .bool (.sigma (T (.var 0)) .bool)

-- Σ-Form twice: the inner family `.bool` is a type under two binders, and `T(#0)` is a type
-- under one binder by Theorem 4.3.
theorem Packet2_typed : Has Γ Packet2 (.univ 0) :=
  Has.sigma (i := 0) (j := 0) .bool
    (Has.sigma (i := 0) (j := 0) (T_typed (.var .here)) .bool)

-- The inner pair is checked against the inner Σ-type with `m` for the mode: its first
-- component is `true : T(m)` by conversion, its second `false : Bool`, and the inner formation
-- premise is `Σ_:T(m).Bool : U₀`.
theorem packet2_m :
    Has [] (.pair m (.pair (.lit true) (.lit false))) Packet2 :=
  .pair Packet2_typed m_typed
    (.pair (Has.sigma (i := 0) (j := 0) (T_typed m_typed) .bool)
      (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed)) .lit)

-- `snd #0` has type `Σ_:T(fst #0).Bool`, and a second `snd` of it has the type `Bool`.
theorem packet2_bit : Has [Packet2] (.snd (.snd (.var 0))) .bool :=
  .snd (A := T (.fst (.var 0))) (B := .bool)
    (.snd (A := .bool) (B := .sigma (T (.var 0)) .bool) (.var .here))

/-! ## Homework 6.6 -/

-- Conversion is a congruence for the conditional; the branches `Bool` and `Bool → Bool` are
-- unchanged.
theorem T_congr (h : Conv a a') : Conv (T a) (T a') := .ite h .refl .refl

-- `b : T(a)` is bridged to `T(a')` by the conversion rule with `T_congr`; the premise that
-- `T(a')` is a type comes from Theorem 4.3.
theorem packet_first_conv (ha : Has Γ a .bool) (hb : Has Γ b (T a)) (h : Conv a a')
    (ha' : Has Γ a' .bool) : Has Γ (.pair a' b) Packet :=
  .pair Packet_typed ha' (.conv hb (T_congr h) (T_typed ha'))

-- The answer `true` has the type `T(m)`: `Bool ≡ T(true) ≡ T(m)`.
theorem packet_m_true : Has [] (.pair m (.lit true)) Packet :=
  .pair Packet_typed m_typed (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed))

-- The first step of `⟨m, true⟩` replaces `m` by `true`, and `m ≡ true` is `m_conv`.
theorem packet_after_step : Has [] (.pair (.lit true) (.lit true)) Packet :=
  packet_first_conv m_typed (.conv .lit (.symm (.trans T_m T_true)) (T_typed m_typed)) m_conv .lit

end Dep

namespace LeanPairs

/-! ## Homework 6.7 -/

def checkWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨i, h⟩
  | .isFalse _ => none

def checkIndex (n i : Nat) : Option (Fin n) := checkWith n i (Nat.decLt i n)

def getChecked (xs : (n : Nat) × Vector α n) (i : Nat) : Option α :=
  (checkIndex xs.1 i).map xs.2.get

-- Cases on the evidence: with `isTrue` the result is `some ⟨i, _⟩`, whose number is `i`; with
-- `isFalse` the hypothesis equates `none` and `some p`.
theorem checkWith_val {n i : Nat} {p : Fin n} (d : Decidable (i < n))
    (h : checkWith n i d = some p) : p.val = i := by
  cases d with
  | isTrue hlt => cases h; rfl
  | isFalse hge => contradiction

-- With `isTrue` the check succeeds and `n ≤ i` is false; with `isFalse` both sides are true.
theorem checkWith_none {n i : Nat} (d : Decidable (i < n)) :
    checkWith n i d = none ↔ n ≤ i := by
  cases d with
  | isTrue hlt => simp [checkWith, Nat.not_le_of_lt hlt]
  | isFalse hge => simp [checkWith, Nat.le_of_not_lt hge]

-- The statements for `checkIndex` are the lemmas at the evidence `Nat.decLt i n`.
theorem checkIndex_val {n i : Nat} {p : Fin n} (h : checkIndex n i = some p) : p.val = i :=
  checkWith_val _ h

theorem checkIndex_none (n i : Nat) : checkIndex n i = none ↔ n ≤ i := checkWith_none _

-- Unfold the lookup and replace the result of the check by `some p`.
theorem getChecked_some (xs : (n : Nat) × Vector α n) {i : Nat} {p : Fin xs.1}
    (h : checkIndex xs.1 i = some p) : getChecked xs i = some (xs.2.get p) := by
  simp [getChecked, h]

/-! ## Homework 6.8 -/

def checkZeroWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) h⟩
  | .isFalse _ => none

def checkZero (n i : Nat) : Option (Fin n) := checkZeroWith n i (Nat.decLt i n)

-- Cases on the evidence: `isTrue` returns the position `0`; `isFalse` contradicts `i < n`.
theorem checkZero_succeeds {n i : Nat} (h : i < n) : ∃ p, checkZero n i = some p := by
  unfold checkZero
  cases Nat.decLt i n with
  | isTrue hlt => exact ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) hlt⟩, rfl⟩
  | isFalse hge => exact absurd h hge

-- The instance `n = 3`, `i = 2`: the number of the result is `0`, not `2`.
theorem checkZero_not_value : ¬ ∀ (n i : Nat) (p : Fin n), checkZero n i = some p → p.val = i := by
  intro h
  have := h 3 2 ⟨0, by decide⟩ rfl
  contradiction

-- `n ≤ n`, so the exact-failure lemma applies.
theorem checkIndex_at_length (n : Nat) : checkIndex n n = none :=
  (checkIndex_none n n).2 (Nat.le_refl n)

-- The length is `0`, so `0 ≤ i` and the check fails.
theorem getChecked_empty (i : Nat) :
    getChecked (⟨0, (#v[] : Vector Nat 0)⟩ : (n : Nat) × Vector Nat n) i = none := by
  have h : checkIndex 0 i = none := (checkIndex_none 0 i).2 (Nat.zero_le i)
  simp [getChecked, h]

end LeanPairs
