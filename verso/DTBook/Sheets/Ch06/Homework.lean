import DTBook.Ch06

/-!
# Chapter 6 · Homework sheet

Problems that extend the language of Chapter 6 and move the checked lookup of the vectors of
Section 6.7 to dependent pairs. Replace each `sorry` by a definition or a proof.
-/

namespace Dep

/-! ## Homework 6.5 (A packet with a second field)

A device adds a checksum bit to every packet: `Packet2 = Σb:Bool. (T(b) × Bool)`, a pair of
the mode and a pair of the answer and the bit. The inner product ignores its variable, so in
de Bruijn notation its family is `.bool` and its first component `T (.var 0)` lives under
the binder of the outer Σ.

Prove that `Packet2` is a type in every context. Type the packet `⟨m, ⟨true, false⟩⟩`, an
element of `Packet2`: the inner pair is checked against the inner Σ-type with the first
component of the outer pair substituted. Then show that the bit of a packet in the context
`[Packet2]`, `snd (snd #0)`, has type `Bool`: Σ-Snd gives the inner Σ-type with `fst #0`
substituted, and after one more projection the family `.bool` has no variable left. -/

def Packet2 : E := .sigma .bool (.sigma (T (.var 0)) .bool)

theorem Packet2_typed : Has Γ Packet2 (.univ 0) := sorry

theorem packet2_m :
    Has [] (.pair m (.pair (.lit true) (.lit false))) Packet2 := sorry

theorem packet2_bit : Has [Packet2] (.snd (.snd (.var 0))) .bool := sorry

/-! ## Homework 6.6 (Changing the first component)

An execution step in the first component of a pair changes the type that the second component
must have (Section 6.6). Prove the general statement for packets: if `⟨a, b⟩` is a packet whose
answer `b : T(a)`, and `a` converts to `a'` (a Boolean), then `⟨a', b⟩` is a packet too. The
conversion needed is a congruence of the conditional, `T(a) ≡ T(a')`. Then type the packet
`⟨m, true⟩` and the packet `⟨true, true⟩` after its first step, and say in a comment where
`Conv.ite` and the conversion rule enter. -/

theorem T_congr (h : Conv a a') : Conv (T a) (T a') := sorry

theorem packet_first_conv (ha : Has Γ a .bool) (hb : Has Γ b (T a)) (h : Conv a a')
    (ha' : Has Γ a' .bool) : Has Γ (.pair a' b) Packet := sorry

theorem packet_m_true : Has [] (.pair m (.lit true)) Packet := sorry

theorem packet_after_step : Has [] (.pair (.lit true) (.lit true)) Packet := sorry

end Dep

namespace LeanPairs

/-! ## Homework 6.7 (Checked lookup with a stored length)

The check works from comparison evidence. `Nat.decLt i n` is Lean's comparison of `i` and `n`
with its evidence: a value of the two-constructor type `Decidable (i < n)`, which is either
`isTrue h` with `h : i < n` or `isFalse h` with `h : ¬ i < n`. The function `checkWith` matches
on such a value, like `lastOf` in Section 6.7 matches on a length, and `checkIndex n i` returns
the position `i` of `Fin n` when `i < n` and `none` otherwise. The lookup `getChecked` takes a
vector with its length as a dependent pair, so the length that the check compares with is the
first component of the argument.

Prove value preservation (a successful check returns the number it was given) and exact failure
(the check fails exactly when `n ≤ i`) for `checkWith` and an arbitrary piece of evidence, by
`cases` on it; the statements for `checkIndex` follow. Then prove that a successful lookup
returns the element at the position that the check produced. -/

def checkWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨i, h⟩
  | .isFalse _ => none

def checkIndex (n i : Nat) : Option (Fin n) := checkWith n i (Nat.decLt i n)

def getChecked (xs : (n : Nat) × Vector α n) (i : Nat) : Option α :=
  (checkIndex xs.1 i).map xs.2.get

theorem checkWith_val {n i : Nat} {p : Fin n} (d : Decidable (i < n))
    (h : checkWith n i d = some p) : p.val = i := sorry

theorem checkWith_none {n i : Nat} (d : Decidable (i < n)) :
    checkWith n i d = none ↔ n ≤ i := sorry

theorem checkIndex_val {n i : Nat} {p : Fin n} (h : checkIndex n i = some p) : p.val = i :=
  sorry

theorem checkIndex_none (n i : Nat) : checkIndex n i = none ↔ n ≤ i := sorry

theorem getChecked_some (xs : (n : Nat) × Vector α n) {i : Nat} {p : Fin xs.1}
    (h : checkIndex xs.1 i = some p) : getChecked xs i = some (xs.2.get p) := sorry

/-! ## Homework 6.8 (Range and value are different properties)

A wrong check returns the position `0` whenever `i < n`. Prove that it succeeds whenever
`i < n`, so the range property holds. (A `Fin n` is always below `n`, so the result is in range
whenever it exists.) But it does not preserve values: for `n = 3` and `i = 2` the number of the
returned position is `0`, which contradicts the statement of `checkIndex_val` for `checkZero`.
Finally show that the correct check fails at the boundary `i = n`, and that `getChecked` of
the empty vector fails at every index. -/

def checkZeroWith (n i : Nat) : Decidable (i < n) → Option (Fin n)
  | .isTrue h => some ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le i) h⟩
  | .isFalse _ => none

def checkZero (n i : Nat) : Option (Fin n) := checkZeroWith n i (Nat.decLt i n)

theorem checkZero_succeeds {n i : Nat} (h : i < n) : ∃ p, checkZero n i = some p := sorry

theorem checkZero_not_value : ¬ ∀ (n i : Nat) (p : Fin n), checkZero n i = some p → p.val = i :=
  sorry

theorem checkIndex_at_length (n : Nat) : checkIndex n n = none := sorry

theorem getChecked_empty (i : Nat) :
    getChecked (⟨0, (#v[] : Vector Nat 0)⟩ : (n : Nat) × Vector Nat n) i = none := sorry

end LeanPairs
