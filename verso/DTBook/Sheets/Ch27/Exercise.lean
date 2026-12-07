import DTBook.Ch27

/-!
# Chapter 6 · Exercise sheet

Computation and short proofs on the packet consumer of Chapter 6. Replace each `sorry` by a
proof or a definition. The definitions `read`, `T`, `m`, `Packet`, `consume`, `pairTT`, the
theorems `readerAt`, `consume_typed`, `packet_m_typed` and the facts of Chapters 4–5 are
available, together with the substitution lemma `Has.inst` (Lemma 5.4) and `Has.subst`.
-/

namespace Dep

/-! ## Exercise 6.1 (Running the consumer)

Execute the consumer by hand, one step per line, on the packet `⟨false, read false⟩` of
Example 6.2 and on the packet `⟨m, read m⟩` of Example 6.4, whose first component is not yet a
value. The first step of the second execution is Pair-L, and the answer `read m` runs after it.
Then prove the three statements below: the two executions, and the typing of the second call,
which combines Example 6.4 with Theorem 6.3. -/

theorem consume_false :
    Steps (.app consume (.pair (.lit false) (.app read (.lit false)))) (.lit false) := sorry

theorem consume_m_runs :
    Steps (.app consume (.pair m (.app read m))) (.lit true) := sorry

theorem consume_m_typed : Has [] (.app consume (.pair m (.app read m))) .bool := sorry

/-! ## Exercise 6.2 (Unpacking a pair with projections)

The construct `let ⟨b, r⟩ = p in e` binds the two components of a packet `p` in a body `e`
that lives in the context `Γ, b:Bool, r:T(b)`, that is, in the list `T (.var 0) :: .bool :: Γ`.
The definition below uses two substitutions: first the first component for `b`, then the second
component for `r`. Under the binder `r` the first substitution is the lifted substitution
`lift (single (.fst p))`.

First prove that `single a` sends `A :: Γ` to `Γ` when `a : A`; this is the heart of Lemma 5.4.
Then prove that the body keeps its type: the type `C` of `e` is also substituted in two steps.
The type of `r` after the first substitution is `T(fst p)`, and `snd p` has exactly that type
by Σ-Snd. -/

def letPair (p e : E) : E := inst (sub (lift (single (.fst p))) e) (.snd p)

theorem single_ok (ha : Has Γ a A) : SubOK Γ (single a) (A :: Γ) := sorry

theorem letPair_typed (hp : Has Γ p Packet) (he : Has (T (.var 0) :: .bool :: Γ) e C) :
    Has Γ (letPair p e) (inst (sub (lift (single (.fst p))) C) (.snd p)) := sorry

/-! As a check, the body `r`, which is the index `#0`, unpacks to the second component. -/

theorem letPair_answer : letPair pairTT (.var 0) = .snd pairTT := sorry

/-! ## Exercise 6.3 (Projections inside types)

Section 6.3 turns `T(fst ⟨false, flip⟩)` into `T(false)` by congruence of the conditional and
the equation `fst ⟨a, b⟩ ≡ a`. Do the same for the packet `⟨true, true⟩` and prove that the
projection `snd ⟨true, true⟩` is a Boolean. Then type and execute the call of the second
component of `⟨false, flip⟩` on the signal `true`. -/

theorem T_fst_pairTT : Conv (T (.fst pairTT)) .bool := sorry

theorem sndTT_bool : Has [] (.snd pairTT) .bool := sorry

theorem sndFlip_call :
    Has [] (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) .bool := sorry

theorem sndFlip_runs :
    Steps (.app (.snd (.pair (.lit false) flipBit)) (.lit true)) (.lit false) := sorry

/-! ## Exercise 6.4 (A pair without dependence)

When the family ignores its variable, `Σx:Bool.Bool` is the product of two Booleans, and
Σ-Snd gives `snd p` the type `Bool` itself: the family is `.bool`, so `inst .bool (.fst p)`
is `.bool`. Define the function `swap = λp. ⟨snd p, fst p⟩`, derive its type
`(Σx:Bool.Bool) → (Σx:Bool.Bool)`, and execute it on `⟨true, false⟩`. -/

def swap : E := sorry

theorem swap_typed : Has Γ swap (arr (.sigma .bool .bool) (.sigma .bool .bool)) := sorry

theorem swap_runs :
    Steps (.app swap (.pair (.lit true) (.lit false))) (.pair (.lit false) (.lit true)) := sorry

end Dep
