import DTBook.Ch11

/-! # Chapter 11 · Solutions -/

namespace Dep.Ch11Sheets
open Check

def fork11 : E := .ite (.lit true) (.ann .tt .unit) .tt

def left11 : E := .ann .tt .unit

def right11 : E := .ite (.lit true) .tt .tt

/-! ## 11.1

First contract the root, then instead erase the selected annotation under the conditional. Give both steps and join them at tt by writing each path explicitly. -/

theorem forkLeft11 : Par fork11 left11 := .iteTrue (Par.rfl _)

theorem forkRight11 : Par fork11 right11 := .ite .lit (.annErase .tt) .tt

theorem forkJoin11 : ParStar left11 .tt ∧ ParStar right11 .tt := ⟨(Par.annErase .tt).star, (Par.iteTrue .tt).star⟩

/-! ## 11.2

Reduce each reply type. Use head separation on Bool and the product you obtained, then transfer the contradiction back along the conversions. -/

theorem replyHeads11 (h : Conv .bool (arr .bool .bool)) : False := by
  cases h.separation (k := .bool) (l := .pi) rfl rfl

theorem repliesDifferent11 : ¬ Conv (T (.lit true)) (T (.lit false)) := fun h => replyHeads11 ((Conv.symm T_true).trans (h.trans T_false))

/-! ## 11.3

Fill the Bool, product and Nat rows of the canonical forms table. The type A of the value may itself require conversion. -/

theorem boolValue11 (h : Has [] t A) (v : Value t) (c : Conv A .bool) :
    ∃ b, t = .lit b := by
  cases h.canonical v c (show form .bool = some .bool from rfl)
  exact ⟨_, rfl⟩

theorem functionValue11 (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    ∃ b, t = .lam b := by
  cases h.canonical v c (show form (.pi B C) = some .pi from rfl)
  exact ⟨_, rfl⟩

theorem natValue11 (h : Has [] t A) (v : Value t) (c : Conv A .nat) :
    t = .zero ∨ ∃ k, t = .succ k ∧ Value k := by
  cases h.canonical v c (show form .nat = some .nat from rfl) with
  | zero => exact .inl rfl
  | succ vk => exact .inr ⟨_, rfl, vk⟩

/-! ## 11.4

Return to the unclassified target of Chapter 9. Recover the conversion it would force, then use separation to close the case. -/

theorem badTarget11 : ¬ Has [] (.lit true) (.ite (.lit true) .bool (.lit true)) := by
  intro h
  have c := unclassified_target_conv h
  cases c.separation (k := .bool) (l := .univ 0) rfl rfl

/-! ## 11.5

Build the successor execution step, then type its result directly. Recover the predecessor typing by inversion, construct the recursive call, and instantiate the step. Do not invoke the general preservation theorem in this case. -/

theorem natrecStep11 (v : Value k) :
    Step (.natrec P z s (.succ k)) (inst2 s k (.natrec P z s k)) := .natrecSucc v

theorem natrecResult11 (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero)) (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (sk : Has Γ (.succ k) .nat) :
    Has Γ (inst2 s k (.natrec P z s k)) (inst P (.succ k)) := by
  have kT := sk.succ_inv
  exact kT.instantiateStep (.natrec p zT sT kT) sT

/-! ## 11.6

Suppose a closed term of type Empty reaches u. Prove that u retains Empty and that it has a next step. Explain why this implication concerns a finite path rather than existence of the initial term. -/

theorem emptyRetained11 (h : Has [] t .empty) (run : Steps t u) : Has [] u .empty := run.preservation .nil h

theorem emptyContinues11 (h : Has [] t .empty) (run : Steps t u) : ∃ w, Step u w := by
  rcases progress (emptyRetained11 h run) with v | step
  · exact False.elim ((emptyRetained11 h run).no_empty_value v)
  · exact step

/-! ## 11.7

Optional. Prove that an already successful reduce returns the same result with one extra unit of fuel. Generalize the input term during induction and split on next and the recursive answer. The success hypothesis is essential. -/

theorem reduceExtraFuel11 (h : reduce deep fuel t = .ok result) :
    reduce deep (fuel + 1) t = .ok result := by
  induction fuel generalizing t with
  | zero =>
    cases qa : next deep t with
    | none => simpa only [reduce, qa] using h
    | some u => simp [reduce, qa] at h
  | succ n ih =>
    cases qa : next deep t with
    | none => simpa only [reduce, qa] using h
    | some u =>
      rcases u with ⟨u, hu⟩
      cases qr : reduce deep n u with
      | mismatch => simp [reduce, qa, qr, Result.bind] at h
      | exhausted => simp [reduce, qa, qr, Result.bind] at h
      | ok r =>
        have qr' := ih qr
        simpa only [reduce, qa, qr, qr'] using h

end Dep.Ch11Sheets
