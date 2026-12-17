import DTBook.Demo.Ch09

namespace Dep.NatExamples

def num : Nat → E | 0 => .zero | k+1 => .succ (num k)

/-! ### Example A · `double 2 ≡ 4` (computation with the eliminator) -/
/-- `double = λn. natrec[z. Nat] zero (n ih. succ (succ ih)) n`. -/
def dstep : E := .succ (.succ (.var 0))
def double : E := .lam (.natrec .nat .zero dstep (.var 0))

theorem double_typed : Has [] double (arr .nat .nat) := by
  refine .lam (Has.pi (i := 0) (j := 0) .nat .nat) ?_
  have h := Has.natrec (Γ := [.nat]) (P := .nat) (i := 0) (z := .zero) (s := dstep) (n := .var 0)
    .nat .zero (.succ (.succ (.var .here))) (.var .here)
  simpa [inst, sub, stepTy, arr, ren] using h

theorem double_two : Conv (.app double (num 2)) (num 4) := by
  -- β, then two successor steps of the eliminator, then the zero step
  refine .trans .beta ?_
  show Conv (.natrec .nat .zero dstep (num 2)) (num 4)
  refine .trans .natrecSucc ?_
  show Conv (.succ (.succ (.natrec .nat .zero dstep (num 1)))) (num 4)
  refine .succ (.succ ?_)
  refine .trans .natrecSucc ?_
  show Conv (.succ (.succ (.natrec .nat .zero dstep (num 0)))) (num 2)
  exact .succ (.succ .natrecZero)

/-- The same eliminator in Lean. -/
example : @Nat.rec (fun _ => Nat) 0 (fun _ ih => ih + 2) 2 = 4 := rfl

/-! ### Example B · a length-indexed tuple by large elimination: `Tuple 2 ≡ Bool × (Bool × Unit)` -/
def tstep : E := .sigma .bool (.var 1)
def Tuple (n : E) : E := .natrec (.univ 0) .unit tstep n

theorem Tuple_typed (h : Has Γ n .nat) : Has Γ (Tuple n) (.univ 0) := by
  have := Has.natrec (P := .univ 0) (i := 1) (z := .unit) (s := tstep) .univ .unit
    (Has.sigma (i := 0) (j := 0) .bool (.var (.there .here))) h
  simpa [inst, sub, stepTy, Tuple] using this

def tuple2 : E := .sigma .bool (.sigma .bool .unit)
theorem Tuple_two : Conv (Tuple (num 2)) tuple2 := by
  refine .trans .natrecSucc ?_
  show Conv (.sigma .bool (.natrec (.univ 0) .unit tstep (num 1))) tuple2
  refine .sigma .refl (.trans .natrecSucc ?_)
  show Conv (.sigma .bool (.natrec (.univ 0) .unit tstep (num 0))) (.sigma .bool .unit)
  exact .sigma .refl .natrecZero

theorem tuple_value : Has [] (.pair (.lit true) (.pair (.lit false) .tt)) (Tuple (num 2)) := by
  have inner : Has [] (.pair (.lit false) .tt) (.sigma .bool .unit) := by
    have := Has.pair (Γ := []) (a := .lit false) (A := .bool) (B := .unit) (Has.sigma (i := 0) (j := 0) .bool .unit) .lit .tt
    simpa [inst, sub] using this
  have outer : Has [] (.pair (.lit true) (.pair (.lit false) .tt)) tuple2 := by
    have := Has.pair (Γ := []) (a := .lit true) (A := .bool) (B := .sigma .bool .unit)
      (Has.sigma (i := 0) (j := 0) .bool (Has.sigma (i := 0) (j := 0) .bool .unit)) .lit
      (by simpa [inst, sub] using inner)
    simpa [inst, sub, tuple2] using this
  exact .conv outer (.symm Tuple_two) (Tuple_typed (by simpa [num] using (Has.succ (Has.succ Has.zero))))

/-! ### Example C · `Id(true, false) → Empty` -/
def IsTrue (b : E) : E := .ite b .unit .empty
def noConfusion : E := .lam (.transport (IsTrue (.var 0)) (.var 0) .tt)

theorem noConfusion_typed :
    Has [] noConfusion (arr (.id .bool (.lit true) (.lit false)) .empty) := by
  have hId : Has [] (.id .bool (.lit true) (.lit false)) (.univ 0) := .id .bool .lit .lit
  have hP : Has [.bool, .id .bool (.lit true) (.lit false)] (IsTrue (.var 0)) (.univ 0) :=
    .ite (.var .here) .unit .empty
  have hr : Has [.id .bool (.lit true) (.lit false)] .tt (inst (IsTrue (.var 0)) (.lit true)) :=
    .conv .tt (.symm .iteTrue) (.ite .lit .unit .empty)
  have hh : Has [.id .bool (.lit true) (.lit false)] (.var 0) (.id .bool (.lit true) (.lit false)) := by
    simpa [ren] using (Has.var (Γ := [.id .bool (.lit true) (.lit false)]) .here)
  have ht := Has.transport hP hh hr
  have body : Has [.id .bool (.lit true) (.lit false)] (.transport (IsTrue (.var 0)) (.var 0) .tt) .empty :=
    .conv ht .iteFalse .empty
  exact .lam (Has.pi (i := 0) (j := 0) hId .empty) (by simpa [ren] using body)

/-! ### Example D · induction inside the language: `Πn:Nat. Id Nat (0 + n) n`
`plus m n = natrec[z. Nat] m (k ih. succ ih) n` recurses on `n`, so proving the identity type for `0 + n` and `n` needs induction. -/
def pstep : E := .succ (.var 0)
def plus (m n : E) : E := .natrec .nat m pstep n

/-- Motive `z. Id Nat (0 + z) z`. -/
def motive : E := .id .nat (plus .zero (.var 0)) (.var 0)

/-- `ap succ` by transport: from `ih : Id Nat a b` get `Id Nat (succ a) (succ b)`. The family is
`z. Id Nat (succ a) (succ z)`, read under the extra binder. -/
def apSucc (a ih : E) : E :=
  .transport (.id .nat (.succ (ren Nat.succ a)) (.succ (.var 0))) ih (.refl (.succ a))

/-- In the step's context `ih : motive(k), k : Nat`: `k = #1`, `ih = #0`. -/
def zstep : E := apSucc (plus .zero (.var 1)) (.var 0)
def zeroPlus : E := .lam (.natrec motive (.refl .zero) zstep (.var 0))

theorem plus_zero_typed (h : Has Γ n .nat) : Has Γ (plus .zero n) .nat := by
  have := Has.natrec (P := .nat) (i := 0) (z := .zero) (s := pstep) .nat .zero
    (.succ (by simpa [ren] using (Has.var (Γ := .nat :: .nat :: Γ) .here))) h
  simpa [inst, sub, stepTy, plus] using this

theorem motive_typed : Has (.nat :: Γ) motive (.univ 0) := by
  have hn : Has (.nat :: Γ) (.var 0) .nat := by simpa [ren] using (Has.var (Γ := .nat :: Γ) .here)
  exact .id .nat (plus_zero_typed hn) hn

/-- The step: context `ih : motive(k), k : Nat, n : Nat` (the outer `n` is the λ's variable). -/
theorem zstep_typed : Has [motive, .nat, .nat] zstep (stepTy motive) := by
  let Γ₂ : List E := [motive, .nat, .nat]
  have hk : Has Γ₂ (.var 1) .nat := by
    simpa [ren] using (Has.var (Γ := Γ₂) (.there (Γ := [.nat, .nat]) (B := motive) .here))
  have hih : Has Γ₂ (.var 0) (.id .nat (plus .zero (.var 1)) (.var 1)) := by
    simpa [ren, motive, plus, pstep, up] using (Has.var (Γ := Γ₂) .here)
  have ha : Has Γ₂ (plus .zero (.var 1)) .nat := plus_zero_typed hk
  have hfam : Has (.nat :: Γ₂)
      (.id .nat (.succ (ren Nat.succ (plus .zero (.var 1)))) (.succ (.var 0))) (.univ 0) := by
    refine .id .nat (.succ ?_) (.succ (by simpa [ren] using (Has.var (Γ := .nat :: Γ₂) .here)))
    exact ha.weaken
  have hr : Has Γ₂ (.refl (.succ (plus .zero (.var 1))))
      (inst (.id .nat (.succ (ren Nat.succ (plus .zero (.var 1)))) (.succ (.var 0)))
        (plus .zero (.var 1))) := by
    simpa [inst, sub, ren, plus, pstep, up, lift, single] using (Has.refl (Has.succ ha))
  have ht := Has.transport hfam hih hr
  have hstep : Has Γ₂ (stepTy motive) (.univ 0) := motive_typed.stepTy_typed
  refine .conv ht ?_ hstep
  -- `succ (0 + k) ≡ 0 + succ k` by the successor step of the eliminator, read backwards
  show Conv (.id .nat (.succ (plus .zero (.var 1))) (.succ (.var 1)))
    (.id .nat (plus .zero (.succ (.var 1))) (.succ (.var 1)))
  exact .id .refl (.symm .natrecSucc) .refl

theorem zeroPlus_typed : Has [] zeroPlus (.pi .nat motive) := by
  have hz : Has [.nat] (.refl .zero) (inst motive .zero) := by
    have hzz : Has [.nat] (.id .nat (plus .zero .zero) .zero) (.univ 0) :=
      .id .nat (plus_zero_typed .zero) .zero
    refine .conv (Has.refl Has.zero) ?_ (by simpa [inst, motive, plus, sub, single, lift, pstep] using hzz)
    show Conv (.id .nat .zero .zero) (.id .nat (plus .zero .zero) .zero)
    exact .id .refl (.symm .natrecZero) .refl
  have hn : Has [.nat] (.var 0) .nat := by simpa [ren] using (Has.var (Γ := [.nat]) .here)
  have body := Has.natrec motive_typed hz zstep_typed hn
  refine .lam (Has.pi (i := 0) (j := 0) .nat motive_typed) ?_
  simpa [inst, motive, plus, sub, single, lift, pstep] using body

/-! ### Execution and acceptance -/

theorem double_two_runs : Steps (.app double (num 2)) (num 4) :=
  .head (.beta (.succ (.succ .zero)))
    (.head (.natrecSucc (.succ .zero))
      (.head (.succArg (.succArg (.natrecSucc .zero)))
        (.head (.succArg (.succArg (.succArg (.succArg .natrecZero)))) .refl)))

open Check

theorem double_checked : check 10 [] double (arr .nat .nat) = .ok () := rfl

theorem double_two_inferred :
    infer 12 [] (.app (.ann double (arr .nat .nat)) (num 2)) = .ok .nat := rfl

theorem tuple_two_inferred : infer 8 [] (Tuple (num 2)) = .ok (.univ 0) := rfl

theorem tuple_value_checked :
    check 10 [] (.pair (.lit true) (.pair (.lit false) .tt)) (Tuple (num 2)) = .ok () := rfl

theorem noConfusion_checked :
    check 9 [] noConfusion (arr (.id .bool (.lit true) (.lit false)) .empty) = .ok () := rfl

theorem zeroPlus_checked : check 17 [] zeroPlus (.pi .nat motive) = .ok () := rfl

theorem zeroPlus_exhausted : check 16 [] zeroPlus (.pi .nat motive) = .exhausted := rfl

theorem swappedStep_rejected :
    check 17 [] (.lam (.natrec motive (.refl .zero)
      (apSucc (plus .zero (.var 0)) (.var 1)) (.var 0))) (.pi .nat motive) = .mismatch := rfl

end Dep.NatExamples

namespace Dep.OpenNatExample

def endpoint (b k : E) : E := .ite b k .zero
def I (b k : E) : E := .id .nat (endpoint b k) (endpoint b k)
def P : E := I (.var 2) (.var 0)
def Γ : List E := [.nat, .bool]
def prog (i : Nat) : E :=
  .natrec P (.refl (endpoint (.var 1) .zero))
    (.refl (endpoint (.var 3) (.succ (.var i)))) (.var 0)

end Dep.OpenNatExample
