import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch10
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Natural Numbers and Induction" =>
%%%
tag := "ch10"
file := "chapter-10"
number := false
%%%

:::chapterGuide
*In this chapter.* Add natural numbers, their dependent eliminator `natrec`, `Unit`, and `Empty`, compute length-indexed reply tuples by large elimination, construct induction proofs as object-language terms, and extend checker soundness.

*Prerequisites.* Dependent pairs, transport, and checker soundness ([Chapters 6](chapter-06/index.html), [7](chapter-07/index.html), and [9](chapter-09/index.html)).

*Next.* [Chapter 11](chapter-11/index.html) proves confluence of conversion via parallel reduction and establishes end-to-end execution safety for checked closed programs.
:::

*Lean 4* · [DTBook.Demo.Ch10](lean/Ch10.html) · [Shared language](lean/Dep.html) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [natural number eliminator](glossary/index.html#term-natural-number-eliminator)
  * `E.natrec`
  * Dependent recursion and induction principle eliminating a natural number into motive $`z.P`
  * [§10.3](chapter-10/index.html#ch10-v2-s3)
*
  * [large elimination](glossary/index.html#term-large-elimination)
  * $`P = \mathsf{U}_0`
  * Eliminating data into a universe so types such as `Tuple n` compute by recursion on values
  * [§10.4](chapter-10/index.html#ch10-v2-s4)
*
  * [unit type](glossary/index.html#term-unit-type)
  * `E.unit`, `E.tt`
  * Single-element type terminating a zero-length reply tuple or marking a valid case
  * [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * [empty type](glossary/index.html#term-empty-type)
  * `E.empty`, `E.absurd`
  * Uninhabited type representing falsehood, whose eliminator refutes impossible branches
  * [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * [propositions as types](glossary/index.html#term-propositions-as-types)
  * $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(\dots)`
  * Reading types as logical propositions and well-typed terms as constructive proofs
  * [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * [motive](glossary/index.html#term-motive)
  * `stepTy P`
  * Indexed family $`z.P` unifying value recursion, type computation, and mathematical induction
  * [§10.3](chapter-10/index.html#ch10-v2-s3)
:::

The signal reader returns two replies in a burst, but a caller mistakenly supplies a sequence holding only one. Can the type checker expose the missing reply before the program runs? We will build a type for two Boolean replies and then make the count a natural number parameter. The very same elimination rule that computes this length-indexed type will also compute numbers and construct mathematical induction proofs inside the language.

# 10.1 A Reply Sequence With a Length
%%%
tag := "ch10-v2-s1"
number := false
%%%

Chapter 6 stored a single mode tag alongside its reply in `Packet`. Suppose instead that a burst poll fixes the mode to immediate Booleans and asks for a *counted burst* of $`n` replies. With zero replies left, only an end marker $`\mathsf{tt} : \mathsf{Unit}` remains. With one reply, we store a pair of a Boolean and that end marker, inhabiting $`\mathsf{Bool} \times \mathsf{Unit}`. With two Boolean replies, we nest one more pair:

$$`\begin{aligned}\mathsf{Tuple}\ 0 &\;\equiv\; \mathsf{Unit},\\\mathsf{Tuple}\ 1 &\;\equiv\; \mathsf{Bool} \times \mathsf{Unit},\\\mathsf{Tuple}\ 2 &\;\equiv\; \mathsf{Bool} \times (\mathsf{Bool} \times \mathsf{Unit}).\end{aligned}`

Each increment of the count wraps one new `Bool × …` layer around the previous type. If a caller passes the one-reply value $`\langle\mathsf{true},\mathsf{tt}\rangle` where `Tuple 2` is expected, its second component $`\mathsf{tt} : \mathsf{Unit}` fails to match the expected inner pair type $`\mathsf{Bool} \times \mathsf{Unit}` at type-checking time—before a single runtime step executes. To express `Tuple n` for an arbitrary count $`n : \mathsf{Nat}` rather than writing separate definitions by hand, our language needs natural numbers and an eliminator that can compute both values and types.

Readers following the old chapter address for weakening and substitution can find that material in [Section 2.7](chapter-02/index.html#ch02-v2-s7).

# 10.2 Formation and Introduction
%%%
tag := "ch10-v2-s2"
number := false
%%%

*Definition 10.1 (Natural numbers).* The formation rule places `Nat` in the lowest universe $`\mathsf{U}_0`. The two introduction rules start a count at zero (`E.zero`) and extend any natural number by one with successor (`E.succ`):

$$`\dfrac{}{\Gamma\vdash\mathsf{Nat}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash 0:\mathsf{Nat}}\quad\dfrac{\Gamma\vdash k:\mathsf{Nat}}{\Gamma\vdash S k:\mathsf{Nat}}`

Write $`2` for $`S(S0)` and $`4` for four successors of zero. In the shared syntax these expressions are unary trees built from `.zero` and `.succ`. In call-by-value execution, `0` is a value, `S v` is a value whenever `v` is a value (`Value.succ`), and `Step.succArg` evaluates under `S` until its argument becomes a value. The helper `num` takes a Lean `Nat` and builds the corresponding object-language tree:

```lean
open Dep Dep.NatExamples

example : Has [] (num 2) .nat := Has.succ (Has.succ Has.zero)
```

# 10.3 Dependent Elimination and a Calculation
%%%
tag := "ch10-v2-s3"
number := false
%%%

Eliminating a Boolean in Chapter 5 required two independent branches because `lit true` and `lit false` carry no subterms. Eliminating a natural number is recursive: the successor branch for $`S k` receives both the predecessor $`k : \mathsf{Nat}` and the recursive result already computed at type $`P[k/z]`.

*Definition 10.2 (Natural number elimination).* Choose a motive family $`z.P` indexed by a natural number $`z : \mathsf{Nat}`. The zero case $`b` supplies the result at $`0` of type $`P[0/z]`. The step $`s` binds two variables—predecessor $`k : \mathsf{Nat}` and induction hypothesis $`r : P[k/z]`—and produces a result at the successor type $`P[S k/z]`:

$$`\dfrac{\Gamma,z:\mathsf{Nat}\vdash P:\mathsf U_i\quad\Gamma\vdash b:P[0/z]\quad\Gamma,k:\mathsf{Nat},r:P[k/z]\vdash s:P[S k/z]\quad\Gamma\vdash t:\mathsf{Nat}}{\Gamma\vdash\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ t:P[t/z]}`

$$`\begin{aligned}\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ 0&\equiv b\\\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ (S k)&\equiv s[k,\,\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ k]\end{aligned}`

:::annotatedFormula
Anatomy of the Natural Number Eliminator and Its Two-Binder Step

$$`\dfrac{\overbrace{\Gamma, z{:}\mathsf{Nat} \vdash P : \mathsf{U}_i}^{\text{1. 1-binder motive}} \quad \overbrace{\Gamma \vdash b : P[0/z]}^{\text{2. base case}} \quad \overbrace{\Gamma, k{:}\mathsf{Nat}, r{:}P[k/z] \vdash s : P[S k/z]}^{\text{3. 2-binder step (\texttt{stepTy P})}} \quad \Gamma \vdash t : \mathsf{Nat}}{\Gamma \vdash \mathsf{natrec}[z.P]\ b\ (k\ r.\,s)\ t : \underbrace{P[t/z]}_{\text{4. target instance}}}`

* *1. Motive family:* `P` sits under *one* binder (`#0` is `z : Nat`) and may live in any universe $`\mathsf{U}_i`—including $`\mathsf{U}_1` when computing types.
* *2. Zero base:* Checked against `inst P .zero` ($`P[0/z]`).
* *3. Two-binder step:* Inside `s`, the newest variable `#0` is the recursive result `r : P[k/z]` and `#1` is the predecessor `k : Nat`; `stepTy P` shifts outer variables of `P` past both binders and instantiates `z` at `S(#1)`.
* *4. Simultaneous discharge:* On `S k`, `inst2` substitutes `k` for `#1` and `natrec[z.P] b s k` for `#0` in a single simultaneous pass.
:::

In the second computation equation the two replacements happen simultaneously. Inside the step, `#1` names the predecessor and `#0` names the recursive result, whereas inside the motive family there is only one binder. In Lean, `stepTy P` computes $`P[S k/z]` inside the extended context `P :: .nat :: Γ`, and `inst2` discharges both step binders when `Conv.natrecSucc` or `Step.natrecSucc` fires.

*Common pitfall: why two sequential `inst` calls corrupt open terms in `natrecSucc`.* Suppose we work in an open context $`\Gamma = (n{:}\mathsf{Nat})` where free variable $`n` is `.var 0`, and consider a step body `s = .pair (.var 1) (.var 0)` mentioning both predecessor `#1` and recursive result `#0`. On scrutinee $`S(S n)` (`k = .succ (.var 0)`), the recursive call `r = .natrec P b s (.succ (.var 0))` *also* contains `.var 0` referring to the outer variable $`n`. If one naively discharged the two step binders sequentially via `inst (inst s r) k`, the first pass `inst s r` would substitute `r` for `#0` and lower `#1` to `#0`, producing `.pair (.var 0) r`—conflating the step's bound predecessor slot `#0` with the outer free variable `.var 0` inside `r`! The second pass `inst … k` would then overwrite the free `.var 0` inside `r` with `k = .succ (.var 0)`, corrupting $`S n` into $`S(S n)`. Simultaneous substitution `inst2 s k r` maps `0 ↦ r`, `1 ↦ k`, and `j + 2 ↦ .var j` in a single pass so `k` never re-substitutes into `r`:

```lean -keep
namespace NatrecInstPitfall
open Dep

def sDemo : E := .pair (.var 1) (.var 0)
def kDemo : E := .succ (.var 0)
def rDemo : E := .var 0

example : inst2 sDemo kDemo rDemo =
    .pair (.succ (.var 0)) (.var 0) := rfl

example : inst (inst sDemo rDemo) kDemo =
    .pair (.succ (.var 0)) (.succ (.var 0)) := rfl

example : inst2 sDemo kDemo rDemo ≠
    inst (inst sDemo rDemo) kDemo := by decide

end NatrecInstPitfall
```

To see ordinary value recursion at work, define `double` with the constant motive $`P = \mathsf{Nat}`, base $`0`, and step $`S(S r)` (`dstep = .succ (.succ (.var 0))`, ignoring predecessor `#1`). Write $`D(t)` for this eliminator applied to $`t`. First use β to obtain $`D(2)`. Apply the successor equation once at the root and once inside the two outer successors; finally the zero equation replaces $`D(0)` by $`0`:

$$`\mathsf{double}\ 2\equiv D(2)\equiv S(S(D(1)))\equiv S(S(S(S(D(0)))))\equiv 4`

The first proof below constructs the `Conv` derivation. The second follows the same four steps in call-by-value execution `Steps`: at each `Step.natrecSucc`, the predecessor is already a numeral value, and `Step.succArg` evaluates under the outer `S` constructors:

```lean
example : Conv (.app double (num 2)) (num 4) := double_two

example : Steps (.app double (num 2)) (num 4) := double_two_runs
```

# 10.4 Computing a Length-Indexed Type
%%%
tag := "ch10-v2-s4"
number := false
%%%

Now change only the motive: choose the constant universe $`P = \mathsf{U}_0`, base $`\mathsf{Unit}`, and step $`\mathsf{Bool} \times r` (`.sigma .bool (.var 1)`). Because $`\mathsf{U}_0 : \mathsf{U}_1` by `Has.univ`, `Has.natrec` forms the motive at universe level $`i = 1`, while each result `Tuple n` has type $`\mathsf{U}_0`—that is, `Tuple n` is itself a small type! Using an eliminator whose motive is a universe to compute types from values is called *large elimination*.

*Theorem 10.1 (Two replies).* `Tuple (num 2)` converts to $`\mathsf{Bool}\times(\mathsf{Bool}\times\mathsf{Unit})`, and the nested pair $`\langle\mathsf{true},\langle\mathsf{false},\mathsf{tt}\rangle\rangle` inhabits `Tuple (num 2)`.

*Proof strategy.* Unfold `Tuple (num 2)` by two uses of `Conv.natrecSucc` (lifting the second under `Conv.sigma .refl`) and one use of `Conv.natrecZero`. Type the nested pair at the expanded Σ-type `tuple2` by two applications of `Has.pair`, then transport it back to `Tuple (num 2)` via `Has.conv` and `Conv.symm Tuple_two`.

Care with de Bruijn indices is essential in the step `tstep = .sigma .bool (.var 1)`. Outside the `Σ` constructor, `#0` is the recursive type $`r : \mathsf{U}_0` and `#1` is the predecessor $`k : \mathsf{Nat}`. Because `E.sigma A B` binds a fresh variable `#0 : Bool` inside its second component `B`, the non-dependent product $`\mathsf{Bool} \times r` must reference the recursive type as `.var 1`. Writing `.var 0` in the codomain would ask the second component's type to be the Boolean value `#0 : Bool` itself rather than a type in $`\mathsf{U}_0`!

```lean
example : Conv (Tuple (num 2)) tuple2 := Tuple_two

example :
    Has [] (.pair (.lit true) (.pair (.lit false) .tt))
      (Tuple (num 2)) := tuple_value
```

# 10.5 Unit, Empty and Propositions as Types
%%%
tag := "ch10-v2-s5"
number := false
%%%

*Definition 10.3 (Unit and Empty).* Both `Unit` and `Empty` inhabit $`\mathsf{U}_0`. `Unit` has one canonical introduction `tt : Unit`, which terminated `Tuple 0`. `Empty` has *no* introduction rule at all, and its eliminator `absurd A e` turns any alleged evidence `e : Empty` into an inhabitant of any well-formed target type `A`:

$$`\dfrac{}{\Gamma\vdash\mathsf{Unit}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash\mathsf{tt}:\mathsf{Unit}}\quad\dfrac{}{\Gamma\vdash\mathsf{Empty}:\mathsf U_0}\quad\dfrac{\Gamma\vdash A:\mathsf U_i\quad\Gamma\vdash e:\mathsf{Empty}}{\Gamma\vdash\mathsf{absurd}\ A\ e:A}`

Under the *propositions-as-types* correspondence (Curry–Howard), a proposition is a type and a proof is a well-typed term:
- Logical truth ($`\top`) is `Unit`, witnessed trivially by `tt`.
- Logical falsehood ($`\bot`) is `Empty`, and *ex falso quodlibet* is `absurd A e`.
- Universal quantification ($`\forall x : A,\,P(x)`) is the dependent product $`\Pi x{:}A.\,P`, and negation ($`\neg A`) is the function type $`A \to \mathsf{Empty}`.

Large elimination lets us refute impossible equations inside the object language! In Section 7.7 we noted that `Id_Bool(true, false)` is a well-formed type, yet `refl` cannot inhabit it. Now we can construct an internal refutation term `noConfusion : Id_Bool(true, false) → Empty`.

*Theorem 10.2 (From an impossible Boolean equality).* In the empty context, `noConfusion` has type $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false}) \to \mathsf{Empty}`.

*Proof strategy.* Define the large-elimination discriminator `IsTrue b = if b then Unit else Empty` in $`\mathsf{U}_0`. Under assumption $`h : \mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`, coerce `tt : Unit` to `IsTrue true` by `Conv.symm .iteTrue`, apply `Has.transport` along `h` to obtain a term of `IsTrue false`, convert `IsTrue false` to `Empty` by `Conv.iteFalse`, and abstract `h` with `Has.lam`.

```lean
example : Has [] noConfusion
    (arr (.id .bool (.lit true) (.lit false)) .empty) :=
  noConfusion_typed
```

# 10.6 An Induction Proof Inside the Language
%%%
tag := "ch10-v2-s6"
number := false
%%%

Define `plus m n = natrec[z. Nat] m (k r. S r) n` by recursion on its *second* argument `n`. When the second argument is `0`, `Conv.natrecZero` immediately reduces `plus n 0 ≡ n`—even when `n` is an open free variable! By contrast, in `plus 0 n`, the scrutinized second argument is the open variable `n`: neither `natrecZero` nor `natrecSucc` applies at the head, so $`0 + n \not\equiv n` as open expressions. To equate `0 + n` and `n` for arbitrary `n`, definitional conversion is not enough; we must construct a propositional proof of $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(0 + n, n)` by induction, using the *very same* `natrec` construct!

*Theorem 10.3 (Zero on the left).* The closed term `zeroPlus` inhabits $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(0 + n, n)`.

*Proof strategy.* Apply `Has.natrec` inside a `λ n` binder with the propositional motive $`P(z) = \mathrm{Id}_{\mathsf{Nat}}(0 + z, z) : \mathsf{U}_0`:
1. *Base case ($`z = 0`):* `0 + 0 ≡ 0` holds by `Conv.natrecZero`, so `Has.conv` turns `refl 0 : Id_Nat(0, 0)` into `P(0) = Id_Nat(0 + 0, 0)`.
2. *Step case ($`k : \mathsf{Nat},\ ih : \mathrm{Id}_{\mathsf{Nat}}(0 + k, k)`):* Build congruence of successor `apSucc (0 + k) ih : Id_Nat(S(0 + k), S k)` by transporting `refl (S(0 + k))` along `ih` with motive $`w.\,\mathrm{Id}_{\mathsf{Nat}}(S(0 + k), S w)`. Since `0 + S k ≡ S(0 + k)` by `Conv.natrecSucc`, `Has.conv` converts `Id_Nat(S(0 + k), S k)` into the required step target $`P(S k) = \mathrm{Id}_{\mathsf{Nat}}(0 + S k, S k)`.

Notice how the de Bruijn indices shift cleanly inside `zstep`: in the two-binder step context, `#1` is the predecessor `k` and `#0` is the induction hypothesis `ih`. When `apSucc` opens one more binder for its transport motive $`w.\,\mathrm{Id}_{\mathsf{Nat}}(S(0 + k), S w)`, `ren Nat.succ` shifts `0 + k` so that `k` becomes `#2` while `w` occupies `#0`:

```lean
example : zstep = apSucc (plus .zero (.var 1)) (.var 0) :=
  rfl

example : Has [] zeroPlus (.pi .nat motive) :=
  zeroPlus_typed
```

:::disclosure
Lean 4 formalization · `Dep.NatExamples.zeroPlus_typed`

The companion module `DTBook.Demo.Ch10` formalizes `double`, `Tuple`, `noConfusion`, and the internal induction proof `zeroPlus_typed : Has [] zeroPlus (.pi .nat motive)`. [View full proof](lean/Ch10.html#zeroPlus_typed).
:::

:::figureDiagram "ch10-natrec-motive"
One eliminator `natrec[z. P]`, three roles: value recursion (`P = Nat`), large elimination (`P = U₀` computing `Tuple n`), and mathematical induction (`P(z) = Id_Nat(0 + z, z)`).
:::

*Table 10.1 (Three uses of `natrec[z. P]` determined by the motive).*

:::table +header
*
  * Role
  * Motive $`z.P` & universe
  * Base `b : P[0/z]`
  * Step `s : P[S k/z]`
  * Example in `Ch10`
*
  * Value recursion
  * Constant data type $`\mathsf{Nat} : \mathsf{U}_0`
  * Data value (`0` or `m`)
  * Computes next data value from `r` (`S(S r)` or `S r`)
  * `double`, `plus m n`
*
  * Large elimination
  * Universe $`\mathsf{U}_0 : \mathsf{U}_1`
  * Base type (`Unit`)
  * Wraps previous type `r = #1` (`Bool × r`)
  * `Tuple n`
*
  * Induction proof
  * Indexed identity $`\mathrm{Id}_{\mathsf{Nat}}(0+z, z) : \mathsf{U}_0`
  * Base proof (`refl 0` + `Conv`)
  * Transports `ih = #0` across `S` (`apSucc`)
  * `zeroPlus`
:::

# 10.7 New Cases of the Checker
%%%
tag := "ch10-v2-s7"
number := false
%%%

Extending Chapter 8's bidirectional checker to natural numbers, `Unit`, and `Empty` requires no change to its architecture:
- Formations `.nat`, `.unit`, and `.empty` synthesize `.univ 0`; `.zero` and `.tt` synthesize `.nat` and `.unit`; `.succ k` checks `k` at `.nat` and synthesizes `.nat`.
- `inferCore` on `.natrec P b s n` checks `n` at `.nat`, classifies the motive `P` in `.nat :: Γ`, checks `b` against `inst P .zero`, checks `s` against `stepTy P` in the two-binder context `P :: .nat :: Γ`, and returns `inst P n`.
- `inferCore` on `.absurd A e` classifies the target type `A` and checks `e` against `.empty`, returning `A`.
- Reduction `next` contracts `.natrec P b s .zero` to `b` (`Conv.natrecZero`) and `.natrec P b s (.succ k)` to `inst2 s k (.natrec P b s k)` (`Conv.natrecSucc`), enabling `whnf` and `compare` to unfold `Tuple (num 2)` and `plus` automatically inside types!

*Theorem 10.4 (Soundness after extension).* Theorems 9.1 and 9.2 ([Chapter 9](chapter-09/index.html#ch09-v2-s2)) hold unchanged for the extended language and checker.

*Proof strategy.* Extend the fuel-induction `core_sound` with one branch per new constructor: each recursive subcheck runs at predecessor budget `n`, and its induction hypothesis supplies the exact premises of `Has.nat`, `Has.zero`, `Has.succ`, `Has.natrec` (using `Has.stepTy_typed` to classify `stepTy P` when checking `s`), `Has.unit`, `Has.tt`, `Has.empty`, and `Has.absurd`.

Running `Dep.Check.check` on `zeroPlus` against `Π n:Nat. Id_Nat(0 + n, n)` succeeds and automatically recovers the full declarative `Has` proof via `check_sound`:

```lean
example :
    WF [] ∧ (∃ i, Has [] (.pi .nat motive) (.univ i)) ∧
      Has [] zeroPlus (.pi .nat motive) :=
  Dep.Check.check_sound zeroPlus_checked
```

# 10.8 Lean Recursion and Induction
%%%
tag := "ch10-v2-s8"
number := false
%%%

Lean's own foundation uses the exact same principle. `Nat.rec` takes a motive `Nat → Sort u` (allowing `Prop` for theorems and `Type` for large elimination), a zero case, and a step function `fun k ih => …` taking the predecessor `k` first and the recursive result `ih` second. Note the visual reversal when comparing named parameters to de Bruijn indices: in `fun k ih => …`, `ih` is bound *innermost*, which is why `ih` is `#0` and `k` is `#1` in our object-language tree! Lean's `induction n with` tactic compiles down to `Nat.rec`, and Lean's `Nat.add` also recurses on its second argument, which is why `n + 0 = n` holds by `rfl` while `0 + n = n` uses induction and `congrArg Nat.succ`:

```lean
example :
    @Nat.rec (fun _ => Nat) 0 (fun _ ih => ih + 2) 2 = 4 :=
  rfl

example (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
```

*Common pitfall: why naive induction on an indexed inductive family gets stuck when an index is a concrete constructor.* In Lean 4, an *indexed inductive family* such as `Even : Nat → Prop` (with constructors `zero : Even 0` and `addTwo : Even n → Even (n + 2)`) has a kernel eliminator `Even.rec` whose motive `(m : Nat) → Even m → Prop` must accept *every* index `m` so that the `.zero` branch can instantiate `m := 0` and the `.addTwo` branch can instantiate `m := k + 2`. Suppose we have `h : Even 1`—where the index `1` (`Nat.succ 0`) is a concrete constructor application rather than a free variable—and want to prove `False`. Passing the naive constant motive `fun _ _ => False` to `Even.rec` *severs the link between the varying index `m` and `1`*: the `.zero` branch immediately demands `motive 0 .zero = False`, asking us to prove that `0` is not even (impossible, since `Even.zero : Even 0`!). For this exact reason, Lean's `induction h` tactic refuses to eliminate `h : Even 1` directly while its index is non-variable.

The kernel fix combines *index generalization* with *equality-guarded motive engineering*: introduce a fresh variable `m : Nat` linked by the propositional equation `m = 1` (`generalize hm : (1 : Nat) = m at h`), and choose the motive `fun m _ => m = 1 → False`! Now the `.zero` branch asks for `0 = 1 → False` and the `.addTwo` branch asks for `k + 2 = 1 → False`, both of which are refuted immediately by constructor discrimination (Lean's `nomatch`, powered by the same large-elimination `noConfusion` principle as Theorem 10.2), and applying the resulting `1 = 1 → False` to `rfl` yields `False`:

```lean -keep
namespace LeanIndexedMotiveDemo

inductive Even : Nat → Prop where
  | zero : Even 0
  | addTwo : Even n → Even (n + 2)

theorem even_one_false_kernel (h : Even 1) : False :=
  let motive : (m : Nat) → Even m → Prop :=
    fun m _ => m = 1 → False
  let onZero : motive 0 .zero := fun h0 => nomatch h0
  let onStep : {k : Nat} → (hk : Even k) →
      motive k hk → motive (k + 2) (.addTwo hk) :=
    fun _ _ hk2 => nomatch hk2
  Even.rec (motive := motive) onZero onStep h rfl

theorem even_one_false_tactic (h : Even 1) : False := by
  generalize hm : (1 : Nat) = m at h
  induction h with
  | zero => nomatch hm
  | addTwo _ _ => nomatch hm

end LeanIndexedMotiveDemo
```

# 10.9 Checking the Indices and the Budget
%%%
tag := "ch10-v2-s9"
number := false
%%%

Two boundary experiments highlight what the checker catches on open terms and tight fuel budgets. First, consider an open context containing a natural number and an outer Boolean that chooses the endpoints of an identity family `P`. When `stepTy P` shifts `P` under the two step binders (`k` and `ih`), the outer Boolean moves from `#2` in `P` to `#3` in the step, and the family index becomes `.succ (.var 1)` (`S k`). Accidentally writing `.var 0` (`ih`, which is an identity proof rather than a `Nat`) in place of `.var 1` (`k`) is caught immediately with `.mismatch`:

```lean
open Dep.OpenNatExample in
example : stepTy P = I (.var 3) (.succ (.var 1)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 1) =
    .ok (I (.var 1) (.var 0)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 0) = .mismatch := rfl
```

Second, compare fuel exhaustion with a genuine type error on `zeroPlus`. Checking `zeroPlus` against `Π n:Nat. Id_Nat(0 + n, n)` requires 17 units of fuel to classify the product, enter `natrec`, and compare the `0 + S k` and `S(0 + k)` identity endpoints: budget `16` returns `.exhausted` (leaving validity unsettled), budget `17` returns `.ok ()`, and swapping `#1` with `#0` in the step returns `.mismatch` at budget `17`:

```lean
example : Dep.Check.check 16 [] zeroPlus (.pi .nat motive) =
    .exhausted := zeroPlus_exhausted

example : Dep.Check.check 17 [] zeroPlus (.pi .nat motive) =
    .ok () := zeroPlus_checked

#check swappedStep_rejected
```

[Chapter 11](chapter-11/index.html#ch11-v2-s5) proves confluence and uses it to establish progress and preservation for the entire dependent language (including `Nat`, `Unit`, and `Empty`).

::::proofExercise
*Board Exercise 10.1 (Peano fourth axiom `S n ≠ 0` via large elimination).* Construct an object-language term of type $`\Pi n{:}\mathsf{Nat}.\,\mathrm{Id}_{\mathsf{Nat}}(S n, 0) \to \mathsf{Empty}` using `natrec` at universe `U₀` (large elimination) together with `transport`, following the pattern of Theorem 10.2.

:::disclosure
Proof outline

1. Define the discriminator family `IsZero : Nat → U₀` by large elimination: `IsZero z = natrec[w. U₀] Unit (k r. Empty) z`. By `Conv.natrecZero`, `IsZero 0 ≡ Unit`; by `Conv.natrecSucc`, `IsZero (S n) ≡ Empty`.
2. In context $`n{:}\mathsf{Nat},\ h{:}\mathrm{Id}_{\mathsf{Nat}}(S n, 0)`, apply `Id-Symm` (Board Exercise 7.1) or choose transport motive $`z.\,\mathsf{IsZero}\ z \to \mathsf{Empty}`: simpler still, define `IsSucc z = natrec[w. U₀] Empty (k r. Unit) z` so `IsSucc (S n) ≡ Unit` and `IsSucc 0 ≡ Empty`!
3. Coerce `tt : Unit` to `IsSucc (S n)` via `Conv.symm .natrecSucc`, transport it along `h : Id_Nat(S n, 0)` with motive `z. IsSucc z` to obtain a term of `IsSucc 0`, convert `IsSucc 0` to `Empty` via `Conv.natrecZero`, and abstract `h` and `n` with two uses of `Π-Intro`.
:::
::::

# 10.10 Definitions, Theorems and New Lean Constructs
%%%
tag := "ch10-v2-s10"
number := false
%%%

Definitions 10.1–10.3 give the typing and computation rules for `Nat`, `natrec`, `Unit`, and `Empty`. Theorems 10.1–10.3 construct a length-indexed two-reply tuple, a refutation of `true = false`, and an internal induction proof of `0 + n = n`, and Theorem 10.4 extends checker soundness.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `E.natrec P b s n`
  * Object-language natural number eliminator with 1-binder motive `P` and 2-binder step `s` (`#1` predecessor, `#0` recursive result).
  * 10.3
*
  * `stepTy P` and `inst2 s k r`
  * Compute the step's target type $`P[S(\#1)/z]` under two binders and discharge both step binders simultaneously.
  * 10.3, 10.9
*
  * `E.unit`, `E.tt`, `E.empty`, `E.absurd A e`
  * Object-language one-element and empty types, terminating tuples and eliminating impossible branches into `A`.
  * 10.5
*
  * `@Nat.rec motive base step n`
  * Lean's primitive recursor/inductor on `Nat`, taking `step : (k : Nat) → motive k → motive (k + 1)`.
  * 10.8
*
  * `congrArg f h`
  * Applies a Lean function `f` to both sides of an equality `h : a = b`, producing `f a = f b`.
  * 10.8
:::

The exercise, homework, and solutions sheets below use the same object-language syntax and extended checker as the chapter. For the rules of natural numbers, large elimination, and propositions as types, see Samuel Mimram's _Program = Proof_, [§§8.3.1–8.3.3 and §8.3.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=392).
