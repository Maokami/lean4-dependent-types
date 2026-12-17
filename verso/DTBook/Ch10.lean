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
*In this chapter.* Compute with the natural number eliminator, use it to build a type and an induction proof, and read the new cases of the checker.

*Prerequisites.* Dependent pairs, transport and the soundness of the checker ([Chapters 6](chapter-06/index.html), [7](chapter-07/index.html) and [9](chapter-09/index.html)).
:::

*Lean 4* · [DTBook.Demo.Ch10](lean/Ch10.html) · [Shared language](lean/Dep.html) · [All Lean sources](lean/index.html)

The signal reader returns two replies, but a caller mistakenly supplies a result with only one. Can the type checker expose the missing reply before the program runs? We will build a type for two Boolean replies and then make the count a natural number parameter. The same rule that computes the length-indexed type will also build an induction proof.

# 10.1 A Reply Sequence With a Length
%%%
tag := "ch10-v2-s1"
number := false
%%%

Chapter 6 stored a mode alongside a reply. Here the mode is fixed and the input is a count. With two Boolean replies we can store a pair whose second component holds the remaining reply and an end marker. With three replies we need one more pair. Each new count adds one layer to the same construction.

Readers following the old chapter address for weakening and substitution can find that material in [Section 2.7](chapter-02/index.html#ch02-v2-s7).

# 10.2 Formation and Introduction
%%%
tag := "ch10-v2-s2"
number := false
%%%

*Definition 10.1 (Natural numbers).* The formation rule makes a small type. The introduction rules start a count at zero and extend it by one with a successor.

$$`\dfrac{}{\Gamma\vdash\mathsf{Nat}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash 0:\mathsf{Nat}}\quad\dfrac{\Gamma\vdash k:\mathsf{Nat}}{\Gamma\vdash S k:\mathsf{Nat}}`

Write $`2` for $`S(S0)` and $`4` for four successors of zero. In the shared syntax these expressions are trees. The Lean natural number in the argument of `num` is used to build a tree, and the result is an object-language expression.

```lean
open Dep Dep.NatExamples

example : Has [] (num 2) .nat := Has.succ (Has.succ Has.zero)
```

# 10.3 Dependent Elimination and a Calculation
%%%
tag := "ch10-v2-s3"
number := false
%%%

*Definition 10.2 (Natural number elimination).* Choose a family $`z.P` indexed by a natural number. The zero case supplies the result for zero. The step receives a predecessor and the recursive result at that predecessor and produces a result at its successor.

$$`\dfrac{\Gamma,z:\mathsf{Nat}\vdash P:\mathsf U_i\quad\Gamma\vdash b:P[0/z]\quad\Gamma,k:\mathsf{Nat},r:P[k/z]\vdash s:P[S k/z]\quad\Gamma\vdash t:\mathsf{Nat}}{\Gamma\vdash\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ t:P[t/z]}`

$$`\begin{aligned}\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ 0&\equiv b\\\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ (S k)&\equiv s[k,\,\mathsf{natrec}[z.P]\ b\ (k\ r.s)\ k]\end{aligned}`

In the second equation the two replacements happen together. Inside the step, `#1` names the predecessor and `#0` the recursive result. Inside the family there is just one new binder. In Lean, `stepTy` substitutes the successor for the family index under the two step binders, and `inst2` discharges those two binders when the rule fires.

For `double` use the constant family $`\mathsf{Nat}`, zero as the base and $`S(Sr)` as the step. Write $`D(t)` for this eliminator applied to $`t`. First use β to obtain $`D(2)`. Apply the successor equation once at the root and once inside the two successors. The zero equation then supplies the innermost zero.

$$`\mathsf{double}\ 2\equiv D(2)\equiv S(S(D(1)))\equiv S(S(S(S(D(0)))))\equiv 4`

The first proof below constructs the conversion derivation. The second follows the same four steps as an execution: the predecessor at each successor step is already a value, and `succArg` permits the inner steps.

```lean
example : Conv (.app double (num 2)) (num 4) := double_two

example : Steps (.app double (num 2)) (num 4) := double_two_runs
```

# 10.4 Computing a Length-Indexed Type
%%%
tag := "ch10-v2-s4"
number := false
%%%

Let the base be $`\mathsf{Unit}` and let each step place a Boolean before the previous type. Now the family is the constant universe $`\mathsf U_0`. As $`\mathsf U_0:\mathsf U_1`, the eliminator uses level one for family formation, and its result is a type at level zero. This use of elimination to compute a type is *large elimination*.

*Theorem 10.1 (Two replies).* Two successor equations and one zero equation turn $`\mathsf{Tuple}\ 2` into $`\mathsf{Bool}\times(\mathsf{Bool}\times\mathsf{Unit})`. The inner pair holds a Boolean and the unit value, and the outer pair holds the first Boolean and that inner pair. Form both pairs with Σ-Intro and use Conv with the symmetry of the calculated type equality.

In the step `.sigma .bool (.var 1)`, the codomain of the pair type has its own binder. The recursive result has moved from `#0` to `#1` there. A codomain `.var 0` would refer to the Boolean component instead.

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

*Definition 10.3 (Unit and Empty).* Both types are in $`\mathsf U_0`. Unit has the introduction rule for $`\mathsf{tt}`, which marked the end of the tuple. Empty has an elimination rule that lets us use an alleged element of Empty at any well-formed target.

$$`\dfrac{}{\Gamma\vdash\mathsf{Unit}:\mathsf U_0}\quad\dfrac{}{\Gamma\vdash\mathsf{tt}:\mathsf{Unit}}\quad\dfrac{}{\Gamma\vdash\mathsf{Empty}:\mathsf U_0}\quad\dfrac{\Gamma\vdash A:\mathsf U_i\quad\Gamma\vdash e:\mathsf{Empty}}{\Gamma\vdash\mathsf{absurd}\ A\ e:A}`

*Theorem 10.2 (From an impossible Boolean equality).* Assume $`h:\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`. Define `IsTrue` to return Unit at true and Empty at false by a conditional. Use If-True backwards in Conv to give `tt` the source instance of this family. Transport that value along `h`. If-False now converts its type to Empty. Discharging the assumption with Π-Intro gives the function below.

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

Define `plus m n` by recursion on the second argument, taking `m` at zero and the successor of the recursive result at a successor. Thus $`n+0\equiv n` even for a free variable $`n`. For $`0+n` with a variable in the recursive position, neither computation equation applies at the head. We can still construct a proof of identity.

*Theorem 10.3 (Zero on the left).* Use the family $`P(z)=\mathrm{Id}_{\mathsf{Nat}}(0+z,z)`. At zero, the zero equation converts $`\mathsf{refl}\ 0` to the required type. At a successor, assume $`ih:P(k)`. Use the transport family $`w.\mathrm{Id}_{\mathsf{Nat}}(S(0+k),S w)`. Its source takes reflexivity at $`S(0+k)`. Its destination is $`\mathrm{Id}_{\mathsf{Nat}}(S(0+k),S k)`, and the successor equation for addition converts that type to $`P(S k)`. Apply the eliminator under a lambda.

The step uses `apSucc` to build that transport. The predecessor `#1` in the step becomes `#2` under the extra binder of the transport family. The recursive proof stays at `#0` in the step itself, where it is passed as the evidence for transport.

```lean
example : zstep = apSucc (plus .zero (.var 1)) (.var 0) :=
  rfl

example : Has [] zeroPlus (.pi .nat motive) :=
  zeroPlus_typed
```

# 10.7 New Cases of the Checker
%%%
tag := "ch10-v2-s7"
number := false
%%%

Synthesis for the eliminator checks the input at Nat. It synthesizes a universe for the family under a fresh Nat, then checks the base at the zero instance and the step at `stepTy` under both binders. The returned type is `inst P n`. Empty elimination classifies the target and checks its evidence at Empty. The conversion procedure can expose a zero or a successor and use the corresponding equation inside a type.

*Theorem 10.4 (Soundness after extension).* The same implications of [Chapter 9](chapter-09/index.html#ch09-v2-s7) still apply. Each successful premise of the eliminator yields the corresponding derivation by the induction hypothesis on the budget. The declarative `Has.natrec` rule combines the four derivations. For a successful check of the induction proof, soundness recovers the context, the universe of its type and its typing derivation.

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

Lean writes the family as a function from Nat to a sort. The step of `Nat.rec` takes two named arguments in order, first the predecessor and then the recursive result. In the object tree the last binder is the most recent one. Lean’s `induction` exposes the same two cases. Here Lean’s addition also computes on its second argument.

```lean
example :
    @Nat.rec (fun _ => Nat) 0 (fun _ ih => ih + 2) 2 = 4 :=
  rfl

example (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
```

# 10.9 Checking the Indices and the Budget
%%%
tag := "ch10-v2-s9"
number := false
%%%

In a context with a natural number and an outer Boolean, a family may use that Boolean to choose the endpoints of an identity. When the family is used to compute a step type, the outer Boolean moves from `#2` in the family to `#3` in the step. The identity index becomes the successor of `#1`. Using the recursive proof `#0` in that successor position makes the check fail.

```lean
open Dep.OpenNatExample in
example : stepTy P = I (.var 3) (.succ (.var 1)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 1) =
    .ok (I (.var 1) (.var 0)) := rfl

open Dep.OpenNatExample in
example : Dep.Check.infer 32 Γ (prog 0) = .mismatch := rfl
```

The same `zeroPlus` input exhausts the budget at 16 and succeeds at 17. At budget 17, the changed term with predecessor and evidence swapped gives a mismatch. The three equations in the companion module are computations at these inputs. Exhaustion leaves the answer open, and a mismatch records a failed check in this procedure.

```lean
example : Dep.Check.check 16 [] zeroPlus (.pi .nat motive) =
    .exhausted := zeroPlus_exhausted

example : Dep.Check.check 17 [] zeroPlus (.pi .nat motive) =
    .ok () := zeroPlus_checked

#check swappedStep_rejected
```

The derivations above still leave open whether conversion is confluent and whether execution of every closed typed term makes progress and preserves typing. The checks in this chapter establish particular executions and typings and use the soundness implication for successful runs.

# 10.10 Definitions, Theorems and New Lean Constructs
%%%
tag := "ch10-v2-s10"
number := false
%%%

Definitions 10.1–10.3 give the new typing and computation rules. Theorems 10.1–10.3 build a two-reply tuple, a function to Empty and an induction proof. Theorem 10.4 explains how successful checks still give typing derivations.

Lean’s `Nat.rec` takes an explicit family, a base value and a step function. The step takes the predecessor before the induction hypothesis. The exercise, homework and solutions sheets below use the same object-language syntax and checker as the chapter.
