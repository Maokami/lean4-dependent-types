import DTBook.Disclosure
import DTBook.Ch18
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "A Bidirectional Type Checker" =>
%%%
tag := "ch19"
file := "chapter-19"
%%%

Chapters 16–18 defined the judgment $`\Gamma\vdash t:A` of the core language as an inductive relation and proved facts about particular derivations. They gave no procedure that decides, for a given $`\Gamma`, $`t` and $`A`, whether a derivation exists. In [Chapter 12](chapter-12/index.html) we wrote such a procedure for the simply typed language, a function `infer` that computes the type of a term, and proved that it agrees with the typing relation. Two features of the dependent core prevent us from copying it.

First, the abstraction $`\lambda.\,b` carries no type annotation. The term $`\lambda.\,\#0` has type $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0`, and also $`\Pi\,\mathsf{U}_1.\,\mathsf{U}_1`, and the term alone does not say which one is meant. Its domain must come from outside, from the type that the context of the term expects. Second, the rule `conv` may be applied anywhere in a derivation, so the rules do not determine where types must be compared or how much computation a comparison needs. We have not proved that reduction terminates on well-typed terms, so a checker that reduces types needs an explicit bound.

*Bidirectional type checking* answers the first problem by splitting the judgment into two modes. In *synthesis*, written $`\Gamma\vdash t\Rightarrow A`, the type is an output computed from the term; variables, universes, names, products and applications are synthesized. In *checking*, written $`\Gamma\vdash t\Leftarrow A`, the type is an input; abstractions are checked, and every other term is checked by synthesizing its type and comparing it with the expected one. We answer the second problem with two bounds: a *depth* that limits how often the modes may call each other, and a *fuel* that limits each head reduction. Every successful answer of the checker carries a derivation of $`\Gamma\vdash t:A`, so a success is justified by construction.

By the end of the chapter we will have implemented head reduction with fuel, the comparison of types, and the application and abstraction cases of the checker. We will compute that a variable of type $`c_0` is accepted at type $`\mathsf{U}_0` with one unit of fuel and runs out of fuel with none, and that the application of a dependent function receives the instantiated codomain as its type.

# Answers and bounded head reduction
%%%
tag := "ch19-s1"
%%%

*Definition 19.1 (Answers).* A run of the checker either succeeds with a value or fails with one of two reasons. The reason `mismatch` means that the checker met a form it does not accept, such as a non-product in the function position of an application. The reason `exhausted` means that the depth or the fuel ran out.

```lean
namespace Core

inductive Failure where
  | mismatch
  | exhausted
  deriving DecidableEq, Repr

abbrev Result := Except Failure
```

*Definition 19.2 (One head step).* `headStep t` looks for a weak head reduction step from $`t`. If it finds one, it returns the next expression together with the derivation of the step; otherwise it returns `none`. It follows the three rules of Definition 17.1: δ at $`c_0`, β at an applied abstraction, and `fn` in the function position of any other application.

```lean
def headStep (t : E) : Option {u // Red t u} :=
  match t with
  | .name 0 => some ⟨_, .delta⟩
  | .app (.lam b) a => some ⟨instantiate b a, .beta⟩
  | .app f a => (headStep f).map fun ⟨g, s⟩ => ⟨.app g a, .fn s⟩
  | _ => none
```

The result type `{u // Red t u}` is a subtype: each value is an expression $`u` packed with a proof of $`t\to u`. The function cannot return a step that the rules do not justify.

*Definition 19.3 (Head reduction with fuel).* `head fuel t` applies `headStep` until no step is found or the fuel is spent. It returns the final expression $`u` together with a path $`t\to^* u`. If no step is found, it returns $`t` with the empty path, even when the fuel is $`0`. If a step exists and the fuel is $`0`, it fails with `exhausted`. Writing `head` is Exercise 19.1.

*Definition 19.4 (Comparing types).* `compareHeads fuel a b` decides joinability in the following restricted way. If $`a` and $`b` are equal syntax trees, they are joinable at $`b`. Otherwise it computes the heads of $`a` and of $`b` with the given fuel and returns a join if the two heads are equal syntax trees; if not, it fails with `mismatch`. It never reduces inside an abstraction or a product. Writing `compareHeads` is Exercise 19.2.

# Synthesis and checking
%%%
tag := "ch19-s2"
%%%

The successful answers of the checker are subtypes, so that each carries its derivation.

*Definition 19.5 (Certified answers).* A synthesized type of $`t` in $`\Gamma` is a type $`A` with a derivation of $`\Gamma\vdash t:A`. A classification of $`A` is a level $`i` with a derivation of $`\Gamma\vdash A:\mathsf{U}_i`.

```lean
abbrev Synth (Γ : List E) (t : E) := {A // Has Path Γ t A}
abbrev Classifies (Γ : List E) (A : E) := {i // Has Path Γ A (.univ i)}
```

*Definition 19.6 (The checker).* Three functions call one another. Each takes the depth $`d` and the fuel $`k`; each call from one of them to another lowers the depth by one, and at depth $`0` the answer is `exhausted`.

* `synth d k Γ t` synthesizes a type. A variable is looked up in $`\Gamma`, $`\mathsf{U}_i` receives $`\mathsf{U}_{i+1}`, and $`c_0` receives $`\mathsf{U}_1`. An unregistered name and an abstraction give `mismatch`. A product $`\Pi\,A.\,B` classifies $`A` in $`\Gamma` and $`B` in $`A::\Gamma` and receives the larger universe.
* `checks d k Γ t A` checks $`t` against $`A`. An abstraction is handled by its own rule below. Any other term is synthesized and its type is compared with $`A` by `compareHeads`.
* `classify d k Γ A` synthesizes the type of $`A` and reduces it to a universe with `head`.

The two cases that move information between the modes are the following.

$$`\dfrac{\Gamma\vdash f\Rightarrow F\qquad F\to^*\Pi\,A.\,B\qquad\Gamma\vdash a\Leftarrow A}{\Gamma\vdash f\,a\Rightarrow B[a]}\qquad\dfrac{C\to^*\Pi\,D.\,B\qquad\Gamma\vdash D\Rightarrow E\qquad E\to^*\mathsf{U}_i\qquad D::\Gamma\vdash b\Leftarrow B}{\Gamma\vdash\lambda.\,b\Leftarrow C}`

In the application rule the type of the function is synthesized, reduced to a product, and its domain becomes the expected type of the argument; the result is the codomain instantiated with the argument, as in the rule `app`. In the abstraction rule the expected type supplies the domain that the term lacks. The domain $`D` must itself be a type: its synthesized type $`E` is reduced to a universe, as `classify` does. In the context $`[c_0]` the domain $`\#0` synthesizes $`c_0`, which reduces to $`\mathsf{U}_0` by one δ-step, so $`\lambda.\,\#0` checks against $`\Pi\,\#0.\,\#1`; requiring $`\Gamma\vdash D\Rightarrow\mathsf{U}_i` directly would reject it. Each premise of the form $`X\to^*Y` is computed by `head`, and the resulting path is used with `conv` to build the derivation. Writing these two cases is Exercises 19.3 and 19.4.

*Definition 19.7 (Checking a context and the public interface).* `context d k Γ` classifies each assumption of $`\Gamma`, starting with the oldest one, and returns a proof that $`\Gamma` is well formed. `inferCore d k Γ t` checks the context and synthesizes a type of $`t`. `checkCore d k Γ t A` checks the context, classifies $`A`, and checks $`t` against $`A`. The two public functions return only `Result E` and `Result Unit`: they discard the derivations that the inner functions computed. [Chapter 20](chapter-20/index.html) proves that a success of the public functions still implies a derivation.

The code of Definitions 19.6 and 19.7 depends on Exercises 19.1 and 19.2, so it appears in the starter code of the Exercises, and in full in the Solutions.

# What the answers mean
%%%
tag := "ch19-s3"
%%%

*Example 19.1 (A dependent application).* Let the context contain one assumption $`f:\Pi X{:}\mathsf{U}_1.\,X`, written $`\Pi\,\mathsf{U}_1.\,\#0`. To synthesize a type of $`f\,\mathsf{U}_0`, the checker looks up $`f`, finds that its type is already a product, and checks the argument $`\mathsf{U}_0` against the domain $`\mathsf{U}_1`. Synthesis gives $`\mathsf{U}_0\Rightarrow\mathsf{U}_1`, and the comparison succeeds immediately. The result is the codomain $`\#0` instantiated with $`\mathsf{U}_0`, that is, $`\mathsf{U}_0`. The index $`\#0` in the codomain is the parameter bound by $`\Pi`, not the variable $`f`. The derivation is built in a context with an assumption; the checker never needs a closed term for $`f`.

*Example 19.2 (One term, two modes).* Synthesis of $`\lambda.\,\#0` fails with `mismatch`, because an abstraction has no annotation. Checking the same term against $`\Pi\,\mathsf{U}_0.\,\mathsf{U}_0` succeeds: the checker adds $`\mathsf{U}_0` to the context and checks the body $`\#0` against $`\mathsf{U}_0`. So `mismatch` from synthesis is not evidence that the term has no type.

*Example 19.3 (Fuel).* In the context $`[c_0]`, the variable $`\#0` has type $`c_0`. To check it against $`\mathsf{U}_0`, `compareHeads` must reduce $`c_0` by one δ-step. With fuel $`1` the check succeeds; with fuel $`0` it fails with `exhausted`, although the depth is the same. Exercise 19.5 verifies both answers.

These examples fix the meaning of the three answers. A success comes with a derivation. `exhausted` says only that one of the two bounds was too small. `mismatch` says that this procedure, with its restricted conversion check, found no derivation along the way it searched. Neither failure is a proof that the judgment is not derivable, and no theorem in this course computes a depth and fuel that are always large enough.

# Exercises
%%%
tag := "ch19-s4"
number := false
%%%

Do the exercises in the Lean editor below or in a local copy of the chapter's code. All exercises of this chapter fill the holes of one piece of starter code, given in full here. It contains `head` and `compareHeads` (Exercises 19.1–19.2), the checker of Definition 19.6 with two holes (Exercises 19.3–19.4), the context check and public interface of Definition 19.7, which are complete, and the statements of Exercises 19.5–19.7. Each `sorry` marks a part to complete.

```lean -keep
def head (fuel : Nat) (t : E) : Result {u // Path t u} := by
  sorry

def compareHeads (fuel : Nat) (a b : E) : Result (PLift (Join Path a b)) := by
  sorry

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
        sorry

  def checks : (depth fuel : Nat) → (Γ : List E) → (t A : E) → Result (PLift (Has Path Γ t A))
    | 0, _, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t, A =>
      match t with
      | .lam b => by
        sorry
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
  sorry

theorem aliasExhausted : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := by
  sorry

theorem piResult : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) =
    .ok (.univ 0) := by
  sorry

theorem fuelBoundary : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted := by
  sorry
```

*19.1.* Implement `head` as in Definition 19.3. Recurse on the fuel; the answer carries the path from $`t` to the returned expression.

:::disclosure
Hint

If `headStep t` returns `none`, return $`t` with `Path.refl`, whatever the fuel. If it returns a step and the fuel is $`0`, fail with `exhausted`. Otherwise reduce the next expression with one unit of fuel less and put the step in front of the path.
:::

:::disclosure
Hint 2

If `headStep t` returns $`u` and `s : Red t u`, and the recursive call on $`u` succeeds with $`v` and `p : Path u v`, then the two pieces of evidence share the middle expression $`u`, so `Path.cons s p` is a path from $`t` to $`v`.
:::

*19.2.* Implement `compareHeads` as in Definition 19.4.

:::disclosure
Hint

Test syntactic equality first with `if eq : a = b then …`, so that the proof of equality is available to build the join. Otherwise compute both heads and compare them in the same way. Do not add any rule that reduces inside the body of an abstraction or inside a product.
:::

*19.3.* Complete the application case of `synth`. Synthesize the type of the function, reduce it to a product, check the argument against the domain, and on success return the codomain instantiated with the argument.

:::disclosure
Hint

Write `match eq : form with` on the head of the function type. The equation `eq` lets you transport the path from the function type to the product with `eq ▸ p` and apply `conv` to the derivation of the function.
:::

:::disclosure
Hint 2

`PLift.down` extracts the derivation from a successful answer of `checks`. Choose the constructors of `Has` for the derivation separately from the error handling: the `do` notation propagates failures, and you only build the derivation for the successful path.
:::

*19.4.* Complete the abstraction case of `checks`. Reduce the expected type to a product, classify its domain, and check the body against its codomain in the extended context.

:::disclosure
Hint

The derivation is `lam` applied to the classification of the domain and the derivation of the body, followed by `conv` with the path from the expected type to the product. Here the path goes from the expected type, so it is the right component of the join.
:::

*19.5.* Compare `aliasAccepted` and `aliasExhausted`. Their context, term, expected type and depth agree; only the fuel differs. Explain the two answers, then prove them.

:::disclosure
Hint

In the context $`[c_0]` the variable $`\#0` has type $`c_0`. Comparing it with the expected type $`\mathsf{U}_0` needs one δ-step. Once the checker is complete, both statements hold by `rfl`.
:::

*19.6.* Verify Example 19.1 with `piResult`.

:::disclosure
Hint

The proof is `rfl`. Before running it, compute the answer by hand as in Example 19.1.
:::

*19.7.* With fuel $`0`, do `head` on $`\mathsf{U}_1` and `head` on $`c_0` give the same answer? Predict, then prove `fuelBoundary`.

:::disclosure
Hint

The universe has no head step, and the name has one.
:::

# Solutions and Further Reading
%%%
tag := "ch19-s5"
number := false
%%%

*19.1.* The recursion is on the fuel. The base case without a step returns the empty path before the fuel is inspected.

```lean
def head (fuel : Nat) (t : E) : Result {u // Path t u} :=
  match headStep t with
  | none => .ok ⟨t, .refl⟩
  | some ⟨u,s⟩ =>
    match fuel with
    | 0 => .error .exhausted
    | k+1 => do
      let ⟨v,p⟩ ← head k u
      pure ⟨v, .cons s p⟩
```

*19.2.* The first test needs no reduction at all. In the second, both heads are computed with the same fuel.

```lean
def compareHeads (fuel : Nat) (a b : E) : Result (PLift (Join Path a b)) := do
  if eq : a = b then
    return ⟨⟨b, eq ▸ Path.refl, .refl⟩⟩
  let ⟨x,hx⟩ ← head fuel a
  let ⟨y,hy⟩ ← head fuel b
  if eq : x = y then return ⟨⟨y, eq ▸ hx, hy⟩⟩
  throw .mismatch
```

*19.3 and 19.4.* In the application case, the derivation is `app` applied to the function derivation converted to the product type and to the argument derivation. In $`f\,\mathsf{U}_0` of Example 19.1, the codomain $`\#0` does not refer to $`f`: it is the parameter of the product, so the branch for index $`0` of `instantiate` replaces it by $`\mathsf{U}_0`. In the abstraction case, conversely, the codomain of the product that was received becomes the expected type of the body.

```lean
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
      | .app f a => do
        let ⟨F,hf⟩ ← synth d fuel Γ f
        let ⟨form,p⟩ ← head fuel F
        match eq : form with
        | .pi A B =>
          let ha ← checks d fuel Γ a A
          return ⟨instantiate B a, .app (.conv hf ⟨_,eq ▸ p,.refl⟩) ha.down⟩
        | _ => throw .mismatch

  def checks : (depth fuel : Nat) → (Γ : List E) → (t A : E) → Result (PLift (Has Path Γ t A))
    | 0, _, _, _, _ => .error .exhausted
    | d+1, fuel, Γ, t, A =>
      match t with
      | .lam b => do
        let ⟨form,p⟩ ← head fuel A
        match eq : form with
        | .pi D B =>
          let ⟨_,hd⟩ ← classify d fuel Γ D
          let hb ← checks d fuel (D::Γ) b B
          return ⟨.conv (.lam hd hb.down) ⟨_,.refl,eq ▸ p⟩⟩
        | _ => throw .mismatch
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
```

The context check and the public interface are unchanged from the starter code.

```lean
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
```

*19.5.* The context $`[c_0]` is well formed, and $`\mathsf{U}_0` is classified, with either fuel. Synthesis gives $`\#0\Rightarrow c_0`. The comparison of $`c_0` with $`\mathsf{U}_0` needs one δ-step: with fuel $`1` it succeeds, and with fuel $`0` `head` fails with `exhausted`. As a variation, with depth $`0` even the synthesis of $`\mathsf{U}_0`, which needs no δ-step, is `exhausted`.

```lean
theorem aliasAccepted : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := rfl

theorem aliasExhausted : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := rfl
```

*19.6.* The computation of Example 19.1.

```lean
theorem piResult : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) =
    .ok (.univ 0) := rfl
```

*19.7.* No. When `headStep` finds no step, `head` returns the empty path, so $`\mathsf{U}_1` is returned unchanged even with fuel $`0`. The name $`c_0` needs a δ-step, so with the same fuel the answer is `exhausted`.

```lean
theorem fuelBoundary : head 0 (.univ 1) = .ok ⟨.univ 1, .refl⟩ ∧ head 0 (.name 0) = .error .exhausted :=
  ⟨rfl, rfl⟩
```

*Public statements of this chapter.* The following checks fix the interface of the checker and its answers on the examples of §19.3. They are used in Chapter 20.

```lean
example (k : Nat) (t : E) : Result {u // Path t u} := head k t
example (k : Nat) (a b : E) : Result (PLift (Join Path a b)) := compareHeads k a b
example (d k : Nat) (Γ : List E) : Result (PLift (WF Path Γ)) := context d k Γ
example (Γ : List E) (t : E) : Synth Γ t = {A // Has Path Γ t A} := rfl
example (Γ : List E) (A : E) : Classifies Γ A = {i // Has Path Γ A (.univ i)} := rfl
example (d k : Nat) (Γ : List E) (t : E) : Result (Synth Γ t) := synth d k Γ t
example (d k : Nat) (Γ : List E) (t A : E) : Result (PLift (Has Path Γ t A)) := checks d k Γ t A
example (d k : Nat) (Γ : List E) (A : E) : Result (Classifies Γ A) := classify d k Γ A
example (d k : Nat) : context d k [] = .ok ⟨.nil⟩ := rfl
example (d k : Nat) (Γ : List E) (A : E) : context d k (A :: Γ) = (do
    let wf ← context d k Γ
    let ⟨_, h⟩ ← classify d k Γ A
    pure ⟨.cons wf.down h⟩) := rfl
example (i : Nat) : head 0 (.univ i) = .ok ⟨.univ i, .refl⟩ := rfl
example : head 0 (.name 0) = .error .exhausted := rfl
example (d k : Nat) (Γ : List E) (t : E) : inferCore d k Γ t = (do
    let _ ← context d k Γ
    let ans ← synth d k Γ t
    pure ans.val) := rfl
example (d k : Nat) (Γ : List E) (t A : E) : checkCore d k Γ t A = (do
    let _ ← context d k Γ
    let _ ← classify d k Γ A
    let _ ← checks d k Γ t A
    pure ()) := rfl
example (i k : Nat) : inferCore 4 k [] (.univ i) = .ok (.univ (i+1)) := rfl
example (k : Nat) (t : E) : inferCore 0 k [] t = .error .exhausted := rfl
example : inferCore 16 2 [.var 0] (.univ 0) = .error .mismatch := rfl
example : checkCore 16 2 [.var 0] (.univ 0) (.univ 1) = .error .mismatch := rfl
example : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 5)) = .error .mismatch := rfl
example : checks 16 2 [] (.lam (.var 0)) (.pi (.var 0) (.var 0)) = .error .mismatch := rfl
example : checkCore 12 1 [.name 0] (.var 0) (.univ 0) = .ok () := aliasAccepted
example : checkCore 12 0 [.name 0] (.var 0) (.univ 0) = .error .exhausted := aliasExhausted
example : inferCore 16 2 [.pi (.univ 1) (.var 0)] (.app (.var 0) (.univ 0)) = .ok (.univ 0) := piResult
example : checkCore 16 2 [] (.lam (.var 0)) (.pi (.univ 0) (.univ 0)) = .ok () := rfl
-- The domain #0 synthesizes c₀, which classify reduces to U₀ (the abstraction rule's premise).
example : checkCore 16 2 [.name 0] (.lam (.var 0)) (.pi (.var 0) (.var 1)) = .ok () := rfl
example : inferCore 16 2 [] (.lam (.var 0)) = .error .mismatch := rfl

end Core
```

The last two checks are Example 19.2. The check with argument $`\mathsf{U}_5` fails because $`\mathsf{U}_5:\mathsf{U}_6` does not match the domain $`\mathsf{U}_1`, and the check of $`\lambda.\,\#0` against $`\Pi\,\#0.\,\#0` in the empty context fails because the domain $`\#0` is out of range.

*Further reading · Bidirectional typing.* Mimram presents bidirectional type checking for the simply typed λ-calculus in §4.4.5, and Nederpelt and Geuvers discuss type checking for $`\lambda{\to}` in §2.8. Dunfield and Krishnaswami survey the method and its design choices in "Bidirectional Typing" (ACM Computing Surveys, 2021). In the terminology of that survey, our abstraction rule is the standard checking rule for an unannotated λ, and our fallback from checking to synthesis is the *subsumption* rule, here with conversion in place of subtyping.

*Further reading · Certified answers.* Because each successful answer is a subtype that contains a derivation, the checker cannot return an unjustified success. This is a lightweight alternative to proving a separate soundness theorem about an untyped checker, and [Chapter 20](chapter-20/index.html) shows that the soundness of the public interface then follows by unpacking the answers.

# Sources and Formalization
%%%
tag := "ch19-s6"
number := false
%%%

Samuel Mimram, _Program = Proof_, edition of 2026-12-03: §4.4.5 (p. 227) on bidirectional type checking and §8.1.10 (p. 377) on the rules for Π-types. [§4.4.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=227) · [§8.1.10](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377)

Rob Nederpelt and Herman Geuvers, _Type Theory and Formal Proof: An Introduction_ (Cambridge University Press, 2014), §2.8 (p. 50), type checking in $`\lambda{\to}`. [Book DOI](https://doi.org/10.1017/CBO9781139567725) · [Publisher's table of contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *Definitions 19.1–19.7.* Formulated in this book. The two modes follow Mimram §4.4.5; the bounds on depth and fuel are specific to this course.
* *Examples 19.1–19.3.* Checked in Lean (`piResult`, the checks of Example 19.2 in the public statements, `aliasAccepted`, `aliasExhausted`).
* *Exercises 19.1–19.7.* Checked in Lean (`head`, `compareHeads`, `synth`, `checks`, `classify`, `fuelBoundary`).
