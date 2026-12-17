import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch10
import DTBook.Demo.Ch11Safety
import DTBook.Demo.Ch11Comparison

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Confluence and Safety for the Dependent Language" =>

%%%
tag := "ch11"
file := "chapter-11"
number := false
%%%

:::chapterGuide
*In this chapter.* Join two reductions, use the common reduct to distinguish type heads, and prove that a successful check of a closed term guarantees a value or a next step at every finite execution point.

*Prerequisites.* [Conversion](chapter-04/index.html), [soundness](chapter-09/index.html) and [natural number elimination](chapter-10/index.html).
:::

*Lean 4* · [DTBook.Demo.Ch11](lean/Ch11.html) · [DTBook.Demo.Ch11Safety](lean/Ch11Safety.html) · [All Lean sources](lean/index.html)

What stops a Boolean reply from being used as a function after its type computes? A conditional type can change its outer constructor, so inspecting the type before reducing it is insufficient. We start with two ways to reduce one term and build a common destination. That property will let us identify the shape of a value and explain why execution can proceed.

# 11.1 Why Head Constructors Need a Proof
%%%
tag := "ch11-v2-s1"
number := false
%%%

In Chapter 5, a reply at $`T(\mathsf{true})` has type Bool by conversion. At $`T(\mathsf{false})` it has a function type. If the two types were convertible, a Boolean literal could be used in function position. Definition 4.2 allows equations to be read backwards and chained. To rule out such a chain, we relate both ends to forward paths into a common expression.

Readers following the older chapter address for progress and preservation in the simple language can find those results in [Section 3.4](chapter-03/index.html#ch03-v2-s4) and [Section 3.5](chapter-03/index.html#ch03-v2-s5).

# 11.2 Forward Reduction and Execution
%%%
tag := "ch11-v2-s2"
number := false
%%%

Consider the predecessor eliminator applied to the successor of an annotated zero. Conversion may immediately return the annotated predecessor. In call-by-value execution the successor needs a value inside it. So the first execution step erases the inner annotation, using the successor congruence inside the eliminator congruence. Both choices have explicit derivations.

```lean
namespace Dep.Ch11Text
open Check NatExamples

def delayedPred : E :=
  .natrec .nat .zero (.var 1) (.succ (.ann .zero .nat))

example : Conv delayedPred (.ann .zero .nat) := .natrecSucc

example : Step delayedPred
    (.natrec .nat .zero (.var 1) (.succ .zero)) :=
  .natrecArg (.succArg .annErase)

example : ¬ Step delayedPred (.ann .zero .nat) := by
  intro h
  cases h with
  | natrecSucc v => cases v
```

The first equation has no typing or value premise. The last proof inverts the proposed execution step. Its only possible root rule needs the annotated predecessor to be a value, but Value has no annotation constructor.

# 11.3 Parallel Reduction and Substitution
%%%
tag := "ch11-v2-s3"
number := false
%%%

Write $`t\Rightarrow u` for `Par t u`. A congruence rule reduces several children in one derivation, including under binders. A root rule may develop its surviving children at the same time. Each term can also stay as it is (`Par.rfl`). The relation is on raw expressions, and `Par.conv` turns each parallel step into conversion.

For a beta step, suppose $`b\Rightarrow bprime` and $`a\Rightarrow aprime`. The result of contracting the outer application with these choices is $`bprime[aprime]`. To compare it with the choice that contracts only the root, we need $`b[a]\Rightarrow bprime[aprime]`. The proof of `Par.sub` follows the reduction of the body and the pointwise reductions of the substitution. Under a binder the new index stays fixed, while the old replacements are raised. Under the natural number step this construction is applied twice.

```lean
example (b : Par t u) (a : Par x y) :
    Par (inst t x) (inst u y) := b.inst a

example : lift (single .zero) 1 = .zero := rfl

example : lift (lift (single .zero)) 1 = .var 1 := rfl
```

In the two-binder step, index one names the predecessor. Lifting just once would let the substitution replace that bound predecessor with zero. Two lifts preserve it.

# 11.4 Complete Development and the Diamond
%%%
tag := "ch11-v2-s4"
number := false
%%%

Use the identity function on annotated zero. Reducing only the outer beta leaves the annotated zero. Reducing only the argument leaves the application with zero. Erasing the remaining annotation in the first path and taking beta in the second both produce zero. In the code, the two right-hand paths are built directly.

```lean
def call : E := .app (.lam (.var 0)) (.ann .zero .nat)
def onlyArg : E := .app (.lam (.var 0)) .zero

theorem callRoot : Par call (.ann .zero .nat) :=
  .beta .var (Par.rfl _)

theorem callInside : Par call onlyArg :=
  .app (.lam .var) (.annErase .zero)

example : Par (.ann .zero .nat) .zero ∧ Par onlyArg .zero :=
  ⟨.annErase .zero, .beta .var .zero⟩

example : cd call = .zero := rfl
```

The complete development cd chooses the visible root redex at the original expression and develops its children as specified by that rule. For the overlap above, substitution of developments yields the common result. The general triangle theorem says that every one-step result reduces in parallel to cd of its source. Using the same destination for two triangles yields the diamond. Development can expose a fresh redex. For example, contracting the successor root with step index zero leaves a recursive call at zero that can still contract.

```lean
example : cd (.natrec .nat .zero (.var 0) (.succ .zero)) =
    .natrec .nat .zero (.var 0) .zero := rfl

example (p : Par t u) : Par u (cd t) := p.triangle
```

# 11.5 Confluence, Separation and Injectivity
%%%
tag := "ch11-v2-s5"
number := false
%%%

*Theorem 11.1 (Confluence).* Write $`\Rightarrow^*` for a finite parallel path, including the empty path. Push one step across a path by repeatedly using the diamond (`Par.strip`). Induct on the other path to join two paths from the same source. Now joinability composes: when two joins share an endpoint, confluence joins the two paths out of that endpoint. The rules of conversion therefore produce a join, and two forward paths to a join themselves give a conversion.

```lean
example (p : ParStar t u) (q : ParStar t v) :
    ∃ w, ParStar u w ∧ ParStar v w := p.confluent q

example : Conv a b ↔ ∃ w, ParStar a w ∧ ParStar b w :=
  conv_iff_join
```

*Corollary 11.2 (Separation and injectivity).* The separation argument applies to already visible type constructors. Such a head survives forward reduction. In particular, a common destination of Bool and a product would have to retain both heads. For two products the common destination has two component paths. Reading each pair of component paths back as a conversion gives injectivity. The same argument applies to sums and identity types; universe levels are preserved without component paths.

```lean
example (h : Conv .bool (.univ i)) : False := by
  cases h.separation (k := .bool) (l := .univ i) rfl rfl

example (h : Conv (.pi A B) (.pi C D)) : Conv A C ∧ Conv B D :=
  h.pi_inj
```

# 11.6 Canonical Forms and Progress
%%%
tag := "ch11-v2-s6"
number := false
%%%

*Theorem 11.3 (Progress).* A closed typed term is a value or can take a step. For application, first use the induction hypothesis on the function. If it is a value, use the hypothesis on the argument. When both are values the typing of the function gives a product, possibly by conversion. The value’s own type head must agree with that product by separation. Inversion of its canonical form yields a lambda, so the beta rule applies. For a natural number eliminator the same reasoning gives zero or a successor value when the scrutinee has stopped.

```lean
example (h : Has [] t A) (v : Value t) (c : Conv A (.pi B C)) :
    Canonical .pi t := h.canonical v c rfl

example (h : Has [] t A) : Value t ∨ ∃ u, Step t u :=
  progress h
```

# 11.7 Preservation at Dependent Types
%%%
tag := "ch11-v2-s7"
number := false
%%%

*Theorem 11.4 (Preservation).* In a well-formed context a step preserves the original type. In the beta case, inversion identifies the lambda’s product type and injectivity reconciles it with the product used by the application. Convert the argument to the required domain and substitute it into the body. The two codomains remain convertible after substitution, so the result keeps the application type.

For `natrecArg` the input changes from $`t` to $`u`. Its induction hypothesis supplies Nat at $`u`, so the eliminator can be typed with $`P[u]`. The original type was $`P[t]`. Every execution step gives a conversion (`Step.conv`); `Conv.inst_arg` carries its symmetry through the family. Use the original typing of $`t` to show that $`P[t]` is a type, then finish with Conv. The root successor rule requires a value as the predecessor. It substitutes the recursive call at that predecessor for the induction-hypothesis variable, without evaluating the call first. Homework 11.5 asks you to type the resulting term.

```lean
theorem recArgTyped (wf : WF Γ) (d : Step t u)
    (p : Has (.nat :: Γ) P (.univ i))
    (zT : Has Γ z (inst P .zero))
    (sT : Has (P :: .nat :: Γ) s (stepTy P))
    (tT : Has Γ t .nat) :
    Has Γ (.natrec P z s u) (inst P t) :=
  .conv (.natrec p zT sT (preservation wf tT d))
    (d.conv.symm.inst_arg _) (tT.inst_type p)
```

The remaining work in this Lean example lies in preserving the scrutinee’s Nat type. In the inductive proof that premise is supplied by the hypothesis for its smaller step. Transport at reflexivity instead needs identity injectivity: the actual reflexivity endpoints are equal, and after conversion both expected endpoints can be substituted into the same family.

# 11.8 From Successful Checking to Safe Execution
%%%
tag := "ch11-v2-s8"
number := false
%%%

*Corollary 11.5 (Safety after success).* First recover the typing derivation by soundness from Chapter 9. Apply preservation along the finite execution path, starting with the empty well-formed context. Then use progress at the reached term. The path can be empty and the conclusion holds at every finite point. It does not require a bound on the number of execution steps.

```lean
theorem annotatedDoublePath :
    Steps (.app (.ann double (arr .nat .nat)) (num 2)) (num 4) :=
  .head (.appFun .annErase) double_two_runs

example : Value (num 4) ∨ ∃ w, Step (num 4) w :=
  infer_safe double_two_inferred annotatedDoublePath

example (h : check fuel [] t A = .ok ()) (run : Steps t u) :
    Value u ∨ ∃ w, Step u w := check_safe h run
```

An open variable in a well-formed context may synthesize a type without having a next execution step. This is why the safety statements for the public checker use an empty context. The preservation lemma itself accepts any well-formed context.

# 11.9 What a Comparison or a Stopped Run Tells Us
%%%
tag := "ch11-v2-s9"
number := false
%%%

Head search stops at a lambda. Deep search can still erase an annotation under that lambda, though execution does not enter the body. For deep search, next returning none characterizes syntactic normality. Two convertible terms in deep normal form must agree: their common reduct can only be each of those forms itself. A completed comparison can therefore report genuine non-convertibility.

*Theorem 11.6 (Comparison mismatch).* If compare returns mismatch, the expressions are not convertible. When it returns a result other than exhaustion, non-convertibility also implies mismatch. At budget zero the reply types for true and false exhaust. At budget one their comparison completes and finds different normal forms. A reducible lambda and its development can also exhaust at zero. Syntactically identical inputs take the equality shortcut even at zero.

```lean
example : compare 0 (T (.lit true)) (T (.lit false)) =
    .exhausted := rfl

example : compare 1 (T (.lit true)) (T (.lit false)) =
    .mismatch := rfl

example : ¬ Conv (T (.lit true)) (T (.lit false)) :=
  compare_mismatch_correct (fuel := 1) rfl

example : compare 0 (.lam (.ann .zero .nat)) (.lam .zero) =
    .exhausted := rfl

def bareCall : E := .app (.lam (.var 0)) (.lit true)

example : Has [] bareCall .bool :=
  .app (.lam (.pi .bool .bool) (.var .here)) .lit

example (n : Nat) : infer (n + 2) [] bareCall = .mismatch := rfl
```

The bare call has a declarative type even though synthesis cannot start at its unannotated lambda. A checker mismatch can thus come from a missing synthesis rule, apart from the comparison of two types. Exhaustion in comparison or checking alone settles neither conversion nor typing. Optional Homework 11.7 proves a narrower statement about reduce: once it succeeds, one more unit of fuel preserves that same result. It gives no fuel bound for a computation that has only exhausted so far.

Progress and preservation allow an execution to keep taking steps. They do not prove that every typed term terminates. In particular a closed Empty term, if one were given, could not reach a value. Excluding all closed Empty terms would require more. The guarantee obtained here is that a successful check gives a typing derivation and rules out getting stuck at a finite execution point of a closed program.

```lean
end Dep.Ch11Text
```

The book began by asking whether we could check a program before execution when its result type depends on its input. From a Boolean circuit we built replies with modes, rules for moving those replies, and a type for a counted sequence. A successful check of a closed program now rules out getting stuck after any finite execution. That guarantee leaves separate questions about which programs the checker accepts and which computations terminate.

# 11.10 Definitions, Theorems and Lean Reference
%%%
tag := "ch11-v2-s10"
number := false
%%%

In the proof modules, Par and ParStar describe reduction, while Step and Steps describe execution. The triangle and path theorems support separation, injectivity and the canonical forms. In Lean the shape proofs use cases on indexed derivations; preservation and the optional fuel proof use induction. The exercise and homework sheets ask for smaller derivations that use these same constructors and lemmas.

Read the Lean proofs in the companion modules [DTBook.Demo.Ch11Parallel](lean/Ch11Parallel.html), [DTBook.Demo.Ch11](lean/Ch11.html), [DTBook.Demo.Ch11Safety](lean/Ch11Safety.html), [DTBook.Demo.Ch11Comparison](lean/Ch11Comparison.html).
