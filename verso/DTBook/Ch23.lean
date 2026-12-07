import VersoManual
import DTBook.Lang.SimpleMeta
import DTBook.Demo.Ch23
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Functions and Substitution" =>
%%%
tag := "ch23"
file := "chapter-23"
number := false
%%%

If the conditional of Chapter 1 is a circuit with its input wire soldered in place, a lambda leaves the input terminal open. This lets us reuse the circuit, for example with the old signal $`m`. The connection is made by substitution. Its difficult case is a wire that passes through a second function: the inner function has an input terminal of its own, and the two must stay distinct. To see both the calculation and its typing, we will run one call and build a separate derivation for it. The treatment of binding, evaluation order and simple types follows Benjamin C. Pierce's _Types and Programming Languages_ ([§§5.1, 5.3, 6.1–6.3 and 9.1–9.3](https://www.cis.upenn.edu/~bcpierce/tapl/)); we use simultaneous substitutions and leave parameter types off the term syntax. For the presentation of typing trees and individual execution steps, see _The Hitchhiker's Guide to Logical Verification_, [§1.3, pp. 6–7](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=16) and [§9.5, pp. 137–138](https://classes.cs.uchicago.edu/archive/2026/spring/32001-1/docs/hitchhikers_guide_2026.pdf#page=147).

# 2.1 Giving the Input a Name
%%%
tag := "ch23-s1"
number := false
%%%

Chapter 1 used the signal $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`. The signal takes one step to $`\mathsf{true}`. If we build a conditional that takes this signal as its condition, returns false on true, and returns true on false, its wiring specifies both the input and the response. To reuse the response with another input, set aside the condition position and give it a name. The new term is an *abstraction*. Read $`\lambda x.\,b` as “a function with parameter $`x` and body $`b`.” The dot opens the scope of the parameter. Our reusable circuit is

$$`\mathsf{flip}=\lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}.`

The whole abstraction can stand in the same positions as a literal or conditional. In particular, it can stand on the left of an *application*: $`f\ a` asks to call $`f` on the input $`a`. Application associates to the left, so $`f\ a\ b` means $`(f\ a)\ b`. The first call must return something that can itself be called. A lambda's body extends as far to the right as the enclosing expression allows, so $`\lambda x.\,f\ x` is an abstraction whose body is an application. Parentheses in $`(\lambda x.\,f\ x)\ a` mark the end of that body. There are three new term forms: a variable, an abstraction, and an application. A variable is a leaf in the tree, an abstraction has one child, and an application has two.

An occurrence of a variable is *bound* if a matching binder encloses it; the closest matching binder takes precedence. An occurrence with no binder in the expression at hand is *free*. For example, $`x` is free in the body of $`\mathsf{flip}` considered on its own, and bound in the whole abstraction. A term with no free occurrences is *closed*. Both $`m` and $`\mathsf{flip}` are closed. Calling the latter on the former will give us a closed computation, but substitution also operates on open expressions. If we inspect the body of a function with two nested parameters, the inside of that body is open relative to both parameters. A substitution that depends on the outer parameter must still work there.

Consider $`(\lambda x.\,\lambda y.\,x)\ z` in a surrounding scope that supplies $`z`. The body of the outer function is itself a function. The inner parameter $`y` is ignored; when the returned function is later called, it should give back the value supplied for $`x`. The new function therefore needs to keep the reference to $`z`. Changing the spelling of the inner parameter leaves that requirement unchanged. To make the distinction explicit in the syntax tree, we record the distance to a binder.

# 2.2 Variables Without Names
%%%
tag := "ch23-s2"
number := false
%%%

A *de Bruijn index* $`\#i` is read “the binder at position $`i`, counting outward from the innermost one.” Counting starts at zero. In the body of $`\lambda x.\,\lambda y.\,x`, the two available binders are $`y` and $`x`, in that order, so the term is $`\lambda.\,\lambda.\,\#1`. The term $`\lambda.\,\lambda.\,\#0` instead selects the inner input. Neither the conditional nor application introduces a binder. For example, all three children of a conditional in the body of a lambda count from the same position. In a body containing $`(\lambda.\,\#1)\ \#0`, the two variable leaves can refer to the same outer input, although their paths to that input have different lengths.

Open terms use the same numbers. Keep an ordered list of the variables supplied by the surroundings. At the root of a term in the surrounding scope $`z`, a reference to $`z` is $`\#0`. In the body of one intervening lambda, position zero belongs to that lambda, and the surrounding variable is now $`\#1`. More generally, under $`d` enclosing binders of the term, an index smaller than $`d` refers to one of those binders. An index $`d+i` refers to position $`i` of the surroundings. If the list has no entry there, the tree still exists as syntax. It will fail the lookup required by the variable typing rule.

To translate a named expression into this notation, walk from the root to each variable leaf, putting each new binding at the front of the list as you enter its body. Read the position of the first matching name. For $`\lambda x.\,\lambda x.\,x` this rule picks position zero, since the inner binding shadows the outer one. Renaming the inner binding and its occurrence to a fresh name gives the same tree. This is the useful part of identifying terms up to *α-equivalence*, which treats a consistent change of bound names as immaterial. With indices, there is no separate equality rule for that change. The order of the surrounding variables is part of the interpretation of an open tree. Exchanging those variables without updating the indices can change the tree's meaning.

Here is the running function in this notation. The occurrence of the input is counted where it is used, in the condition of the body.

$$`\mathsf{flip}=\lambda.\,\mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`


# 2.3 Renaming and Substitution
%%%
tag := "ch23-s3"
number := false
%%%

A *renaming* $`\rho` sends an index to an index. Write $`\operatorname{ren}\rho\,t` for the result of renaming the free references of $`t` according to that map. At a variable leaf outside any binder of $`t`, replace $`\#i` by $`\#(\rho(i))`. Keep a literal, and recur in all three children of a conditional or both children of an application. At a lambda, keep the binder and rename its body using the raised map $`\operatorname{up}(\rho)`. The new input must continue to occupy position zero. An old position $`i` was moved to $`\rho(i)` outside the binder, so the move inside the binder is from $`i+1` to $`\rho(i)+1`.

$$`\begin{aligned}\operatorname{up}(\rho)(0)&=0,&\operatorname{up}(\rho)(i+1)&=\rho(i)+1,\\\operatorname{ren}\rho\,(\lambda.\,b)&=\lambda.\,\operatorname{ren}(\operatorname{up}(\rho))\,b.\end{aligned}`

The successor map $`\mathsf{succ}(i)=i+1` describes the insertion of a new slot at the front of the surroundings. Applying this renaming to $`\lambda.\,\#0` leaves that term as it was; the variable belongs to a binder inside the tree. Applying it to $`\lambda.\,\#1` gives $`\lambda.\,\#2`, since $`\operatorname{up}(\mathsf{succ})(1)=2`. This is why shifting a tree means traversing it. Adding one to every written number would also move occurrences bound inside the tree.

*Definition 2.1 (Simultaneous substitution under a binder).* A substitution $`\sigma` assigns a term $`\sigma(i)` to each index $`i`. Write $`t[\sigma]` for simultaneous substitution into $`t`. It leaves literals alone, distributes over the children of a conditional or application, and replaces $`\#i` by $`\sigma(i)`. Beneath a lambda it uses the lifted substitution $`\operatorname{lift}(\sigma)`, whose two clauses are

$$`\begin{aligned}\operatorname{lift}(\sigma)(0)&=\#0,&\operatorname{lift}(\sigma)(i+1)&=\operatorname{ren}\mathsf{succ}\,(\sigma(i)),\\(\lambda.\,b)[\sigma]&=\lambda.\,(b[\operatorname{lift}(\sigma)]).\end{aligned}`

The first clause protects the lambda's own variable. In the second clause, $`i+1` was the old slot $`i` before entering the source binder. Find the replacement in the original map, then shift its free references to make room for the destination binder. The shift acts on the *replacement tree*. Simply increasing the index used to look up the replacement would select another entry of the substitution, and would do nothing to reposition the tree selected. Also, “simultaneous” means that after selecting a replacement we do not apply the old substitution again to the replacement. If $`\sigma(0)=\#1` and $`\sigma(1)=\mathsf{false}`, substituting into $`\#0` produces $`\#1` in the destination, even though $`\sigma` would send the source index one to a literal.

A call uses a specific simultaneous substitution. The body $`b` starts in a scope with a parameter slot at zero. The argument $`a` lives in the surrounding scope of the call. Define $`\operatorname{single}(a)(0)=a` and $`\operatorname{single}(a)(i+1)=\#i`. Write $`\operatorname{inst}(b,a)=b[\operatorname{single}(a)]`, or $`b[a/x]` with names. The second equation accounts for removing the parameter slot. For instance, instantiating $`\#1` with any argument gives $`\#0`. The old reference stepped past the parameter, whereas the new reference starts in the scope where that parameter is gone. If the occurrence is inside one more lambda, the lifted substitution accounts both for removing the call's parameter and for retaining the inner one.

Compute the substitution for $`(\lambda x.\,\lambda y.\,x)\ z`, with $`z` the only surrounding variable. At the call site the argument is $`\#0`; inside the outer lambda we find the body $`\lambda.\,\#1`. The first step of the calculation retains that body's binder, and the last step shifts the argument as it crosses the binder.

$$`\begin{aligned}\operatorname{inst}(\lambda.\,\#1,\#0)&=(\lambda.\,\#1)[\operatorname{single}(\#0)]\\&=\lambda.\,(\#1[\operatorname{lift}(\operatorname{single}(\#0))])\\&=\lambda.\,\operatorname{ren}\mathsf{succ}\,(\operatorname{single}(\#0)(0))\\&=\lambda.\,\operatorname{ren}\mathsf{succ}\,(\#0)\\&=\lambda.\,\#1.\end{aligned}`

The two occurrences of $`\lambda.\,\#1` in this display are interpreted in different surroundings. In the input body the free reference is to the parameter $`x`; in the result the same number points to $`z`. If we write names, the result is $`\lambda y.\,z`. The calculation concerns substitution, which accepts any argument term. Whether the whole application may actually take a step with a variable as its argument is a separate question.

# 2.4 Call-by-Value β
%%%
tag := "ch23-s4"
number := false
%%%

Read $`t\to_v u` as “$`t` takes one call-by-value step to $`u`.” Definition 1.1 gave three rules for the conditional, and literals were the only values of that fragment. Here a value is either a literal or a lambda. The lambda counts as a value even if its body contains work to do. The call gives its body an input before that work can be reached. In particular, the operational rules never descend into a lambda body while the abstraction stands alone.

Here are the three conditional rules from Chapter 1. A conditional first takes a step in its condition, if there is such a step. At a Boolean condition it selects exactly the corresponding branch, as a single step.

$$`\dfrac{c\to_v c'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v\mathsf{if}\ c'\ \mathsf{then}\ t\ \mathsf{else}\ e}\;\textsf{If-Cond}`

$$`\dfrac{}{\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v t}\;\textsf{If-True}\qquad\dfrac{}{\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v e}\;\textsf{If-False}`

For an application, its left child is the first place to look for a step. App-Fun needs one premise, a step of the function expression, and rebuilds the same application with that child updated. App-Arg needs two premises: (1) the function expression is a value, and (2) the argument takes one step. It keeps the function value and replaces the argument by the result of its step. The need for a *value* in (1) means that the right child cannot advance just because the left child has no step. For example, a variable has no step and is not a value. The test in App-Arg concerns a form of expression, not success at finding an applicable rule.

$$`\dfrac{f\to_v f'}{f\ a\to_v f'\ a}\;\textsf{App-Fun}\qquad\dfrac{\operatorname{Value}(f)\qquad a\to_v a'}{f\ a\to_v f\ a'}\;\textsf{App-Arg}`

The call itself is the β rule. Its operator must be an abstraction, and its argument must be a value. The result instantiates the body according to Definition 2.1. The β rule only substitutes. A conditional revealed by substitution is therefore the source of a *next* step.

$$`\dfrac{\operatorname{Value}(v)}{(\lambda x.\,b)\ v\to_v b[v/x]}\;\beta`

A conditional with a lambda as condition has no branch rule. An application with a literal in the function position may take steps in its argument under App-Arg, but cannot use β once both sides are values. The step relation makes these distinctions on the raw syntax. There is no typing premise in any of the six rules. Conversely, the calculation of $`b[a/x]` exists even when $`a` is a variable and β cannot use it. The open calculation in Section 2.3 should be read with precisely that distinction.

Now reconnect the input wire $`m`. The path below has three arrows, each one justified by its own rule instance.

$$`\begin{aligned}\mathsf{flip}\ m&\to_v\mathsf{flip}\ \mathsf{true}\\&\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\\&\to_v\mathsf{false}.\end{aligned}`

For the first step, the operator is already a lambda, and If-False gives the argument step $`m\to_v\mathsf{true}`. App-Arg rebuilds the call around that step. Now the argument is a literal, so β replaces the one occurrence of $`\#0` in the body by $`\mathsf{true}`. The last step uses If-True. Notice that the first step is inside the application, even though the operation performed there is the same conditional step as in Chapter 1. We will use this distinction between where a step takes place and which rule computes there in the proof of determinism.

# 2.5 Simple Typing Rules
%%%
tag := "ch23-s5"
number := false
%%%

The types of this language are $`\mathsf{Bool}` and arrows $`A\to B`. Read the arrow as “takes an $`A` and returns a $`B`.” Both ends are themselves types, so a function can take or return another function. Arrows associate to the right. In $`A\to B\to C` the result is a function of type $`B\to C`; in $`(A\to B)\to C` the argument is a function. The parentheses change what the first call demands. There are no term occurrences in a type of this language. Changing the argument of a call can change the result term but leaves the codomain of its chosen arrow fixed.

*Definition 2.2 (Simple typing).* Read $`\Gamma\vdash t:A` as “under the assumptions of context $`\Gamma`, the term $`t` has type $`A`.” A context lists the types at the available variable positions. Write $`A::\Gamma` for the list with $`A` as its newest entry, and write $`\varnothing` for the empty context, often left blank to the left of the turnstile. The judgment holds exactly when there is a derivation built from the following rules. Lookup $`\operatorname{Lookup}(\Gamma,i,A)` means that position $`i` of the list holds $`A`.

$$`\dfrac{}{\operatorname{Lookup}(A::\Gamma,0,A)}\;\textsf{Here}\qquad\dfrac{\operatorname{Lookup}(\Gamma,i,A)}{\operatorname{Lookup}(B::\Gamma,i+1,A)}\;\textsf{There}`

For example, to find the older Boolean in a context whose newest entry is an arrow followed by a Boolean, apply There once and Here once. The lookup consumes a context entry at every outward step. In an empty context there is no last rule for a lookup derivation, so a bare variable cannot receive a type there. The entries store only types. The variable's number is the address of the entry, and each entry is interpreted in the same way at every depth.

$$`\dfrac{}{\Gamma\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{}{\Gamma\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{\operatorname{Lookup}(\Gamma,i,A)}{\Gamma\vdash\#i:A}\;\textsf{Var}`

$$`\dfrac{\Gamma\vdash c:\mathsf{Bool}\qquad\Gamma\vdash t:A\qquad\Gamma\vdash e:A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e:A}\;\textsf{If}`

The branches in If must be given a common type. The rule checks both branches regardless of the condition, and their common type can itself be an arrow. The execution rules would select a branch as soon as the condition became a literal. A typing tree does not select a branch: it accounts for whichever branch could be selected. For example, even a literal true condition supplies no typing rule that admits a Boolean in one branch and an abstraction in the other. This restriction will give us a reason to change the language later.

$$`\dfrac{A::\Gamma\vdash b:B}{\Gamma\vdash\lambda.\,b:A\to B}\;\textsf{Lam}\qquad\dfrac{\Gamma\vdash f:A\to B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\ a:B}\;\textsf{App}`

Lam borrows one assumption to check the body and pays it back in the conclusion. More precisely, (1) put the chosen input type at the front of the context, (2) derive the body at the output type in that context, and (3) discharge the borrowed assumption and record its type on the left of the arrow. If there is another lambda inside the body, it borrows its own assumption and pays it back first. App uses the arrow in the opposite way. It demands a derivation for an argument at exactly the domain of the operator and gives the application the codomain. Both premise trees start in the same context. They need neither an extra slot for the call nor a value for the argument.

For $`\mathsf{flip}` the condition of the body determines what we need from the borrowed input. Set $`G=\mathsf{Bool}::\varnothing` and abbreviate the body by $`F=\mathsf{if}\ \#0\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`. The tree starts at the lookup just above Var. The two branches require only Lit.

$$`\dfrac{\dfrac{\dfrac{\dfrac{}{\operatorname{Lookup}(G,0,\mathsf{Bool})}\;\textsf{Here}}{G\vdash\#0:\mathsf{Bool}}\;\textsf{Var}\qquad\dfrac{}{G\vdash\mathsf{false}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{}{G\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}}{G\vdash F:\mathsf{Bool}}\;\textsf{If}}{\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}}\;\textsf{Lam}`

To type $`\mathsf{flip}\ m`, use that entire tree as the left premise of App. The right tree uses If with three Lit leaves: the condition of $`m` is false, the first branch is false, and the second is true.

$$`\dfrac{\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}\qquad\dfrac{\vdash\mathsf{false}:\mathsf{Bool}\quad\vdash\mathsf{false}:\mathsf{Bool}\quad\vdash\mathsf{true}:\mathsf{Bool}}{\vdash m:\mathsf{Bool}}\;\textsf{If}}{\vdash\mathsf{flip}\ m:\mathsf{Bool}}\;\textsf{App}`


# 2.6 Lean: Recursive Functions and Computation Equations
%%%
tag := "ch23-s6"
number := false
%%%

The shared module uses the namespace `Simple`. The object-language terms are data of type `Tm`. A variable is made by `Tm.var`, a lambda by `Tm.lam`, and a call by `Tm.app`. The host distinguishes `Bool`, the Lean type from which a literal takes its payload, from `Ty.bool`, a piece of the object language's type syntax. In `Tm.lit true`, only the payload is a Lean Boolean. Similarly `Ty.arr` builds a type tree, whereas Lean's arrow describes a host function type. The term constructors store an index or a body without requiring a typing derivation. This makes it possible to state, for the same syntax, that a term takes a step or that a term has no type.

A `def` gives a name to a value or function. To define a function by *pattern matching*, give equations with a constructor pattern to the left of `=>`. Here we count the lambdas that occur in a term. Each recursive call with a term argument uses an immediate child of the constructor matched by that equation.

```lean
namespace Simple
namespace FunctionsAndSubstitution

def lambdaCount : Tm → Nat
  | Tm.lit _ => 0
  | Tm.ite c t e =>
    lambdaCount c + lambdaCount t + lambdaCount e
  | Tm.var _ => 0
  | Tm.lam b => 1 + lambdaCount b
  | Tm.app f a => lambdaCount f + lambdaCount a

example : lambdaCount (Tm.app flipBit m) = 1 := by
  simp [lambdaCount, flipBit, m]
```

The wildcard `_` stands in for the data that an equation does not use. In the lambda equation the pattern names the body `b`, so it is available on the right of `=>`. The recursion is *structural*: each call descends to a smaller tree, so the definition computes on every finite input. Recurring on the whole term again, or on a fresh term built from the body, does not give Lean that argument for termination. The example exposes the trees hidden behind `flipBit` and `m` and follows the count on their children. It counts the lambda even though the execution rules would treat the operator as a single value.

A renaming has the host type `Nat → Nat`. You can use it as an input or return it as a result. The expression `fun i => i + 1` builds that function by naming its input and supplying an expression for its result; `Nat.succ` is already a function of the same type. Here `up` needs a renaming and returns a new one. Applying the result to zero or to a successor gives the following equations. The argument `i` in the second equation is any natural number, so the proof reads the equation for successors without knowing which number it is.

```lean
example (ρ : Nat → Nat) : up ρ 0 = 0 := rfl

example (ρ : Nat → Nat) (i : Nat) :
    up ρ (i + 1) = ρ i + 1 := rfl

example : (fun i : Nat => i + 1) = Nat.succ := by
  apply funext
  intro i
  rfl
```

The last proof uses function extensionality, `funext`, to reduce equality of functions to equality of their results at each input. If the functions match on the input, split into the same cases. Agreement at zero alone says nothing about the other indices. A tree built by `Tm.lam` is data. Lean's `fun` builds a function Lean can apply directly, while the constructors of `Tm` make terms for our execution rules.

In the shared definitions, `up` and `lift` are the two auxiliary functions defined by matching an index on zero and successor. They make no recursive call on that index. The tree functions `ren` and `sub` recurse structurally. Their definition has the same five branches as `lambdaCount`. The recursive argument is still the body in the lambda case, even though the renaming or substitution passed along has changed. Watch the variable branches: `ren` constructs a variable with the mapped index, whereas `sub` returns the term found at that index. In particular, `sub` does not recurse into a term it has just looked up. The following equations expose the interesting clauses of those definitions.

```lean
example (ρ : Nat → Nat) (b : Tm) :
    ren ρ (Tm.lam b) = Tm.lam (ren (up ρ) b) := rfl

example (σ : Nat → Tm) : lift σ 0 = Tm.var 0 := rfl

example (σ : Nat → Tm) (i : Nat) :
    lift σ (i + 1) = ren Nat.succ (σ i) := rfl

example (σ : Nat → Tm) (b : Tm) :
    sub σ (Tm.lam b) = Tm.lam (sub (lift σ) b) := rfl
```

The substitution that returns each variable unchanged is `Tm.var`. Lifting it still returns the variable at each position. To prove equality of the two substitutions, use `funext` and split the input into zero and successor.

```lean
example : lift Tm.var = Tm.var := by
  apply funext
  intro i
  cases i with
  | zero => rfl
  | succ i => rfl
```

At zero both sides return variable zero. At a successor, the lift looks up the preceding variable and shifts it forward by one.

Compare `simp [sub]` with plain `simp`. The bracket list requests the equations of `sub` for this invocation, so an application of `sub` to a lambda exposes a smaller substitution in the body. At a variable it exposes a lookup in a host function. Reducing that lookup may need equations of another definition, such as `lift` or `single`. In the next example the goal after unfolding is a computation on explicit constructors; the simplifier has all the equations it needs. With an unknown term in place of the body, its constructor is unknown, so there may be no applicable computation equation for that part of the goal.

```lean
example :
    inst (Tm.lam (Tm.var 1)) (Tm.var 0) =
      Tm.lam (Tm.var 1) := by
  simp [inst, sub, lift, single, ren]
```

Sometimes we want exactly one replacement in the proof. The tactic `rw [h]` uses the equality `h` in its written direction to rewrite the goal. The form `rw [← h]` uses the other direction. For instance, we will check a call whose argument has been presented under a different name. If `h` identifies that argument with `m`, rewriting the goal with `h` lets us use the step for `m`. Rewriting with a substitution equality changes the argument or target in a Lean proposition. It does not establish an object-language step between the two presentations. Choosing a direction that expands a term instead of exposing the desired premise can leave a larger goal.

When a computation equation is useful often, marking a theorem with `@[simp]` lets the simplifier use it by default where the theorem is in scope. The small lemma below is an example. Its left side starts with a syntax operation on an application; after rewriting, the operations are on the children. The default simplifier can use it even when the children are variables of type `Tm`. The library definitions also compute by reduction, so a proof that needs the full equations can always request them locally.

```lean
@[simp] theorem subApp (σ : Nat → Tm) (f a : Tm) :
    sub σ (Tm.app f a) = Tm.app (sub σ f) (sub σ a) := rfl
```

Keep rules that compute from the outside of a constructor or remove an operation such as substitution on a literal. Composition equations take more care. Orienting an equation first to combine nested substitutions and then allowing the inverse equation to expand the combined substitution invites the simplifier to return to the same expression. Even a single direction can expand a compact composite into large intermediate terms. Use such an equation explicitly with `rw` when the proof needs it. The point of the distinction is to give everyday simplification a predictable destination.

For typing, the context is a `List Ty`. The empty list is `[]`, and `A :: Γ` constructs a list with new head `A` and tail `Γ`. The list `[Ty.bool, Ty.arr Ty.bool Ty.bool]` grants a Boolean at index zero and an arrow at index one. It can appear directly in a typing judgment. The annotation `(e : T)` tells Lean to check `e` at the expected type `T`.

```lean
example :
    HasType [Ty.bool, Ty.arr Ty.bool Ty.bool]
      (Tm.var 1) (Ty.arr Ty.bool Ty.bool) :=
  HasType.var (Lookup.there Lookup.here)
```

`Lookup.there` adds a head in front of an existing lookup proof. Its conclusion increases the index by one. `HasType.var` then turns the completed lookup into a typing derivation. All five constructors of `HasType` work like this: `lit` needs no proof, `ite` takes three proofs, `var` takes the lookup, `lam` takes a proof in the extended context, and `app` takes the proofs for the two children. Keeping `HasType` an inductive proposition means a derivation is built by one of these rules. It can be examined from its last constructor or consumed by induction. Substitution is a function because for given input data there is a result tree, even on ill-scoped syntax. Typing is a relation because a proposed judgment can lack a derivation, and because two choices of input type can give different derivations for the same unannotated syntax.

We can spell out the typing tree of Section 2.5 using constructor names. The tactic `show P` presents the current goal as `P` when the two propositions agree by Lean's own computation. This lets us make the body of `flipBit` visible as part of the goal. It cannot replace a typing judgment by one with a different type on the strength of an object-language computation. After the `show` line, the three children of `HasType.ite` below are exactly the three branches of the displayed tree. The shared theorem `flipBit_typed` supplies the same proof in any context.

```lean
example : HasType [] flipBit (Ty.arr Ty.bool Ty.bool) := by
  show HasType []
    (Tm.lam (Tm.ite (Tm.var 0)
      (Tm.lit false) (Tm.lit true)))
    (Ty.arr Ty.bool Ty.bool)
  exact HasType.lam
    (HasType.ite (HasType.var Lookup.here)
      HasType.lit HasType.lit)

example : HasType [] (Tm.app flipBit m) Ty.bool :=
  HasType.app flipBit_typed m_typed
```

The same approach encodes execution. The constructors of `Step` correspond in order to the rules If-Cond, If-True, If-False, App-Fun, App-Arg and β. The constructors `Value.lit` and `Value.lam` provide their value premises. For the first arrow, expanding the input signal gives exactly the source expected by `Step.iteFalse`. For the second, the target of `Step.beta` computes to the conditional written below. There is no calculation of that conditional in the proof of the second arrow.

```lean
theorem flipInputFirst :
    Step (Tm.app flipBit m)
      (Tm.app flipBit (Tm.lit true)) :=
  Step.appArg Value.lam Step.iteFalse

example (a : Tm) (h : a = m) :
    Step (Tm.app flipBit a)
      (Tm.app flipBit (Tm.lit true)) := by
  rw [h]
  exact flipInputFirst

theorem flipInputBeta :
    Step (Tm.app flipBit (Tm.lit true))
      (Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true)) :=
  Step.beta Value.lit

theorem flipInputSelect :
    Step (Tm.ite (Tm.lit true) (Tm.lit false) (Tm.lit true))
      (Tm.lit false) :=
  Step.iteTrue
```

One way to package two adjacent steps is to exhibit their common intermediate term together with proofs for the two arrows. The proposition `∃ u, P u` asks for a witness `u` and a proof of `P u`. The proposition `P ∧ Q` asks for proofs of both conjuncts. In each case the pair notation `⟨_, _⟩` supplies the two fields in that order. Nested here, the outer pair chooses the intermediate term, and the inner pair supplies its incoming and outgoing step proofs. The witness has to work at both positions in the path: it is the target of one step and the source of the other. Choosing the final literal would ask for a different first step, which the derivation does not provide.

```lean
example :
    ∃ u, Step (Tm.app flipBit m) u ∧
      Step u
        (Tm.ite (Tm.lit true)
          (Tm.lit false) (Tm.lit true)) :=
  ⟨Tm.app flipBit (Tm.lit true),
    ⟨flipInputFirst, flipInputBeta⟩⟩
```

# 2.7 Weakening and Type-Preserving Substitution
%%%
tag := "ch23-s7"
number := false
%%%

Suppose we omit the successor renaming from Definition 2.1 and lift a substitution by keeping slot zero but returning the original replacement unchanged for slot $`i+1`. Call this faulty lift $`L`. For the open call in Section 2.3, put $`\sigma=\operatorname{single}(\#0)`. The variable one in the body is replaced by $`L(\sigma)(1)=\sigma(0)=\#0`. Thus the result is $`\lambda.\,\#0`, read $`\lambda y.\,y`. The surrounding input has disappeared and a constant function has become the identity. This is *capture*: an occurrence supplied from outside now refers to a binder in the receiving expression.

```lean
def unshiftedLift (σ : Nat → Tm) : Nat → Tm
  | 0 => Tm.var 0
  | i+1 => σ i

example :
    Tm.lam
      (sub (unshiftedLift (single (Tm.var 0))) (Tm.var 1)) =
      Tm.lam (Tm.var 0) := rfl
```

When the two inputs are both Boolean, these two functions can have the same type even though they behave differently. If the surrounding input is set to true and the inner input to false, instantiating the correct result returns true and instantiating the captured result returns false. Capture can also spoil typing itself. Choose the type $`S=\mathsf{Bool}\to\mathsf{Bool}` for the surrounding input, and type the inner parameter at $`\mathsf{Bool}`. In the inner context the variable one has type $`S` by There and Here, whereas variable zero has only type $`\mathsf{Bool}` by Here. Thus $`\lambda.\,\#1` can have type $`\mathsf{Bool}\to S` and the captured tree cannot have that type. The proof below must preserve the lookup of the surrounding input even under a binder that brings an unrelated type into scope.

Start with renaming. Say a renaming respects the contexts when every lookup of a type $`S` at position $`i` in $`\Gamma` gives a lookup of the same $`S` at $`\rho(i)` in $`\Delta`. If $`\Gamma\vdash t:A` and the renaming respects the contexts, then $`\Delta\vdash\operatorname{ren}\rho\,t:A`. To prove it, induct on the typing derivation, allowing the destination and map to vary. The variable case uses the assumed lookup. A literal remains a literal. If and App apply the induction hypotheses to each premise in the same destination, then reapply the last rule. For Lam, extend both contexts by its input type. A lookup at zero in the extended source succeeds at zero in the extended destination by Here; an old lookup goes to its old image followed by There. These are exactly the two equations of $`\operatorname{up}`. Apply the body hypothesis with that map and close by Lam.

In particular, $`\mathsf{succ}` respects $`\Gamma` and $`B::\Gamma`: a lookup proof advances one position by There. So from $`\Gamma\vdash t:A` we obtain $`B::\Gamma\vdash\operatorname{ren}\mathsf{succ}\,t:A`. This result is *weakening*. It extends the available assumptions without requiring that the program use the new one. With indices it changes the term, because the new slot becomes the nearest one. For example, the following proof uses the same original lookup as in a context of one Boolean. In the extended context it is still the Boolean, even though the nearest assumption is an arrow.

```lean
example :
    HasType [Ty.arr Ty.bool Ty.bool, Ty.bool]
      (ren Nat.succ (Tm.var 0)) Ty.bool :=
  HasType.weaken
    (HasType.var (Lookup.here : Lookup [Ty.bool] 0 Ty.bool))
```

*Theorem 2.3 (Simultaneous substitution preserves types).* If $`\Gamma\vdash t:A` and for each assumption $`x:S` of $`\Gamma` we have $`\Delta\vdash\sigma(x):S`, then $`\Delta\vdash t[\sigma]:A`. The position of $`x` in the source context specifies which entry of $`\sigma` to use. In Lean the premise about entries is `SubOK Δ σ Γ`. It demands a term typing from each successful source lookup. A substitution can therefore send two slots to the same term if that term has the required type for each slot, or send a source variable to a complex application. It need not be injective or preserve the amount of syntax.

*Case Var.* The final rule of the original derivation supplied a lookup of the variable at its original type. Substitute into the variable and the whole goal becomes the typing judgment for the replacement term. Apply the entry premise to the lookup. The resulting derivation may end in any rule, since a replacement term may take any syntactic form. Reusing the original Var rule at the destination would only work for renaming.

*Case Lit.* A literal is left unchanged, and Lit supplies its Boolean type in the destination. *Case If.* Apply the hypotheses for the condition and both branches with the same substitution and destination. The new condition is still Boolean. The two substituted branches keep the common type from the old derivation. Thus the same instance of If, with new terms, puts the pieces together. There is no test of which branch the substituted condition would select.

*Case Lam.* Write $`B` for the input type and $`C` for the body type. The body premise starts in $`B::\Gamma`. We want the new body in $`B::\Delta` under the substitution $`\operatorname{lift}(\sigma)`. A lookup at zero demands a replacement of type $`B` in $`B::\Delta`, supplied by $`\#0` and Here. For an older lookup use the entry premise in $`\Delta`, then weaken its result into $`B::\Delta`. That is precisely the successor renaming specified for an older slot. In particular, the proof of the older replacement's type follows its old free references past the new slot. The body hypothesis now yields type $`C` in the extended destination and Lam yields $`B\to C` after discharging the new assumption.

The induction hypothesis must quantify over the destination context and substitution. If it were specialized to $`\Delta` and $`\sigma`, it could not prove a judgment in $`B::\Delta` using a substitution on the extended source. In the shared Lean proof, the header is followed by `induction h generalizing Δ σ with`. In the lambda branch the new premise is `SubOK.lift hσ`, whose proof has exactly the Here and There cases just described. Here are the entry calculation and the assembly of the lambda case as separate instances of the shared results:

```lean
example (hσ : SubOK Δ σ Γ) :
    SubOK (B :: Δ) (lift σ) (B :: Γ) :=
  SubOK.lift hσ

example (ih : SubOK (B :: Δ) (lift σ) (B :: Γ) →
    HasType (B :: Δ) (sub (lift σ) b) C)
    (hσ : SubOK Δ σ Γ) :
    HasType Δ (sub σ (Tm.lam b)) (Ty.arr B C) :=
  HasType.lam (ih (SubOK.lift hσ))
```

*Case App.* The original premises gave the function an arrow and the argument its domain. The induction hypotheses preserve both types in the new context. Applying App gives the original codomain to the application of the new terms. The equality of domain types here needs no equation relating substituted types. In the simple language, the type syntax contains no variables to be substituted. This is what lets the proof reuse the arrow as it stands.

For β, let $`\Gamma\vdash a:B` and $`B::\Gamma\vdash b:C`. Use $`\operatorname{single}(a)` from the extended context back to $`\Gamma`. Its entry at zero is typed by the given argument derivation; for an old slot it returns the original variable in $`\Gamma`, typed by the original lookup. The theorem gives $`\Gamma\vdash\operatorname{inst}(b,a):C`. The argument typing premise need not establish a value. The β rule will supply its own value premise when we use this specialization to reason about a step. The Lean specialization is `HasType.inst` in the shared metatheory.

*Theorem 2.4 (Determinism).* The shared step relation `Simple.Step` is deterministic: if $`t\to_v u` and $`t\to_v w`, then $`u=w`. As in Theorem 1.3, induct on the first step derivation, allowing the target of the second step to vary. Their common source limits the possible last rules of the second derivation. Lemma 1.2 ruled out a step from a literal; looking at all six conclusion heads now also rules out a step from a lambda. Hence a value cannot take a step. For the three conditional cases, the proof of Section 1.6 still applies. Two If-Cond steps agree by the hypothesis for the condition. An overlap with a selection rule would require that a literal step, and the selection rules themselves address different literal conditions. Two copies of the same selection rule return the same branch.

*Case App-Fun.* If the other derivation also uses App-Fun, apply the induction hypothesis to the two steps of the operator and rebuild the application with the common result and unchanged argument. App-Arg on the other side would make the operator a value, contrary to its stepping in App-Fun. A β rule on the other side would make the operator a lambda and therefore a value, yielding the same contradiction.

*Case App-Arg.* Against App-Arg, apply the hypothesis to the argument steps; the common operator is retained on both sides. Against App-Fun, the operator would have to be both a value and able to step. Against β, the argument would have to be both a value and able to step. This last exclusion explains the β value premise as a way of separating two rules, in addition to its role in choosing an evaluation strategy.

*Case β.* A second β derivation uses the same body and argument, and both targets are the result of the same substitution function. App-Fun would step the lambda, and App-Arg would step the value passed to it. The rule set gives no such step. Thus there is at most one target. This conclusion does not assert that a target exists. In Lean the case comparison is in the chapter's companion module, where the paper statement has the following form.

```lean
example (h : Step t u) (k : Step t w) : u = w :=
  step_deterministic h k
```


# 2.8 Capture and Boundary Cases
%%%
tag := "ch23-s8"
number := false
%%%

A change of scope is visible even in the simplest open example. Before insertion, $`z` at the call site is $`\#0`. After insertion under $`y` it is $`\#1`; $`y` is the separate $`\#0`. To test the distinction with a closed calculation, give the inner parameter false and supply true for the surrounding input. We can perform the two instantiations directly on the body. The first removes the inner parameter and leaves a term in the surrounding scope.

```lean
example : inst (Tm.var 1) (Tm.lit false) = Tm.var 0 := rfl

example :
    inst (inst (Tm.var 1) (Tm.lit false)) (Tm.lit true) =
      Tm.lit true := rfl

example :
    inst (inst (Tm.var 0) (Tm.lit false)) (Tm.lit true) =
      Tm.lit false := rfl
```

These computations first remove the inner slot and then close the remaining scope. In the correct case the first substitution lowers the surrounding index from one to zero, and the second installs its value. In the captured case the first substitution already installs false and the second has no variable to replace. Doing the checks in this order expresses the same two inputs directly on the body.

The choice of type for the identity gives another boundary. For $`\lambda x.\,x` choose a Boolean assumption and look it up at zero. Lam gives $`\mathsf{Bool}\to\mathsf{Bool}`. Choose instead an arrow assumption, look that up, and Lam gives $`(\mathsf{Bool}\to\mathsf{Bool})\to(\mathsf{Bool}\to\mathsf{Bool})`. These are two derivations for the same syntax, in the same empty surrounding context. A unique type in the annotated simple calculus discussed by Pierce in §9.3 depends on fixing the domain of each abstraction in the syntax. There is no annotation here to choose between the two proofs. Chapter 8 will study type annotations as input to a checker.

```lean
example :
    HasType [] (Tm.lam (Tm.var 0))
      (Ty.arr Ty.bool Ty.bool) :=
  HasType.lam (HasType.var Lookup.here)

example : HasType [] (Tm.lam (Tm.var 0))
    (Ty.arr (Ty.arr Ty.bool Ty.bool)
      (Ty.arr Ty.bool Ty.bool)) :=
  HasType.lam (HasType.var Lookup.here)
```

For a term with no typing derivation, take $`\mathsf{true}\ \mathsf{false}`. Read a purported typing tree backward. App is the only possible last rule, so the first premise would assign an arrow to $`\mathsf{true}`. The only last rule for a literal is Lit, which concludes with $`\mathsf{Bool}`. The two type constructors are distinct. Lean eliminates the impossible premise when we inspect its proof:

```lean
example
    (h : HasType Γ
      (Tm.app (Tm.lit true) (Tm.lit false)) A) :
    False := by
  cases h with
  | app hf _ => cases hf

end FunctionsAndSubstitution
end Simple
```

The application also has no execution step. Its function and argument are literals and cannot step, and its function is not a lambda. The argument that rules out a typing derivation examines the last *typing* rule; the argument that rules out execution examines the candidate *step* rules. What relates these two judgments in general? We have seen that the substitution required by β can preserve the result type, and that execution has at most one next term. We have yet to show that stepping from a typed term always keeps its type, or that an arbitrary closed typed term can take a step whenever it is not a value. Those are the questions of Chapter 3.

There are further laws for combining substitutions, including associativity of composing the maps with substitution into each replacement. Proving the full collection requires tracking how composition commutes with lifting at each binder, and is beyond this chapter. Pierce's §6.2 gives further shifting and substitution calculations. For an alternative representation that keeps names for free variables and uses indices for bound ones, see Arthur Charguéraud's [“The Locally Nameless Representation,” §§2–3](https://www.chargueraud.org/research/2009/ln/main.pdf). These choices change the bookkeeping for scope. The question they all have to answer is which reference an inserted term keeps when it crosses a binder.

# 2.9 New Lean Constructs in This Chapter
%%%
tag := "ch23-s9"
number := false
%%%

Later chapters use these constructs without further explanation.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `def f : T → U | pat => …`
  * Defines a function by equations for constructor patterns. Structural recursion uses a smaller constructor field.
  * 2.6
*
  * `fun x => e`
  * Constructs a Lean function with argument `x` and result expression `e`.
  * 2.6
*
  * `simp [f]`
  * Simplifies with the usual rules and the equations of `f`.
  * 2.6
*
  * `rw [h]`, `rw [← h]`
  * Rewrites using an equality in the written or reverse direction.
  * 2.6
*
  * `funext`
  * Reduces equality of functions to equality of their results at every input.
  * 2.6
*
  * `show P`
  * Presents the goal as a proposition that computes to the same form.
  * 2.6
*
  * `(e : T)`
  * Checks an expression against the stated Lean type.
  * 2.6
*
  * `⟨u, h⟩` for `∃ u, P u`
  * Gives a witness and its proof.
  * 2.6
*
  * `⟨hp, hq⟩` for `P ∧ Q`
  * Gives a proof of each conjunct.
  * 2.6
*
  * `List`, `[]`, `A :: Γ`
  * Represents contexts as lists with the newest assumption at the head.
  * 2.6
:::

The exercise sheet, the homework sheet and their solutions are separate Lean files, offered in the panel below the chapter.
