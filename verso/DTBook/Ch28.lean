import VersoManual
import DTBook.Ch26
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch28
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Identity and Transport" =>
%%%
tag := "ch28"
file := "chapter-28"
number := false
%%%

# 7.1 One Mode, Two Names
%%%
tag := "ch28-s1"
number := false
%%%

Chapter 6 stores the mode beside a reader's reply so that the component that retrieves the packet knows how to consume it. What if that component has a second name for the mode and receives evidence that the two names stand for the same one? If conversion is how the rules recognise sameness by computation, identity evidence is a value a program can use when computation leaves two names apart. We will move the reply to the mode under its new name and build a packet with that name. For identity and transport, see the _Homotopy Type Theory_ book, [§1.12 “Identity types” and §2.3 “Type families are fibrations”](https://homotopytypetheory.org/book/).

The reader uses $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})` as its reply type. The tag of a packet tells its consumer which operation the reply permits. If we have a reply $`r:T(b)` and replace the tag by $`c`, the new second component is checked at $`T(c)`. A packet headed by $`c` but carrying a reply that is usable only in mode $`b` would undo the guarantee of the dependent pair. With tag $`\mathsf{false}` the consumer is entitled to apply the reply to $`\mathsf{true}`, and that application needs a function in the reply position.

Consider $`b` and $`c` as two variables of type $`\mathsf{Bool}`. Unfolding $`T` leaves a conditional at each name. The conditionals agree on their branches, but neither condition selects a branch, and a conversion by congruence would still need a conversion between the conditions. A new assumption saying that the modes are equal is useful precisely here. As with a reply, we want to be able to pass that assumption to a function, store it with other data, and specify in the function's type exactly which endpoints the evidence concerns. For this, we need a type for the evidence.

# 7.2 The Identity Type and Reflexivity
%%%
tag := "ch28-s2"
number := false
%%%

Read $`\mathrm{Id}_A(a,b)` as “the type of evidence that $`a` and $`b` are equal as elements of $`A`.” The subscript records the common type and the two arguments record the endpoints. When the type is clear, we will sometimes omit the subscript. Forming this type requires typing the endpoints. For example, the two literals give a type $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})` by formation alone. Formation has no premise that asks for an inhabitant. Thus we can state a proposed equality even when there is no evidence for it. On the other hand, a literal and a function cannot simply be put into an identity type together by labelling both endpoints $`\mathsf{Bool}`. That would leave the premise typing the function as a Boolean unproved.

The introduction rule gives $`\mathsf{refl}\ a`, read “reflexivity at $`a`.” Both endpoints of its type come from the same premise. For an open mode $`b:\mathsf{Bool}` we get $`\mathsf{refl}\ b:\mathrm{Id}_{\mathsf{Bool}}(b,b)` without having to decide the value of $`b`. This works just as well for a closed mode. If one endpoint is written in a different form and is convertible to $`b`, we can first introduce reflexivity and then convert the resulting identity type. The conversion uses congruence on the identity type's arguments, and the ordinary conversion rule still requires that its destination type be well formed.

*Definition 7.1 (Identity and reflexivity).* If $`A:\mathsf{U}_i` and $`a,b:A`, then $`\mathrm{Id}_A(a,b):\mathsf{U}_i`. If $`a:A`, then $`\mathsf{refl}\ a:\mathrm{Id}_A(a,a)`. In a well-formed context $`\Gamma` the typing rules are

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i \qquad \Gamma\vdash a:A \qquad \Gamma\vdash b:A}{\Gamma\vdash \mathrm{Id}_A(a,b):\mathsf{U}_i}\ \textsf{Id-Form}`

$$`\dfrac{\Gamma\vdash a:A}{\Gamma\vdash\mathsf{refl}\ a:\mathrm{Id}_A(a,a)}\ \textsf{Id-Refl}`

Id-Form takes its universe from the common type. Identity over Booleans lies in $`\mathsf{U}_0`, while identity over $`\mathsf{U}_0` itself lies in $`\mathsf{U}_1`. The argument’s typing premise supplies the unannotated common type.

In the context $`b,c:\mathsf{Bool},h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`, the variable rule gives $`h` its type, as it would for any other variable. So far there is nothing that lets the program use the contents of this assumption. In particular $`h` adds no conversion equation for the variables $`b` and $`c`. If we want to make the new packet without assuming $`T(b)\equiv T(c)`, we have to put an operation that uses $`h` into the program.

# 7.3 Transport and Its Computation
%%%
tag := "ch28-s3"
number := false
%%%

Suppose $`P(x)` is the type promised at $`x`. To *transport* a reply is to keep the promise at $`b` using a value for the promise at $`a` and evidence that $`a` equals $`b`. We write $`\mathsf{transport}[P]\ h\ r`, with source $`a` and destination $`b` read from the type of $`h` in that order. In the reader example $`P(x)=T(x)`. A transport term stores the family, the evidence and the reply. Only the family has a new bound variable, $`x`, which stands for a place where we will substitute one of the endpoints. The evidence and the reply are both terms of the original context.

First try the input line $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`. The conditional equation of Definition 4.2 gives $`m\equiv\mathsf{true}`, so the two identity types in the following derivation are convertible by congruence in the first endpoint. Both $`m` and $`\mathsf{true}` have type $`\mathsf{Bool}`, hence Id-Form supplies the destination type at $`\mathsf{U}_0`. Write $`h_m` for the resulting evidence.

$$`\dfrac{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\quad \mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\equiv\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})\quad\vdash\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true}):\mathsf{U}_0}{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})}\ \textsf{Conv}`

Theorem 5.3 gives $`\mathsf{read}\ m:T(m)`. The family $`T` expects a Boolean and computes a type in $`\mathsf{U}_0`, so the two instances for transport are $`T(m)` and $`T(\mathsf{true})`. Transport gives a term of the latter type. The computation erases the transport we just inserted.

$$`\mathsf{transport}[T]\ h_m\ (\mathsf{read}\ m)
  \ \equiv\ \mathsf{transport}[T]\ (\mathsf{refl}\ \mathsf{true})\ (\mathsf{read}\ m)
  \ \equiv\ \mathsf{read}\ m.`

Expanding $`h_m` reveals reflexivity, so the transport returns the original reply expression, which eventually yields $`\mathsf{true}`. Conversion let us type the evidence with endpoints $`m` and $`\mathsf{true}`. The program then used that evidence to produce a reply at the destination type.

*Definition 7.2 (Transport).* If $`\Gamma,x{:}A\vdash P:\mathsf{U}_j`, $`h:\mathrm{Id}_A(a,b)` and $`r:P(a)`, then $`\mathsf{transport}[P]\ h\ r:P(b)`. Its computation is $`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r`. The primitive elimination rule is transport along a family.

$$`\dfrac{\Gamma,x{:}A\vdash P:\mathsf{U}_j \qquad
        \Gamma\vdash h:\mathrm{Id}_A(a,b) \qquad \Gamma\vdash r:P[a/x]}
       {\Gamma\vdash\mathsf{transport}[P]\ h\ r:P[b/x]}\ \textsf{Transport}`

$$`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r
      \qquad\textsf{Transport-Refl (conversion)}`

Read the typing rule from left to right. (1) The body of a family is a type when we allow a new variable $`x:A`. (2) We have evidence that two particular elements $`a` and $`b` of $`A` are equal. (3) We have a term at the instance obtained by putting $`a` in the hole for $`x`. The result fits the instance with $`b` in the same hole. One way to use the rule backwards is to start from the destination $`P[b/x]` and mark the occurrences of $`b` that should change. The family abstracts those occurrences. A separate occurrence of $`b` left free in the family will stay at $`b` in both instances. The rule therefore tells us where to use the evidence as well as what the evidence must say.

Both substitutions are capture-avoiding. For instance, a family that places $`x` in the result type of a product needs the same lifting under the product binder that Chapter 5 used for application. We can apply Lemma 5.4 to the family derivation, with the other variables kept and $`x` replaced by a well-typed argument. With $`a` this explains why $`P[a/x]` is a type, and with $`b` it explains why $`P[b/x]` is a type. The universe in each case is $`\mathsf{U}_j`. The universe in which $`A` lives does not restrict $`j`. As with the motive of the eliminator in Chapter 5, the family tells the rule which universe is involved.

Transport has one computation equation, Transport-Refl, even for a constant family. In conversion it can be used under other constructors and before the reply is a value. Call-by-value execution, written $`\to_v`, has separate rules. Write $`\operatorname{Val}(t)` for “$`t` is a value.” The evidence term $`\mathsf{refl}\ a` is a value if $`a` is a value, and it steps inside its argument when that argument can step. Transport evaluates the evidence first and then the reply.

$$`\dfrac{a\to_v a'}{\mathsf{refl}\ a\to_v\mathsf{refl}\ a'}\ \textsf{Refl-Arg}
\qquad
\dfrac{\operatorname{Val}(a)}{\operatorname{Val}(\mathsf{refl}\ a)}\ \textsf{Refl-Val}`

$$`\dfrac{h\to_v h'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h'\ r}\ \textsf{Transport-Proof}`

$$`\dfrac{\operatorname{Val}(h)\qquad r\to_v r'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h\ r'}\ \textsf{Transport-Arg}`

$$`\dfrac{\operatorname{Val}(a)\qquad\operatorname{Val}(r)}{\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\to_v r}\ \textsf{Transport-Refl (execution)}`

An identity type itself is a value in this semantics, as are the other type formers. The machine has no step inside the family of a transport. Conversion, by contrast, has congruence for identity types, for the argument of reflexivity, and for all three components of transport. For example, in conversion we may change just the source endpoint of an identity type using congruence, as we did for $`h_m`, even though an execution of the identity type would take no step. In the example with $`\mathsf{read}\ m` the evidence is already a value. Actual execution therefore lifts App-Arg for the step in $`m`, then the reader's β step and the choice of the true branch, through Transport-Arg. It finally takes Transport-Refl on the reply $`\mathsf{true}`. The displayed conversion could erase the transport immediately because it has no value premise.

# 7.4 Moving a Reply: A Derivation by Hand
%%%
tag := "ch28-s4"
number := false
%%%

*Theorem 7.3 (Moving a reply).* In the context $`b,c:\mathsf{Bool},\ h:\mathrm{Id}_{\mathsf{Bool}}(b,c),\ r:T(b)`, we have $`\langle c,\mathsf{transport}[T]\ h\ r\rangle:\mathsf{Packet}`.

Let $`\Gamma` abbreviate that context, in old-to-new order. Start at the root, where the requested type is $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`, the running example of Chapter 6. Formation by Definition 6.1 in $`\mathsf{U}_0` uses $`\mathsf{Bool}:\mathsf{U}_0` and $`\Gamma,b:\mathsf{Bool}\vdash T(b):\mathsf{U}_0`. For the second premise, the conditional for $`T(b)` has a Boolean test and both branches lie in $`\mathsf{U}_0`. The universe level of the pair type is therefore $`\max(0,0)=0`. Here the bound $`b` in the family shadows the source mode. The formation uses neither the reply nor the evidence.

At the introduction rule of Definition 6.1, the new tag has the required type $`\mathsf{Bool}` by the variable rule. The second premise for the components asks for $`T(c)`, since the first component is $`c`. To obtain that premise, the three branches of Transport end in the family derivation we just used, the assumption for $`h` and the assumption for $`r`. In particular the substitution in the third branch uses $`b`, even though the pair constructor needs the result of substituting $`c`. Putting $`r` directly in that slot would require $`T(b)\equiv T(c)`, which conversion does not give for distinct open modes (Section 7.1).

$$`\dfrac{\Gamma\vdash\mathsf{Packet}:\mathsf{U}_0\qquad\Gamma\vdash c:\mathsf{Bool}\qquad
   \dfrac{\Gamma,x{:}\mathsf{Bool}\vdash T(x):\mathsf{U}_0\quad
          \Gamma\vdash h:\mathrm{Id}_{\mathsf{Bool}}(b,c)\quad\Gamma\vdash r:T(b)}
         {\Gamma\vdash\mathsf{transport}[T]\ h\ r:T(c)}\ \textsf{Transport}}
 {\Gamma\vdash\langle c,\mathsf{transport}[T]\ h\ r\rangle:\mathsf{Packet}}\ \Sigma\textsf{-Intro}`

There are two useful ways to follow the result. For $`c=b` and $`h=\mathsf{refl}\ b`, the second component is convertible to $`r` by Transport-Refl and the first component stays the same. Pair congruence with reflexive conversion on the first component yields $`\langle b,\mathsf{transport}[T]\ (\mathsf{refl}\ b)\ r\rangle\equiv\langle b,r\rangle`. This proves the conversion even for the variable $`b`. For distinct open variables and evidence given by an assumption, the derivation ends at Transport. The evidence has no visible reflexivity constructor, so we have a term at the promised type even though this computation equation cannot be used to simplify it.

To see why the two endpoints in Id-Refl must come from one occurrence of $`a`, add a rule to the typing judgment. From $`a:A` and $`b:A` let the new rule conclude $`\mathsf{refl}\ a:\mathrm{Id}_A(a,b)`. Keep all the original typing rules and all the old execution rules. The new rule is conceivable if one mistakes the formation premises for introduction premises. Formation only checks that the two endpoints have the common type.

*Case of the added rule.* Choose the source $`\mathsf{true}` and the destination $`\mathsf{false}`. The two literal premises hold, so the added rule gives *the term* $`\mathsf{refl}\ \mathsf{true}` the new type $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`. Separately the source reply $`\mathsf{true}` fits $`T(\mathsf{true})` by conversion of its type from $`\mathsf{Bool}`. Apply Transport to those premises. The result has type $`T(\mathsf{false})`, convertible to $`\mathsf{Bool}\to\mathsf{Bool}`. Now Π-Elim places the result in function position, with argument $`\mathsf{true}` and result type $`\mathsf{Bool}`.

*Case of execution.* Both the evidence and the reply are values, so Transport-Refl fires in the function position of the application. The very same reply $`\mathsf{true}` now stands in function position.

$$`(\mathsf{transport}[T]\ (\mathsf{refl}\ \mathsf{true})\ \mathsf{true})\ \mathsf{true}
    \ \to_v\ \mathsf{true}\ \mathsf{true}.`

*Case of the final application.* App-Fun needs a step out of the function, a literal that cannot step. App-Arg needs a step out of the argument, also a literal. The β rule needs a lambda in function position. These are all the rules that could step an application, and there is no value rule for an application. Thus the extended typing judgment accepts a closed program that takes a step to a stuck term. In a packet, the same mistake would allow an immediate reply to be packed under the query tag. The failure here needs only one elimination of the bogus evidence, with both branches of the family supplied by the existing reader example.

The companion file defines `Dep.BadRefl.HasBadRefl`, the extended judgment, and proves that it includes every old derivation. The proof follows the constructors of `Has`. For a variable or literal it uses the unchanged rule. At a rule with subderivations it first moves the subderivations to the extended judgment and reapplies the rule, keeping any conversion premise. At reflexivity it can still use the original introduction rule. The new rule is needed only to give the false endpoints to the counterexample. The companion's inversion proof of stuckness concerns `Step` and `Value` from the original language, since neither was changed by the new typing rule.

# 7.5 The Lean Encoding and Lean's Eq
%%%
tag := "ch28-s5"
number := false
%%%

The notation of Sections 7.2 and 7.3 separates the type of evidence, the evidence itself, and the term that uses it. The shared syntax gives those three positions different constructors, `.id A a b`, `.refl a`, and `.transport P h r`. The proof in Lean concerns trees of type `Dep.E`. For instance, an expression `.refl a` is a tree even when `a` has no derivable type. The typing constructor `Has.refl` needs a derivation for `a` and is what witnesses the well-typed use of that tree. Here are the three rules as applications of the corresponding constructors.

```lean
namespace Dep

example (hA : Has Γ A (.univ i))
    (ha : Has Γ a A) (hb : Has Γ b A) :
    Has Γ (.id A a b) (.univ i) :=
  .id hA ha hb

example (ha : Has Γ a A) : Has Γ (.refl a) (.id A a a) :=
  .refl ha

example (family : Has (A :: Γ) P (.univ j))
    (hh : Has Γ h (.id A a b)) (hr : Has Γ r (inst P a)) :
    Has Γ (.transport P h r) (inst P b) :=
  .transport family hh hr
```

Only the family judgment uses `A :: Γ`. The two instances use the substitution function `inst` of Chapter 5. Lean computes `inst (T (.var 0)) b` to `T b`, substituting `b` into the condition and leaving both closed branches alone. This lets us give the reply premise as `Has Γ r (T b)`.

Conversion uses `Conv.transportRefl`. In execution, `Step.transportProof` steps the evidence, `Step.transportArg` steps the reply, and `Step.transportRefl` returns the reply. `Step.reflArg` and `Value.refl` step and finish a reflexivity term. The conversion and execution constructors prove different judgments even when they apply to the same tree.

```lean
example : Conv (.transport P (.refl a) r) r :=
  .transportRefl

example (ha : Value a) (hr : Value r) :
    Step (.transport P (.refl a) r) r :=
  .transportRefl ha hr
```

We chose transport as the primitive eliminator because each reply type is indexed by the mode alone. With the destination fixed, the result type makes the same promise for every piece of evidence that connects the source to that destination. An eliminator whose result type could also mention the evidence term itself would express more, as Section 7.8 describes. Here the three premises record exactly the information we used in the hand derivation.

The term of Theorem 7.3 is `moveReply c h r`. The source mode is read from the evidence type in its typing premises. The family binds its own `#0`. The tag, evidence and reply keep their indices in the surrounding context.

```lean
def moveReply (c h r : E) : E :=
  .pair c (.transport (T (.var 0)) h r)

theorem moveReply_typed (hc : Has Γ c .bool)
    (hh : Has Γ h (.id .bool b c)) (hr : Has Γ r (T b)) :
    Has Γ (moveReply c h r) Packet := by
  have family : Has (.bool :: Γ) (T (.var 0)) (.univ 0) :=
    T_typed (.var .here)
  have moved : Has Γ (.transport (T (.var 0)) h r) (T c) :=
    .transport family hh hr
  exact .pair Packet_typed hc moved

example : Conv (moveReply b (.refl b) r) (.pair b r) :=
  .pair .refl .transportRefl
```

The general statement uses derivations for the tag, evidence and reply instead of tying the code to four particular variable positions. To read it in the exact context of the theorem, list declarations from newest to oldest. The stored type of the reply is `T (.var 2)`, since before adding the reply the mode $`b` sits past the evidence and the other mode. The stored type of the evidence is `.id .bool (.var 1) (.var 0)`, since before adding it there are only two modes. Each lookup raises the stored type as it crosses entries. Thus after all four declarations `c` has index 2, `h` has index 1 with endpoints at indices 3 and 2, and `r` has index 0 with type `T (.var 3)`.

```lean
example :
    Has [T (.var 2), .id .bool (.var 1) (.var 0),
      .bool, .bool]
      (moveReply (.var 2) (.var 1) (.var 0)) Packet :=
  moveReply_typed (.var (.there (.there .here)))
    (.var (.there .here)) (.var .here)
```

To reconnect the open theorem to the closed calculation, instantiate it at the tag `.lit true` with `.refl (.lit true)` typed from `m` to `.lit true`. The first premise of `Has.conv` in the following proof comes from reflexivity, the second from identity congruence with `m_conv` used backwards, and the third from Id-Form. The reply has the type given by `readerAt`, which is Theorem 5.3.

```lean -keep
example :
    Has [] (moveReply (.lit true) (.refl (.lit true))
      (.app read m)) Packet := by
  have hm : Has [] (.refl (.lit true))
      (.id .bool m (.lit true)) :=
    .conv (.refl .lit) (.id .refl (.symm m_conv) .refl)
      (.id .bool m_typed .lit)
  exact moveReply_typed .lit hm (readerAt m_typed)

example :
    Steps (.transport (T (.var 0)) (.refl (.lit true))
      (.app read m)) (.lit true) :=
  .head
    (.transportArg (.refl .lit) (.appArg .lam .iteFalse))
    (.head (.transportArg (.refl .lit) (.beta .lit))
      (.head (.transportArg (.refl .lit) .elimTrue)
        (.head (.transportRefl .lit .lit) .refl)))
```

The four execution steps are App-Arg inside the call, β, Case-True and Transport-Refl. Typing uses `readerAt m_typed` on the unevaluated call.

The bad judgment of Section 7.4 gives a direct comparison. The code uses `ofHas` on the family, source reply, and destination arrow type. Thus those premises still come from valid derivations, and only the evidence needs the extra rule. The calculation underneath uses the shared `Step`.

```lean
namespace BadRefl

example :
    HasBadRefl []
      (.app (.transport (T (.var 0)) (.refl (.lit true))
        (.lit true)) (.lit true)) .bool := by
  have hh : HasBadRefl [] (.refl (.lit true))
      (.id .bool (.lit true) (.lit false)) :=
    .reflDifferent .lit .lit
  have hr : Has [] (.lit true) (T (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have hf : HasBadRefl [] (.transport (T (.var 0))
      (.refl (.lit true)) (.lit true)) (arr .bool .bool) :=
    .conv (.transport (ofHas (T_typed (.var .here)))
      hh (ofHas hr)) T_false (ofHas arr_bool_typed)
  exact .app (B := .bool) hf .lit

example :
    Step (.app (.transport (T (.var 0)) (.refl (.lit true))
      (.lit true)) (.lit true))
      (.app (.lit true) (.lit true)) :=
  .appFun (.transportRefl .lit .lit)

end BadRefl
end Dep
```

Lean has its own equality type. For Lean terms `a b : α`, `Eq a b`, also written `a = b`, is a proposition. The constructor `Eq.refl a` proves `a = a`. The term `rfl` asks Lean to supply reflexivity at the endpoints of an expected equation, and Lean can check the constructor's type against that equation using definitional equality. This use of `rfl` is the one that closed the computation goals of earlier chapters. For a goal `b = c` with distinct variables, an assumption `h : b = c` supplies the proof explicitly. Its presence alone gives Lean no computation equation identifying the variables.

Here is the transport theorem with Lean's equality. It moves a proof of a predicate `P a`. The next three definitions admit a family of types in any sort, so they can move data as well. In `cases h` the only case is `Eq.refl`, where the destination becomes the source and `pa` has precisely the new goal type. Lean derives this case analysis from the eliminator of `Eq`.

```lean
namespace LeanSide

theorem transport {α : Type} (P : α → Prop) {a b : α}
    (h : a = b) (pa : P a) : P b := by
  cases h
  exact pa

def transportByTerm {α : Sort u} (P : α → Sort v) {a b : α}
    (h : a = b) (r : P a) : P b :=
  h ▸ r

def transportByRec {α : Sort u} (P : α → Sort v) {a b : α}
    (h : a = b) (r : P a) : P b :=
  Eq.rec (motive := fun x _ => P x) r h

def transportByCast {α : Sort u} (P : α → Sort v) {a b : α}
    (h : a = b) (r : P a) : P b := by
  have e : P a = P b := by rw [h]
  exact cast e r
```

In `h ▸ r`, Lean uses the expected type and the type of `r` to infer the family along which to substitute. If inference chooses an unintended occurrence or fails to find the family, the explicit motive of `Eq.rec` gives us control. With the source fixed at `a`, its motive takes the other endpoint `x` and evidence of `a = x`. We use `fun x _ => P x` because this transport needs only the endpoint. The base value `r` is at the motive's reflexive instance, and the result at `h` has type `P b`. In the third definition `cast` takes an equality of the two *types*, `P a = P b`. The equality of indices `a = b` is what we used to prove it. Passing the latter equality to `cast` directly would leave the source type of `r` unrelated to the cast.

The tactic `rw` uses the same operation when it changes a goal. Start at `P b` and rewrite backwards with `rw [← h]`. This asks us for `P a`. When we supply `r`, the proof term still needs to inhabit the original goal `P b`. The tactic builds the transport back to that goal. Thus the arrow in the tactic describes how the *goal changes*, while the value we supply moves in the opposite direction. `simp` can do the same rewriting. The definition with an explicit `Eq.mpr` below isolates the cast back to the original goal. In a term left by simplification, read `Eq.mpr e r` by looking first at the two sides of `e`. If `e : P b = P a`, then `r : P a` goes from the right-hand type to the left-hand type. A displayed term may have additional congruence or transitivity proofs inside `e`.

```lean
example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b := by
  rw [← h]
  exact r

example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b := by
  simp only [← h]
  exact r

example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b :=
  Eq.mpr (show P b = P a by rw [h]) r
```

When equality has a local variable at an endpoint, `subst` can replace the variable throughout the goal and dependent assumptions. Here `subst b` uses `h : a = b`. It leaves the reply's type and the goal at the same instance of `P`. This tactic needs an eligible variable endpoint, so an equality with applications at both endpoints, such as `h : f a = f b`, cannot be used to substitute away `a` or `b`. We could use `rw` on the matching application or take the motive explicitly. The other endpoint also has to make sense without the variable being removed. An equation such as `b = f b` is no replacement definition of `b`.

```lean
example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P a) : P b := by
  subst b
  exact r

example {α : Type} (P : α → Type) (f : α → α) {a b : α}
    (h : f a = f b) (r : P (f a)) : P (f b) :=
  transportByTerm P h r
```

Use `Eq.symm h` to reverse Lean equality evidence and `Eq.trans h k` to compose it. Composition takes `h : a = b` and `k : b = c` in that order and yields `a = c`. If the second equality points from `c` to `b`, reverse it first. In the homework we derive object analogues by choosing families of identity types.

```lean
example {α : Type} (P : α → Type) {a b : α}
    (h : a = b) (r : P b) : P a :=
  transportByTerm P (Eq.symm h) r

example {α : Type} (P : α → Type) {a b c : α}
    (h : a = b) (k : b = c) (r : P a) : P c :=
  transportByTerm P (Eq.trans h k) r

end LeanSide
```

For the direct Lean reader of Chapter 5, take `P` to be `LeanSide.T`. The following example transports the reply, then forms Lean's dependent pair. The construction corresponds to `moveReply`, but Lean now enforces the dependency itself.

```lean -keep
example (b c : Bool) (h : b = c) (r : LeanSide.T b) :
    (c : Bool) × LeanSide.T c :=
  ⟨c, LeanSide.transportByTerm LeanSide.T h r⟩
```

# 7.6 Four Kinds of Sameness
%%%
tag := "ch28-s6"
number := false
%%%

Section 4.8 distinguished Lean's computation, Lean's equality of syntax trees, and object conversion. Now add evidence inside an object program and ask who checks each kind of sameness.

:::table +header
*
  * Sameness
  * Example
  * Who checks it
*
  * Lean definitional equality
  * `LeanSide.read true` computes to `true`, so `rfl` proves `LeanSide.read true = true`.
  * Lean compares the endpoints by computation while checking the reflexivity proof.
*
  * Lean equality of object trees
  * `Dep.inst (Dep.T (.var 0)) q = Dep.T q` holds, while `Dep.m = .lit true` is false.
  * Lean checks each proposition or proof about trees of type `Dep.E`. Both equations express `Eq`, although only the first has a proof by `rfl`.
*
  * Object conversion
  * $`m\equiv\mathsf{true}`
  * The object conversion rules establish the relation. In the encoding Lean checks a proof of `Dep.Conv`.
*
  * Object identity evidence
  * $`\mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})`
  * The object typing rules check the evidence as a term. In the encoding Lean checks a `Dep.Has` derivation for it.
:::

Use the input line to compare equality of trees with object conversion. Lean can unfold `Dep.m` to an `E.ite` tree with three children. There is no computation rule for a Lean inductive constructor, so unfolding leaves the conditional and the `E.lit` tree distinct. The equation of the two trees would identify different constructors, so it is false as Lean equality. In contrast, the object conversion constructor `.iteFalse` relates exactly these two trees. It encodes a rule of the language, whose existence imposes no equality between the trees that the rule relates.

```lean
example (q : Dep.E) :
    Dep.inst (Dep.T (.var 0)) q = Dep.T q :=
  rfl

example : ¬ Dep.m = .lit true := by
  intro h
  nomatch h

example : Dep.Conv Dep.m (.lit true) :=
  .iteFalse

example :
    Dep.Has [] (.refl (.lit true))
      (.id .bool Dep.m (.lit true)) :=
  .conv (.refl .lit) (.id .refl (.symm Dep.m_conv) .refl)
    (.id .bool Dep.m_typed .lit)
```

In the last example the evidence is the tree `.refl (.lit true)`. The proof that types it is a Lean term built with `Has.conv`. That proof takes a conversion derivation for the two identity *types*, built from `Dep.m_conv` using congruence and symmetry. None of those auxiliary proofs becomes a child of the reflexivity tree. If the program later executes a transport, it will see just that tree or other object evidence, according to what the program received. With variable evidence $`h`, the `Has` derivation can even end in the variable rule. That is enough to run the typing proof for the packet, because Transport asks for typed evidence, whatever its origin.

# 7.7 Boundary Cases
%%%
tag := "ch28-s7"
number := false
%%%

Part 2 has followed a single reply from construction to use. Theorem 5.3 lets us call $`\mathsf{read}\ q` and obtain a result of type $`T(q)`. Theorem 6.3 types $`\mathsf{consume}` as a function from $`\mathsf{Packet}` to $`\mathsf{Bool}`, using the stored tag to select how it handles the reply. Theorem 7.3 types a packet whose tag is supplied under a different name together with identity evidence. In each case we had to decide which rule to use, give the family at the right binder, and supply every conversion. Even in Lean, building one example derivation tells us very little about how to find the next one. Part 3 makes those decisions into a program. For a transport the program has to find the endpoints from the evidence's type before checking the reply against the source instance and returning the destination instance.

*Evidence from a variable.* Keep $`b,c:\mathsf{Bool}` open and assume $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`. The variable $`h` is neutral. It stands for a term to be supplied later and gives the evaluator no step now. With $`r:T(b)`, $`\mathsf{transport}[T]\ h\ r` is well typed. None of the three transport execution rules applies. There is no step out of $`h`, it does not meet the value premise for moving on to the reply, and it has no reflexivity constructor for the final rule. This example is open, so it gives no contradiction to a progress theorem for closed terms. Substituting actual terms for the variables can change which rule applies. Even if both endpoints are the same variable and $`h:\mathrm{Id}_{\mathsf{Bool}}(b,b)`, the computation equation still needs reflexivity in the evidence position. In this language it does not fire solely because the endpoints coincide.

*Two moves.* With $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)` and $`k:\mathrm{Id}_{\mathsf{Bool}}(c,d)`, the term that puts the reply at $`d` is $`\mathsf{transport}[T]\ k\ (\mathsf{transport}[T]\ h\ r)`. Read this from the inside out for typing. The inner move produces $`T(c)`, which is the source instance required by the outer move. Starting with $`k` instead would require a reply already at $`T(c)`. When both pieces of evidence are $`\mathsf{refl}\ b`, apply the conversion equation to the outer move, then to the inner one, which leaves $`r`. Execution has a different order. After the outer evidence is a value, the inner move must finish before the outer move can return. A neutral outer proof would prevent either move from executing, even when the inner move already has reflexive evidence.

*The two literals.* We can form $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`, and the genuine reflexivity rule does not introduce an inhabitant with those two endpoints. The rules of this book do not prove its emptiness as a statement inside the language. An empty type for stating that negation is absent. Nor have we proved a metatheorem saying that no closed term inhabits it. The failure of one introduction rule to produce such evidence is only a fact about that rule. A metatheorem needs an argument about *all* closed derivations, including applications, conversions and transports. Lean can distinguish its own two Boolean constructors by equality elimination, but that is a fact about Lean's Booleans and its equality elimination, and provides no such metatheorem for the object calculus.

# 7.8 Further Reading: Path Induction
%%%
tag := "ch28-s8"
number := false
%%%

The full identity eliminator, often called $`J`, permits a result type that also depends on the evidence of identity. Fix a source $`a:A` and consider a family $`C(x,p)` with $`x:A` and $`p:\mathrm{Id}_A(a,x)`. The based form of path induction says that to construct a term of $`C(b,h)` for each $`b:A` and $`h:\mathrm{Id}_A(a,b)`, it suffices to give a term $`s:C(a,\mathsf{refl}\ a)`. The resulting elimination term computes to $`s` in the reflexive case. The name *path induction* comes from the reading of $`h` as a path with a specified start and end. Based path induction fixes the source and varies the endpoint together with the path. With both endpoints fixed, the reflexive case would be well typed only if the endpoints coincide.

To recover transport from that eliminator take $`C(x,p)=P(x)`, independent of $`p`. Then the base case is exactly $`r:P(a)`, and the general conclusion gives $`P(b)`. The motive in the object rule deliberately has only the argument $`x`. A motive such as $`C(x,p)=\mathrm{Id}_{\mathrm{Id}_A(a,x)}(p,p)` illustrates the additional places that a general motive can refer to. The endpoints of the outer identity type are evidence terms. This particular conclusion also has a direct proof by reflexivity, so the example illustrates the shape of a motive without asserting any separation theorem between formulations.

Lean's `Eq` is in `Prop`, where Lean treats any two proofs of the same proposition as definitionally equal. Our object calculus instead represents identity evidence as an object term and does not import Lean's proof irrelevance as an object conversion rule. Whether every two inhabitants of one identity type are themselves propositionally equal is the assertion known as uniqueness of identity proofs, or UIP. The reply theorem uses neither proof irrelevance nor UIP. In particular the computation for reflexivity at a fixed endpoint is a statement about a particular term, not a rule that compares arbitrary inhabitants of its type. For the two forms of path induction and the derivation of transport, read [§1.12 and Lemma 2.3.1 of the _Homotopy Type Theory_ book](https://homotopytypetheory.org/book/). For UIP and its relationship to the structure of identity types, see [§9.1.6 “Uniqueness of identity proofs” in Mimram’s _Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=438).

# 7.9 New Lean Constructs in This Chapter
%%%
tag := "ch28-s9"
number := false
%%%

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `Eq a b`, `a = b`, `Eq.refl a` and `rfl`
  * Lean's equality proposition and its reflexivity proof. Lean can use definitional equality to check that proof against the goal.
  * 7.5–7.6
*
  * `h ▸ r` and `Eq.rec`
  * Transport along Lean equality, with the motive made explicit in a call to the recursor.
  * 7.5
*
  * `cast e r`, `Eq.mpr e r`
  * Move a term along an equality of types, forwards for `cast` and backwards for `Eq.mpr`.
  * 7.5
*
  * `rw [h]` and `rw [← h]`
  * Rewrite with an equality. The proof of the resulting goal is transported back to the original goal.
  * 7.5
*
  * `subst b`
  * Replace an eligible variable endpoint using an equality in the local context.
  * 7.5
*
  * `Eq.symm h` and `Eq.trans h k`
  * Reverse an equality or compose two equalities with a shared middle endpoint.
  * 7.5
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.
