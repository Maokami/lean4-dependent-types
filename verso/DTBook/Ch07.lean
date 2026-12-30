import VersoManual
import DTBook.Disclosure
import DTBook.Ch05
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch07
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Identity and Transport" =>
%%%
tag := "ch07"
file := "chapter-07"
number := false
%%%

:::chapterGuide
*In this chapter.* Define the identity type, reflexivity, and transport, distinguish four kinds of sameness, and see why transport computes along reflexivity.

*Prerequisites.* Chapters 4–6 (conversion, dependent functions, and dependent pairs).

*Next.* Chapter 8 turns the declarative rules of Part 2 into a bidirectional type checker.
:::

*Lean 4* · [DTBook.Lang.Dep](lean/Dep.html) (identity and transport rules) · [DTBook.Demo.Ch07](lean/Ch07.html) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [identity type](glossary/index.html#term-identity-type)
  * $`\mathrm{Id}_A(a,b)`
  * Type of first-class evidence that endpoints $`a` and $`b` are equal elements of $`A`
  * [§7.2](chapter-07/index.html#ch07-v2-s2)
*
  * [transport](glossary/index.html#term-transport)
  * `E.transport`
  * Elimination operation moving a value of $`P[a/x]` to $`P[b/x]` along $`h : \mathrm{Id}_A(a,b)`
  * [§7.3](chapter-07/index.html#ch07-v2-s3)
*
  * [motive](glossary/index.html#term-motive)
  * $`x.P`
  * Endpoint-indexed family marking which positions move from source $`a` to destination $`b`
  * [§7.3](chapter-07/index.html#ch07-v2-s3)
*
  * [conversion](glossary/index.html#term-conversion)
  * `Conv.transportRefl`
  * Computation equation collapsing `transport[P] (refl a) r` back to `r`
  * [§7.3](chapter-07/index.html#ch07-v2-s3)
:::

Can a packet carry a different name for the same mode? When computation leaves the two names apart, a receiver can still be given evidence that they name the same mode. We will use that evidence to transport a reply and build a packet with the new tag.

# 7.1 One Mode, Two Names
%%%
tag := "ch07-v2-s1"
number := false
%%%

Computation may leave the two names apart even when the receiver has identity evidence.

The reader's reply type is $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})`. Chapter 6 puts the mode and reply together in $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`. For example, $`\langle b,\mathsf{read}\ b\rangle` carries a reply at mode $`b`. If we change the tag of a stored reply $`r:T(b)` to $`c`, the second component must fit $`T(c)`. With the tag $`\mathsf{false}`, the receiver can apply the reply to $`\mathsf{true}`. That requires a function in the reply position.

Take distinct variables $`b` and $`c` of type $`\mathsf{Bool}`. Unfolding $`T` exposes two conditionals. Both have the same branches, but neither variable selects a branch. Cong-If would need a conversion between their conditions. To move the reply in this open context, the receiver needs evidence connecting the two modes. A type for that evidence lets a function say which modes it connects and lets the caller pass it as an argument.

# 7.2 The Identity Type and Reflexivity
%%%
tag := "ch07-v2-s2"
number := false
%%%

Read $`\mathrm{Id}_A(a,b)` as “the type of evidence that $`a` and $`b` are equal as elements of $`A`.” The subscript gives the common type and the arguments give the endpoints. We omit the subscript when the type is clear. For example, the literals form a type $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})` with no evidence required. To put a literal and a function in an identity type over $`\mathsf{Bool}`, we would first have to type the function as a Boolean.

Read $`\mathsf{refl}\ a` as “reflexivity at $`a`.” Both endpoints come from one typing premise. In an open context with $`b:\mathsf{Bool}`, the rule gives $`\mathsf{refl}\ b:\mathrm{Id}_{\mathsf{Bool}}(b,b)` without computing $`b`. If an endpoint is written differently but converts to $`b`, introduce reflexivity first. Then use congruence on the identity type and check that the destination type is well formed, as Conv requires.

*Definition 7.1 (Identity and reflexivity).* If $`A:\mathsf{U}_i` and $`a,b:A`, then $`\mathrm{Id}_A(a,b):\mathsf{U}_i`. If $`a:A`, then $`\mathsf{refl}\ a:\mathrm{Id}_A(a,a)`. In a well-formed context $`\Gamma` the typing rules are

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i \qquad \Gamma\vdash a:A \qquad \Gamma\vdash b:A}{\Gamma\vdash \mathrm{Id}_A(a,b):\mathsf{U}_i}\ \textsf{Id-Form}`

$$`\dfrac{\Gamma\vdash a:A}{\Gamma\vdash\mathsf{refl}\ a:\mathrm{Id}_A(a,a)}\ \textsf{Id-Refl}`

Id-Form takes its universe from the common type. Identity over Booleans lies in $`\mathsf{U}_0`, while identity over $`\mathsf{U}_0` itself lies in $`\mathsf{U}_1`. The argument’s typing premise supplies the unannotated common type.

In the context $`b,c:\mathsf{Bool},h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`, Var gives $`h` its declared type. The assumption adds no conversion equation for $`b` and $`c`. To build a packet without assuming $`T(b)\equiv T(c)`, the program needs an operation that uses $`h`.

# 7.3 Transport and Its Computation
%%%
tag := "ch07-v2-s3"
number := false
%%%

Let $`P(x)` be the promised type at $`x`. Suppose we have a reply at $`a` and evidence that $`a` and $`b` are equal. To *transport* the reply is to meet the promise at $`b` with that reply. Write $`\mathsf{transport}[P]\ h\ r`. Read the source $`a` and the destination $`b` from the type of $`h` in that order. For the reader $`P(x)=T(x)`. The family binds $`x`, the slot for an endpoint. The evidence and reply stay in the original context.

Start with the input line $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`. The If-False equation of Definition 4.2 gives $`m\equiv\mathsf{true}`. Congruence in the first endpoint relates the two identity types below. Both $`m` and $`\mathsf{true}` have type $`\mathsf{Bool}`, so Id-Form places the destination type in $`\mathsf{U}_0`. Call the evidence $`h_m`. Its term is $`\mathsf{refl}\ \mathsf{true}` with the type shown in the conclusion.

$$`\dfrac{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\quad \mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{true})\equiv\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})\quad\vdash\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true}):\mathsf{U}_0}{\vdash \mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})}\ \textsf{Conv}`

Theorem 5.3 gives $`\mathsf{read}\ m:T(m)`. The family $`T` gives a type in $`\mathsf{U}_0` for each Boolean. Transport takes a reply at $`T(m)` to one at $`T(\mathsf{true})`. Write out the evidence in the transport term to see the computation.

$$`\mathsf{transport}[T]\ (\mathsf{refl}\ \mathsf{true})\ (\mathsf{read}\ m)
  \ \equiv\ \mathsf{read}\ m.`

Transport-Refl gives back the original reply expression, which evaluates to $`\mathsf{true}`. Here conversion of the mode $`m` already gives $`T(m)\equiv T(\mathsf{true})`, so Conv alone could change the reply's type. The example shows how transport computes. In Section 7.4, the open modes $`b` and $`c` come with evidence, and the packet derivation uses that evidence to move the reply.

*Definition 7.2 (Transport).* If $`\Gamma,x{:}A\vdash P:\mathsf{U}_j`, $`h:\mathrm{Id}_A(a,b)` and $`r:P(a)`, then $`\mathsf{transport}[P]\ h\ r:P(b)`. Its computation is $`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r`. The primitive elimination rule is transport along a family.

$$`\dfrac{\Gamma,x{:}A\vdash P:\mathsf{U}_j \qquad
        \Gamma\vdash h:\mathrm{Id}_A(a,b) \qquad \Gamma\vdash r:P[a/x]}
       {\Gamma\vdash\mathsf{transport}[P]\ h\ r:P[b/x]}\ \textsf{Transport}`

$$`\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\equiv r
      \qquad\textsf{Transport-Refl (conversion)}`

Read the typing rule from left to right. (1) The body of a family is a type when we allow a new variable $`x:A`. (2) We have evidence that two particular elements $`a` and $`b` of $`A` are equal. (3) We have a term at the instance obtained by putting $`a` in the hole for $`x`. The result fits the instance with $`b` in the same hole. One way to use the rule backwards is to start from the destination $`P[b/x]` and mark the occurrences of $`b` that should change. The family abstracts those occurrences. A separate occurrence of $`b` left free in the family will stay at $`b` in both instances. The rule therefore tells us where to use the evidence as well as what the evidence must say.

The two substitutions avoid capture. When $`x` occurs under a product binder, lift the substitution as in Chapter 5. Lemma 5.4 applied to the family derivation and $`a` gives $`P[a/x]` as a type in $`\mathsf{U}_j`. Applying it with $`b` gives the same for $`P[b/x]`. The family gives the level $`j`, independently of the universe of $`A`, as with the Boolean eliminator's motive in Chapter 5.

Transport has one computation equation, Transport-Refl, even for a constant family. In conversion it can be used under other constructors and before the reply is a value. Call-by-value execution, written $`\to_v`, has separate rules. Write $`\operatorname{Val}(t)` for “$`t` is a value.” The evidence term $`\mathsf{refl}\ a` is a value if $`a` is a value, and it steps inside its argument when that argument can step. Transport evaluates the evidence first and then the reply.

$$`\dfrac{a\to_v a'}{\mathsf{refl}\ a\to_v\mathsf{refl}\ a'}\ \textsf{Refl-Arg}
\qquad
\dfrac{\operatorname{Val}(a)}{\operatorname{Val}(\mathsf{refl}\ a)}\ \textsf{Refl-Val}`

$$`\dfrac{h\to_v h'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h'\ r}\ \textsf{Transport-Proof}`

$$`\dfrac{\operatorname{Val}(h)\qquad r\to_v r'}{\mathsf{transport}[P]\ h\ r\to_v\mathsf{transport}[P]\ h\ r'}\ \textsf{Transport-Arg}`

$$`\dfrac{\operatorname{Val}(a)\qquad\operatorname{Val}(r)}{\mathsf{transport}[P]\ (\mathsf{refl}\ a)\ r\to_v r}\ \textsf{Transport-Refl (execution)}`

Identity types are values. Execution leaves the family alone, while conversion has congruence for identity types, reflexivity arguments and all three parts of transport. Congruence changed the source endpoint when we typed $`h_m`. To execute the transport of $`\mathsf{read}\ m`, the proof is already a value. Lift the call's three steps through Transport-Arg. The first is If-False on $`m` under App-Arg. The next two are β and Case-True. Now Transport-Refl returns the value $`\mathsf{true}`. The conversion equation could erase the transport before the reply took any steps.

:::annotatedFormula
Anatomy of Transport Along Identity Evidence

$$`\dfrac{\overbrace{\Gamma, x{:}A \vdash P : \mathsf{U}_j}^{\text{1. endpoint motive}} \qquad \overbrace{\Gamma \vdash h : \mathrm{Id}_A(a,b)}^{\text{2. path evidence}} \qquad \overbrace{\Gamma \vdash r : P[a/x]}^{\text{3. source value}}}{\Gamma \vdash \mathsf{transport}[P]\ h\ r : \underbrace{P[b/x]}_{\text{4. destination type}}}\;\textsf{Transport}`

* *1. Endpoint motive:* Bind a slot $`x : A` in $`P` marking the exact occurrences that should change when moving from $`a` to $`b`.
* *2. Path evidence:* Supply an object-language term $`h : \mathrm{Id}_A(a,b)`, which may be an open assumption even when $`a \not\equiv b`.
* *3 & 4. Source-to-destination coercion:* Move $`r : P[a/x]` (`inst P a`) into $`P[b/x]` (`inst P b`); once $`h` computes to `refl a`, `Transport-Refl` collapses the transport to $`r`.
:::

:::figureDiagram "ch07-id-transport"
When open modes `b` and `c` cannot be joined by definitional conversion `≡`, `transport[T] h r` carries `r : T(b)` across `h : Id_Bool(b, c)` to `T(c)` and collapses on `refl`.
:::

*Common pitfall: picking the wrong motive slot or forgetting de Bruijn shifting when an endpoint appears twice.* When an endpoint $`a` occurs twice in a type—as in $`\mathsf{refl}\ a : \mathrm{Id}_A(a, a)` when deriving symmetry $`\mathrm{Id}_A(b, a)` from $`h : \mathrm{Id}_A(a, b)`—untyped equational intuition ("replace $`a` with $`b`") hides four distinct candidate motives in $`\Gamma, x{:}A`:

* *Zero occurrences abstracted ($`P_1(x) = \mathrm{Id}_A(a, a)`):* Source $`P_1[a/x] = \mathrm{Id}_A(a, a)` accepts $`\mathsf{refl}\ a`, but destination $`P_1[b/x] = \mathrm{Id}_A(a, a)` moves neither endpoint.
* *Both occurrences abstracted ($`P_2(x) = \mathrm{Id}_A(x, x)`):* Source $`P_2[a/x] = \mathrm{Id}_A(a, a)` accepts $`\mathsf{refl}\ a`, but destination $`P_2[b/x] = \mathrm{Id}_A(b, b)` overshoots both endpoints at once.
* *Right occurrence abstracted ($`P_3(x) = \mathrm{Id}_A(a, x)`):* Source $`P_3[a/x] = \mathrm{Id}_A(a, a)` accepts $`\mathsf{refl}\ a`, and destination $`P_3[b/x] = \mathrm{Id}_A(a, b)` merely reproduces the type of $`h`.
* *Left occurrence abstracted ($`P_4(x) = \mathrm{Id}_A(x, a)`):* Source $`P_4[a/x] = \mathrm{Id}_A(a, a)` accepts $`\mathsf{refl}\ a`, while destination $`P_4[b/x] = \mathrm{Id}_A(b, a)` reverses the equality!

In de Bruijn syntax, forming $`P_4` inside `A :: Γ` adds a second trap: because `#0` now names the motive binder $`x`, both the carrier `A` and the fixed right-hand endpoint `a` from `Γ` must be shifted across that binder as `.id (ren Nat.succ A) (.var 0) (ren Nat.succ a)`. If `a` happens to be `.var 0` in `Γ` and one forgets `ren Nat.succ`, writing `.id (ren Nat.succ A) (.var 0) (.var 0)` silently turns $`P_4` into $`P_2` by variable capture and produces $`\mathrm{Id}_A(b, b)` instead of $`\mathrm{Id}_A(b, a)`.

# 7.4 Moving a Reply: A Derivation by Hand
%%%
tag := "ch07-v2-s4"
number := false
%%%

*Theorem 7.3 (Moving a reply).* In the context $`b,c:\mathsf{Bool},\ h:\mathrm{Id}_{\mathsf{Bool}}(b,c),\ r:T(b)`, we have $`\langle c,\mathsf{transport}[T]\ h\ r\rangle:\mathsf{Packet}`.

*Proof strategy.* Form `Packet` at level $`0`, then use `Transport` with the family $`x.T(x)` and assumption $`h : \mathrm{Id}_{\mathsf{Bool}}(b,c)` to shift the stored reply from $`T(b)` to $`T(c)` so it satisfies the third premise of `Σ-Intro` at the new tag $`c`.

Write $`\Gamma` for this context, oldest declaration first. The root type is Chapter 6's $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`. To form it in $`\mathsf{U}_0` by Definition 6.1, derive $`\mathsf{Bool}:\mathsf{U}_0` and $`\Gamma,b:\mathsf{Bool}\vdash T(b):\mathsf{U}_0`. The condition of $`T(b)` is Boolean and both branches are in $`\mathsf{U}_0`, so the pair type's level is $`\max(0,0)=0`. The bound $`b` in the family is a different variable from the source mode.

Apply Σ-Intro from Definition 6.1. By Var the tag $`c` has type $`\mathsf{Bool}`, so the second component must fit $`T(c)`. For Transport, use the family derivation above, the evidence $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`, and the stored reply $`r:T(b)`. The reply fits the family at the source $`b`. Transport concludes with the family at the destination $`c`, exactly the type needed for Σ-Intro. Using $`r` directly would need $`T(b)\equiv T(c)`. For distinct open modes the calculations in Section 7.1 supply no such derivation. Ruling out every chain of conversions needs confluence, which this book leaves open (Section 5.10).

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

*Case of the final application.* App-Fun and App-Arg would need a step from a literal. The β rule would need a lambda in function position. This application takes no step and has no value rule, so the extended judgment types a closed term that steps to a stuck term. A packet built with the bad rule could carry the reply $`\mathsf{true}` under the tag $`\mathsf{false}`. Its consumer would apply that reply to $`\mathsf{true}`.

The companion file defines `Dep.BadRefl.HasBadRefl` and embeds every original derivation. The embedding follows the constructors of `Has`. It reuses variable and literal rules, embeds subderivations before reapplying a rule, and keeps any conversion premise. It still uses ordinary reflexivity for an original derivation. Only the counterexample needs the added rule. The stuckness proof inverts the original `Step` and `Value` judgments.

# 7.5 The Lean Encoding and Lean's Eq
%%%
tag := "ch07-v2-s5"
number := false
%%%

The syntax separates the evidence type, the evidence and the operation using it as `.id A a b`, `.refl a` and `.transport P h r`. All three are trees of type `Dep.E`. We can build `.refl a` even before typing `a`. To type the tree with `Has.refl` we need the derivation for `a`.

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

Transport suffices as a primitive eliminator because the result type depends only on the destination mode. Every proof connecting the same endpoints gives the same promised type. Section 7.8 describes an eliminator whose result type can also mention the evidence itself.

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

Lift App-Arg around If-False, then β and Case-True, through Transport-Arg. The fourth step is Transport-Refl. Typing uses `readerAt m_typed` on the unevaluated call.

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

:::disclosure
Lean 4 formalization · `Dep.BadRefl.ofHas`

The companion module `DTBook.Demo.Ch07` isolates the unsound two-endpoint reflexivity rule in `HasBadRefl`, embeds valid `Has` derivations via `ofHas`, and proves the resulting term steps to a stuck state. [View full proof](lean/Ch07.html#ofHas).
:::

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

In `h ▸ r`, Lean infers the family from the expected type and the type of `r`. Use an explicit motive in `Eq.rec` if Lean chooses the wrong occurrence or cannot infer the family. With `a` fixed, the motive takes the other endpoint `x` and evidence of `a = x`. Here `fun x _ => P x` uses only the endpoint. Pass `r` at the reflexive instance to get a result at `h` of type `P b`. The third definition supplies `cast` with the type equality `P a = P b`, proved using `a = b`. Passing `h : a = b` directly to `cast` is a type error. The cast expects an equality of types, while `h` equates elements of `α`.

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

When equality has a local variable at one end, `subst` can replace it in the goal and dependent assumptions. Here `subst b` uses `h : a = b` and leaves the reply and the goal at the same instance of `P`. With `h : f a = f b`, neither endpoint is a variable, so this equality cannot substitute for `a` or `b`. Use `rw` on a matching application or supply the motive explicitly. A replacement must also be free of the variable it replaces. For instance, `b = f b` cannot replace `b` with an expression that still contains it.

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
tag := "ch07-v2-s6"
number := false
%%%

Section 4.8 distinguished Lean's computation, Lean's equality of syntax trees, and object conversion. The table adds one row to distinguish evidence carried by the object program from those three relations.

:::table +header
*
  * Sameness
  * Example
  * Who checks it
*
  * Lean definitional equality
  * `inst (T (E.var 0)) m = T m`, proved by `rfl`.
  * Lean computes the substitution on the left while checking reflexivity.
*
  * Lean equality of object trees
  * `T (E.lit true) ≠ E.bool`, proved by `decide`.
  * Lean compares the two syntax trees. The decision procedure refutes their equality.
*
  * Object conversion
  * $`m\equiv\mathsf{true}`
  * The object conversion rules establish the relation. In the encoding Lean checks a proof of `Dep.Conv`.
*
  * Object identity evidence
  * $`\mathsf{refl}\ \mathsf{true}:\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})`
  * The object typing rules check the evidence as a term. In the encoding Lean checks a `Dep.Has` derivation for it.
:::

The first two examples are from Section 4.8. The substitution computes in Lean itself. The reply type at the literal is an `E.ite` tree, and `E.bool` is a different constructor. Their Lean equality is false, as `decide` confirms. Object conversion can still relate them by If-True, witnessed by `T_true`. Similarly `m` is a conditional tree, and the object conversion rule If-False relates it to the literal.

```lean
namespace Dep

example : inst (T (E.var 0)) m = T m := rfl

example : T (E.lit true) ≠ E.bool := by decide

end Dep

example : Dep.Conv Dep.m (.lit true) :=
  .iteFalse

example :
    Dep.Has [] (.refl (.lit true))
      (.id .bool Dep.m (.lit true)) :=
  .conv (.refl .lit) (.id .refl (.symm Dep.m_conv) .refl)
    (.id .bool Dep.m_typed .lit)
```

In the last example the evidence is the tree `.refl (.lit true)`. The proof that types it is a Lean term built with `Has.conv`. That proof takes a conversion derivation for the two identity *types*, built from `Dep.m_conv` using congruence and symmetry. None of those auxiliary proofs becomes a child of the reflexivity tree. If the program later executes a transport, it will see just that tree or other object evidence, according to what the program received. With variable evidence $`h`, the `Has` derivation can even end in the variable rule. That is enough to run the typing proof for the packet, because Transport asks for typed evidence, whatever its origin.

# 7.7 Edge Cases and Limits
%%%
tag := "ch07-v2-s7"
number := false
%%%

Part 2 has followed a single reply from construction to use. Theorem 5.3 lets us call $`\mathsf{read}\ q` and obtain a result of type $`T(q)`. Theorem 6.3 types $`\mathsf{consume}` as a function from $`\mathsf{Packet}` to $`\mathsf{Bool}`, using the stored tag to select how it handles the reply. Theorem 7.3 types a packet whose tag is supplied under a different name together with identity evidence. In each case we had to decide which rule to use, give the family at the right binder, and supply every conversion. Even in Lean, building one example derivation tells us very little about how to find the next one. Part 3 makes those decisions into a program. For a transport the program has to find the endpoints from the evidence's type before checking the reply against the source instance and returning the destination instance.

*Evidence from a variable.* Keep $`b,c:\mathsf{Bool}` open and assume $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)`. The variable $`h` is neutral and cannot step. With $`r:T(b)`, $`\mathsf{transport}[T]\ h\ r` is well typed. The three execution rules need a step from the evidence, value evidence, or reflexivity. A variable supplies none of these. The example is open. The progress theorem proved in Part 1 concerns closed terms of its simpler language. Substitution of actual terms can change which rule applies. Even with $`h:\mathrm{Id}_{\mathsf{Bool}}(b,b)`, the computation equation needs reflexivity in the evidence position.

*Two moves.* With $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)` and $`k:\mathrm{Id}_{\mathsf{Bool}}(c,d)`, the reply reaches $`d` as $`\mathsf{transport}[T]\ k\ (\mathsf{transport}[T]\ h\ r)`. The inner move produces $`T(c)`, the source of the outer move. Using $`k` first would require the reply to be at $`T(c)` already. When both proofs are $`\mathsf{refl}\ b`, conversion can erase either transport first and end at $`r`. Execution finishes evaluating the outer evidence before entering the inner transport. The outer transport returns only after that inner reply becomes a value. Neutral outer evidence prevents the inner transport from executing.

*The two literals.* Id-Form gives the type $`\mathrm{Id}_{\mathsf{Bool}}(\mathsf{true},\mathsf{false})`. Reflexivity cannot introduce evidence with those two literal endpoints directly. [Section 10.5](chapter-10/index.html#ch10-v2-s5) introduces Empty and derives an element of it from assumed evidence of this identity type. The separate claim that no closed term inhabits it would need a metatheorem about all closed derivations, including application, conversion and transport. We leave that metatheorem open here. Lean can distinguish its own Boolean constructors by equality elimination. That argument concerns Lean's equality.

The exercise sheet returns to these open modes. In Exercises 7.3 and 7.4, transport a reflexivity proof and rebuild a packet at a new tag. Homework 7.5 and 7.6 build symmetry and transitivity as object terms. In Homework 7.7, type two successive moves and one move along the composed evidence, keeping the proofs and their endpoints open.

# 7.8 Going Further (optional): Path Induction
%%%
tag := "ch07-v2-s8"
number := false
%%%

The full identity eliminator, often called $`J`, permits a result type that also depends on the evidence of identity. Fix a source $`a:A` and consider a family $`C(x,p)` with $`x:A` and $`p:\mathrm{Id}_A(a,x)`. The based form of path induction says that to construct a term of $`C(b,h)` for each $`b:A` and $`h:\mathrm{Id}_A(a,b)`, it suffices to give a term $`s:C(a,\mathsf{refl}\ a)`. The resulting elimination term computes to $`s` in the reflexive case. The name *path induction* comes from the reading of $`h` as a path with a specified start and end. Based path induction fixes the source and varies the endpoint together with the path. With both endpoints fixed, the reflexive case would be well typed only if the endpoints coincide.

To recover transport from that eliminator take $`C(x,p)=P(x)`, independent of $`p`. Then the base case is exactly $`r:P(a)`, and the general conclusion gives $`P(b)`. The family in the object rule deliberately has only the argument $`x`. A motive such as $`C(x,p)=\mathrm{Id}_{\mathrm{Id}_A(a,x)}(p,p)` illustrates the additional places that a general motive can refer to. The endpoints of the outer identity type are evidence terms. This particular conclusion also has a direct proof by reflexivity, so the example illustrates the shape of a motive without asserting any separation theorem between formulations.

Stated as an explicit inference rule with fixed source $`a : A`, based path induction types the motive $`C` under *two* simultaneous binders—the varying endpoint $`x : A` and the connecting evidence $`p : \mathrm{Id}_A(a, x)`—and computes on $`\mathsf{refl}\ a`:

$$`\dfrac{\Gamma\vdash a:A \quad \Gamma,x{:}A,p{:}\mathrm{Id}_A(a,x)\vdash C:\mathsf{U}_j \quad \Gamma\vdash s:C[a/x,\mathsf{refl}\ a/p] \quad \Gamma\vdash b:A \quad \Gamma\vdash h:\mathrm{Id}_A(a,b)}{\Gamma\vdash\mathsf{J}[x\,p.\,C]\ s\ b\ h:C[b/x,h/p]}\ \textsf{Id-J} \qquad \mathsf{J}[x\,p.\,C]\ s\ a\ (\mathsf{refl}\ a)\equiv s`

*Why one-binder `transport` gets stuck when the goal mentions `h`.* Suppose we try to prove inside the language that transporting $`\mathsf{refl}\ a` along $`h : \mathrm{Id}_A(a, b)` with motive $`y.\,\mathrm{Id}_A(a, y)` recovers $`h` itself, namely $`\mathrm{Id}_{\mathrm{Id}_A(a,b)}(\mathsf{transport}[y.\,\mathrm{Id}_A(a,y)]\ h\ (\mathsf{refl}\ a),\, h)`. Why can we not feed this target directly to `Transport` along $`h`? A `Transport` motive $`P(x)` binds only the endpoint $`x : A` while keeping $`h : \mathrm{Id}_A(a, b)` fixed in $`\Gamma`. If we replace $`b` by $`x` in the outer identity carrier $`\mathrm{Id}_A(a, x)`, the fixed term $`h` still has type $`\mathrm{Id}_A(a, b)` rather than $`\mathrm{Id}_A(a, x)`, so `Id-Form` rejects $`P(x)`! Based path induction `Id-J` unsticks the derivation by abstracting $`b` to $`x : A` and $`h` to $`p : \mathrm{Id}_A(a, x)` *together* in $`C(x, p) = \mathrm{Id}_{\mathrm{Id}_A(a,x)}(\mathsf{transport}[y.\,\mathrm{Id}_A(a,y)]\ p\ (\mathsf{refl}\ a),\, p)`: at $`x = a` and $`p = \mathsf{refl}\ a`, `Transport-Refl` converts the left endpoint to $`\mathsf{refl}\ a`, so the base term $`s = \mathsf{refl}\ (\mathsf{refl}\ a)` closes the proof. For the dual reason, `Id-J` (and Lean's `cases h` / `Eq.rec`) requires the varying endpoint $`b` in $`h : \mathrm{Id}_A(a, b)` to be a free variable rather than a concrete constructor or function call: if $`h : \mathrm{Id}_{\mathsf{Bool}}(\mathsf{not}\ c, \mathsf{true})` has a fixed constructor endpoint, one first generalizes $`\mathsf{true}` to a fresh variable $`y` accompanied by an equation before eliminating:

```lean -keep
namespace PathInductionDemo

theorem transport_refl_eq {α : Type} {a b : α} (h : a = b) :
    Eq.rec (motive := fun x _ => a = x) rfl h = h := by
  cases h
  rfl

theorem elim_concrete_endpoint (c : Bool)
    (h : (!c) = true) : c = false := by
  generalize hy : true = y at h
  cases h
  cases c <;> cases hy
  rfl

end PathInductionDemo
```

Lean's `Eq` is in `Prop`. By proof irrelevance, Lean treats proofs of the same proposition as definitionally equal. The object language has no corresponding conversion rule for identity evidence. Uniqueness of identity proofs, or UIP, asks whether any two inhabitants of one identity type are themselves propositionally equal. The full eliminator, its general computation rule and the consistency of the extended theory are beyond this book. For the two forms of path induction and the derivation of transport, see [§1.12 and Lemma 2.3.1 of the _Homotopy Type Theory_ book](https://homotopytypetheory.org/book/). For UIP, see [§9.1.6 “Uniqueness of identity proofs” in Mimram’s _Program = Proof_](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=438).

*Table 7.2 (Definitional conversion vs transport vs based path induction).*

:::table +header
*
  * Mechanism
  * Witness in term
  * Open variables $`b, c`
  * Motive dependency
*
  * Definitional conversion (`Has.conv`)
  * Silent (no runtime syntax)
  * Fails unless $`b \equiv c` by computation
  * None (replaces whole type $`A \equiv B`)
*
  * Transport (`E.transport P h r`)
  * Explicit term $`h : \mathrm{Id}_A(a,b)`
  * Succeeds under hypothesis $`h`
  * Endpoint only ($`x{:}A \vdash P : \mathsf{U}_j`)
*
  * Based path induction ($`J`)
  * Explicit term $`h : \mathrm{Id}_A(a,b)`
  * Succeeds under hypothesis $`h`
  * Endpoint and path ($`x{:}A, p{:}\mathrm{Id}_A(a,x) \vdash C`)
:::

::::proofExercise
*Board Exercise 7.1 (Deriving symmetry from `transport` alone).* Given $`\Gamma \vdash A : \mathsf{U}_i`, $`\Gamma \vdash a : A`, $`\Gamma \vdash b : A`, and $`\Gamma \vdash h : \mathrm{Id}_A(a,b)`, construct an object-language term of type $`\mathrm{Id}_A(b,a)` using `Transport` and `Id-Refl`, and verify its conversion behavior when $`b = a` and $`h = \mathsf{refl}\ a`.

:::disclosure
Proof outline

1. Choose the motive $`P(x) = \mathrm{Id}_A(x, a)` in the extended context $`\Gamma, x{:}A`; by `Id-Form` (with weakened $`A` and $`a`), $`\Gamma, x{:}A \vdash \mathrm{Id}_A(x, a) : \mathsf{U}_i`.
2. At the source $`x = a`, the required base term of type $`P[a/x] = \mathrm{Id}_A(a, a)` is `refl a` by `Id-Refl`.
3. Applying `Transport` to motive $`x.\,\mathrm{Id}_A(x, a)`, evidence $`h : \mathrm{Id}_A(a, b)`, and base `refl a` yields $`\mathsf{transport}[x.\,\mathrm{Id}_A(x,a)]\ h\ (\mathsf{refl}\ a) : \mathrm{Id}_A(b, a)`. When $`h = \mathsf{refl}\ a`, `Transport-Refl` converts it directly to $`\mathsf{refl}\ a`.
:::
::::

# 7.9 New Lean Constructs in This Chapter
%%%
tag := "ch07-v2-s9"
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

For identity and transport, see the _Homotopy Type Theory_ book, [§1.12 “Identity types” and §2.3 “Type families are fibrations”](https://homotopytypetheory.org/book/).
