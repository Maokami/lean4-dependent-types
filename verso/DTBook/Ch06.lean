import VersoManual
import DTBook.Disclosure
import DTBook.Ch05
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch06
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Dependent Pairs" =>
%%%
tag := "ch06"
file := "chapter-06"
number := false
%%%

:::chapterGuide
*In this chapter.* Define dependent pairs and their projections, derive the typing of a packet consumer, and compare with Lean's built-in Sigma type.

*Prerequisites.* Chapter 5 (dependent products, substitution in types, and the signal reader).

*Next.* Chapter 7 adds the identity type and transport along equality evidence.
:::

*Lean 4* · [DTBook.Lang.Dep](lean/Dep.html) (`Packet` and pair rules) · [DTBook.Demo.Ch06](lean/Ch06.html) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [dependent pair](glossary/index.html#term-dependent-pair)
  * $`\Sigma x{:}A.\,B`
  * Pair type whose second component's type $`B[a/x]` depends on the first component $`a : A`
  * [§6.2](chapter-06/index.html#ch06-v2-s2)
*
  * [projection](glossary/index.html#term-projection)
  * `fst p`, `snd p`
  * Operations extracting the stored tag and the tag-dependent payload of a dependent pair
  * [§6.1](chapter-06/index.html#ch06-v2-s1)
*
  * [motive](glossary/index.html#term-motive)
  * $`z.(T(z)\to\mathsf{Bool})`
  * Return-type family indexing the consumer's branch handler by the projected tag `fst p`
  * [§6.1](chapter-06/index.html#ch06-v2-s1)
*
  * [conversion](glossary/index.html#term-conversion)
  * `Conv.fstPair`
  * Projection computation equation simplifying `T(fst ⟨a, v⟩)` to `T(a)` inside types
  * [§6.3](chapter-06/index.html#ch06-v2-s3)
:::

Where does a reply’s type come from after it has been stored? A packet keeps the original mode with the reply, so its first projection tells us how to read the second. We will derive a consumer that uses both projections to produce a Boolean.

# 6.1 Replies Without Their Mode
%%%
tag := "ch06-v2-s1"
number := false
%%%

A caller of $`\mathsf{read}` can use the reply because it knows the mode. Suppose instead that a device stores the pair of a mode and the reply given in that mode, a packet, and a second component later takes it and produces a Boolean. The consumer must branch on the stored mode: for $`\mathsf{true}` the reply is itself a Boolean, and for $`\mathsf{false}` it is a function to which the consumer feeds the signal $`\mathsf{true}`. A product $`\mathsf{Bool}\times(\mathsf{Bool}\to\mathsf{Bool})` cannot type such pairs, because the reply of a packet with mode $`\mathsf{true}` is a Boolean, not a function: the type of the second component is a function of the first component.

We write $`\langle a,v\rangle` for the pair of $`a` and $`v`. Taking a component out of a pair is called *projection*: $`\mathsf{fst}\ p` and $`\mathsf{snd}\ p` are the first and the second component of $`p`. The consumer is

$$`\mathsf{consume}=\lambda p.\,(\mathsf{case}\ \mathsf{fst}\ p\ \mathsf{return}\ z.(T(z)\to\mathsf{Bool})\ \mathsf{of}\ \mathsf{true}\Rightarrow\lambda x.\,x\mid\mathsf{false}\Rightarrow\lambda g.\,g\ \mathsf{true})\ (\mathsf{snd}\ p)`

Write $`\mathsf{sel}` for the case expression. It selects, by the stored mode $`\mathsf{fst}\ p`, a function that expects the reply of that mode, and $`\mathsf{consume}` applies it to $`\mathsf{snd}\ p`. That the term has a type is Theorem 6.3 in Section 6.4. First we run it.

*Example 6.1.* Execution is call by value, so the argument of $`\mathsf{consume}` is evaluated first, and in a pair the left component before the right one. For the packet $`\langle\mathsf{true},\mathsf{read}\ \mathsf{true}\rangle` the left component is a value, and the right one runs as in Example 5.1:

$$`\begin{aligned}\mathsf{consume}\ \langle\mathsf{true},\mathsf{read}\ \mathsf{true}\rangle&\to_v^{2}\mathsf{consume}\ \langle\mathsf{true},\mathsf{true}\rangle\\&\to_v\mathsf{sel}[\langle\mathsf{true},\mathsf{true}\rangle/p]\ (\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle)\\&\to_v^{2}(\lambda x.\,x)\ (\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle)\\&\to_v(\lambda x.\,x)\ \mathsf{true}\\&\to_v\mathsf{true}\end{aligned}`

The first two steps evaluate the reply inside the pair, and the β step puts the packet for $`p`. Then the first projection computes to $`\mathsf{true}`, the case selects its first branch, the second projection computes to $`\mathsf{true}`, and the last β step returns it.

*Example 6.2.* For the packet $`\langle\mathsf{false},\mathsf{read}\ \mathsf{false}\rangle` the stored reply is the function $`\mathsf{flip}`, and the consumer feeds it the signal $`\mathsf{true}`. After the two steps that compute the reply and the β step for $`\mathsf{consume}`, the projection and the case select the second branch and the second projection returns $`\mathsf{flip}`. The last three steps are the β step of the selected function and the call of Chapter 2:

$$`(\lambda g.\,g\ \mathsf{true})\ \mathsf{flip}\ \to_v\ \mathsf{flip}\ \mathsf{true}\ \to_v\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\ \to_v\ \mathsf{false}`

So the call of $`\mathsf{consume}` on $`\langle\mathsf{false},\mathsf{read}\ \mathsf{false}\rangle` reaches $`\mathsf{flip}\ \mathsf{true}`, that is, $`\mathsf{false}`. In both examples the stored mode told the consumer what the stored reply is.

# 6.2 Formation and Introduction
%%%
tag := "ch06-v2-s2"
number := false
%%%

A *dependent pair* is an element $`\langle a,v\rangle` of the type $`\Sigma x{:}A.\,B`: its first component $`a` is an element of $`A` and its second component $`v` is an element of $`B[a/x]`. We read the type as “a pair whose first component determines the type of the second”. The variable $`x` is bound in $`B` and names the first component, as in $`\Pi x{:}A.\,B`. Where a function of $`\Pi x{:}A.\,B` returns an answer for every $`a`, a pair of $`\Sigma x{:}A.\,B` contains the reply for one $`a`, together with that $`a`. If $`x` does not occur in $`B`, nothing connects the components, and the type is the ordinary product of $`A` and $`B` (Section 6.8).

*Definition 6.1 (Dependent pair).* In $`\Sigma x{:}A.\,B` the variable $`x` is bound in $`B`; the pair $`\langle a,v\rangle` binds nothing and carries no annotation. The typing rules are formation and introduction:

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash B:\mathsf{U}_j}{\Gamma\vdash\Sigma x{:}A.\,B:\mathsf{U}_{\max(i,j)}}\;\Sigma\textsf{-Form}\qquad\dfrac{\Gamma\vdash\Sigma x{:}A.\,B:\mathsf{U}_i\qquad\Gamma\vdash a:A\qquad\Gamma\vdash v:B[a/x]}{\Gamma\vdash\langle a,v\rangle:\Sigma x{:}A.\,B}\;\Sigma\textsf{-Intro}`

Σ-Form is the formation rule of Π with the same levels: the second premise is a judgment in the extended context, which is what allows $`B` to mention $`x`. For the packet both levels are $`0`, so $`\mathsf{Packet}:\mathsf{U}_0`.

Σ-Intro reads: if (1) $`\Sigma x{:}A.\,B` is a type, (2) $`a` is an element of $`A`, and (3) $`v` is an element of the type that $`B` gives for $`a`, then $`\langle a,v\rangle` is an element of $`\Sigma x{:}A.\,B`. The type of the second component is computed by substituting the first component, as the result type in Π-Elim is. A pair carries no annotation, so the pair alone does not say which family it was built for. The pair $`\langle\mathsf{true},\mathsf{true}\rangle` is an element of $`\Sigma b{:}\mathsf{Bool}.\,T(b)`, since $`\mathsf{true}:T(\mathsf{true})`, and also of $`\Sigma b{:}\mathsf{Bool}.\,\mathsf{Bool}`, and the premise states which of the two types we mean.

Conversion is a congruence for Σ-types and for pairs (Chapter 4): if $`A\equiv A'` and $`B\equiv B'` then $`\Sigma x{:}A.\,B\equiv\Sigma x{:}A'.\,B'`, and if $`a\equiv a'` and $`v\equiv v'` then $`\langle a,v\rangle\equiv\langle a',v'\rangle`. Σ-Intro does not need these congruences for a second component whose type is only convertible to $`B[a/x]`: if $`v:C`, $`C\equiv B[a/x]` and $`B[a/x]:\mathsf{U}_j`, the conversion rule gives $`v:B[a/x]`, and the third premise holds.

# 6.3 Projections and Computation
%%%
tag := "ch06-v2-s3"
number := false
%%%

*Definition 6.2 (Projections).* The two *projections* take a pair apart. They have the typing rules

$$`\dfrac{\Gamma\vdash p:\Sigma x{:}A.\,B}{\Gamma\vdash\mathsf{fst}\ p:A}\;\Sigma\textsf{-Fst}\qquad\dfrac{\Gamma\vdash p:\Sigma x{:}A.\,B}{\Gamma\vdash\mathsf{snd}\ p:B[\mathsf{fst}\ p/x]}\;\Sigma\textsf{-Snd}`

conversion contains the computation equations $`\mathsf{fst}\ \langle a,b\rangle\equiv a` and $`\mathsf{snd}\ \langle a,b\rangle\equiv b` and is a congruence for $`\mathsf{fst}` and $`\mathsf{snd}`, and execution is call by value, left before right:

$$`\dfrac{a\to_v a'}{\langle a,b\rangle\to_v\langle a',b\rangle}\;\textsf{Pair-L}\qquad\dfrac{v\ \text{value}\qquad b\to_v b'}{\langle v,b\rangle\to_v\langle v,b'\rangle}\;\textsf{Pair-R}`

$$`\dfrac{p\to_v p'}{\mathsf{fst}\ p\to_v\mathsf{fst}\ p'}\;\textsf{Fst-Arg}\qquad\dfrac{u\ \text{value}\qquad w\ \text{value}}{\mathsf{fst}\ \langle u,w\rangle\to_v u}\;\textsf{Fst-Pair}\qquad\dfrac{p\to_v p'}{\mathsf{snd}\ p\to_v\mathsf{snd}\ p'}\;\textsf{Snd-Arg}\qquad\dfrac{u\ \text{value}\qquad w\ \text{value}}{\mathsf{snd}\ \langle u,w\rangle\to_v w}\;\textsf{Snd-Pair}`

A pair of two values is itself a value. Types such as $`\Sigma x{:}A.\,B` are values too, as in Chapter 5.

Σ-Snd needs reading: if $`p` is an element of $`\Sigma x{:}A.\,B`, then $`\mathsf{snd}\ p` is an element of $`B`, with $`x` replaced by $`\mathsf{fst}\ p`. The second component of a packet has the type that the family gives for the first component *of the same packet*. In Π-Elim the caller supplies the argument; here nobody does, and the only first component that the second component is guaranteed to fit is the one stored next to it. The rule names that component by the expression $`\mathsf{fst}\ p`. The expression is not computed. When $`p` is a variable, as in the body of $`\mathsf{consume}`, nothing computes it, and $`B[\mathsf{fst}\ p/x]` stays an open type that mentions $`p`. Section 6.4 shows what breaks if the rule says $`B[b/x]` for some other $`b`.

The projection of a pair computes, and so does its type. If $`\langle a,v\rangle` is derived with $`v:B[a/x]`, Σ-Snd gives $`\mathsf{snd}\ \langle a,v\rangle` the type $`B[\mathsf{fst}\ \langle a,v\rangle/x]`. Writing the family as $`\lambda x.\,B`, this type converts to $`(\lambda x.\,B)\ (\mathsf{fst}\ \langle a,v\rangle)`, then by $`\mathsf{fst}\ \langle a,v\rangle\equiv a` and congruence of application to $`(\lambda x.\,B)\ a`, and by β to $`B[a/x]`, the type the component was given. The conversion rule also asks that the target $`B[a/x]` be a type, which Lemma 5.4 provides when $`x{:}A\vdash B:\mathsf{U}_j`. We use the equations in this direction, to simplify a type that mentions a projection of a pair:

*Example 6.3.* Take the packet $`\langle\mathsf{false},\mathsf{flip}\rangle`. Σ-Snd gives $`\mathsf{snd}\ \langle\mathsf{false},\mathsf{flip}\rangle` the type $`T(\mathsf{fst}\ \langle\mathsf{false},\mathsf{flip}\rangle)`. Congruence of the conditional with the equation for $`\mathsf{fst}` gives $`T(\mathsf{fst}\ \langle\mathsf{false},\mathsf{flip}\rangle)\equiv T(\mathsf{false})`, and Theorem 4.3 gives $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`, a type in $`\mathsf{U}_0`. So the second component of the packet can be applied to the signal $`\mathsf{true}`, although the expression $`\mathsf{fst}\ \langle\mathsf{false},\mathsf{flip}\rangle` is not a literal. The conversion is used inside a type, never by execution.

*Worked trace: projection substitution in de Bruijn syntax.* To see how self-referential projection typing works mechanically, trace `inst (T (.var 0)) (.fst p)` in two settings. Inside `Packet = .sigma .bool (T (.var 0))`, the family `B = T (.var 0)` is `.ite (.var 0) .bool (arr .bool .bool)`, whose `#0` refers to the pair's bound tag variable. First, in the open context `Packet :: Γ` where the variable `p` is `.var 0`, `Has.snd` computes `inst (T (.var 0)) (.fst (.var 0))`: simultaneous substitution replaces `#0` in the condition with `.fst (.var 0)` and leaves the closed branches `.bool` and `arr .bool .bool` unchanged, returning the open syntax tree `T (.fst (.var 0))`. Second, on the concrete pair `p = .pair (.lit false) flipBit` of Example 6.3, `Has.snd` still does *not* reduce the projection during rule application—it returns the unreduced substitution `T (.fst (.pair (.lit false) flipBit))`, and two explicit conversion steps (`Conv.ite .fstPair .refl .refl` followed by `T_false`) simplify that type to `arr .bool .bool`.

:::annotatedFormula
Anatomy of Dependent Pair Introduction and Second Projection

$$`\dfrac{\Gamma \vdash \Sigma x{:}A.\,B : \mathsf{U}_i \quad \overbrace{\Gamma \vdash a : A}^{\text{1. stored tag}} \quad \overbrace{\Gamma \vdash v : B[a/x]}^{\text{2. tag-specialized payload}}}{\Gamma \vdash \langle a, v \rangle : \Sigma x{:}A.\,B}\;\Sigma\textsf{-Intro} \qquad \dfrac{\Gamma \vdash p : \Sigma x{:}A.\,B}{\Gamma \vdash \mathsf{snd}\ p : \underbrace{B[\mathsf{fst}\ p/x]}_{\text{3. self-referential projection}}}\;\Sigma\textsf{-Snd}`

* *1 & 2. Tied introduction:* Pack the tag $`a : A` together with a payload $`v` checked against `inst B a` ($`B[a/x]`), locking the payload's type to its stored tag.
* *3. Self-referential second projection:* `Has.snd` assigns `snd p` the type `inst B (.fst p)` ($`B[\mathsf{fst}\ p/x]`), referring back to the *very same* pair's first projection rather than an arbitrary $`b : A`.
:::

*Table 6.1 (Non-dependent products vs object-language dependent pairs vs Lean structures).*

:::table +header
*
  * Feature
  * Non-dependent product
  * Object-language `Σ` (Chapter 6)
  * Lean `Sigma` / `structure`
*
  * Type syntax
  * $`A \times B` (`x` unused in `B`)
  * $`\Sigma x{:}A.\,B` (`E.sigma A B`)
  * `(x : A) × B x` / `structure`
*
  * Second projection type
  * Fixed type $`B`
  * $`B[\mathsf{fst}\ p/x]` (`inst B (.fst p)`)
  * `B p.1`
*
  * Primary elimination
  * Projections `fst`, `snd`
  * Projections `E.fst`, `E.snd`
  * Pattern matching or `.1`, `.2`
*
  * Surjective pairing (`η`)
  * Not assumed
  * Absent (`p ≢ ⟨fst p, snd p⟩`)
  * Definitional (`rfl` proves `p = ⟨p.1, p.2⟩`)
:::

# 6.4 Hand Derivation: Consuming a Packet
%%%
tag := "ch06-v2-s4"
number := false
%%%

*Example 6.4.* The input line $`m` of Chapter 1 computes to $`\mathsf{true}`. We derive $`\vdash\langle m,\mathsf{read}\ m\rangle:\mathsf{Packet}`. The first premise of Σ-Intro is $`\vdash\mathsf{Packet}:\mathsf{U}_0`, by Σ-Form with $`\mathsf{Bool}:\mathsf{U}_0` and $`b{:}\mathsf{Bool}\vdash T(b):\mathsf{U}_0` (Theorem 4.3). The second is $`\vdash m:\mathsf{Bool}`. The third asks for an element of the type that the family $`T(b)` gives for $`m`, which is $`T(b)[m/b]=T(m)`. Theorem 5.3 gives exactly this: $`\vdash\mathsf{read}\ m:T(m)`.

$$`\dfrac{\vdash\mathsf{Packet}:\mathsf{U}_0\qquad\vdash m:\mathsf{Bool}\qquad\vdash\mathsf{read}\ m:T(m)}{\vdash\langle m,\mathsf{read}\ m\rangle:\mathsf{Packet}}\;\Sigma\textsf{-Intro}`

No conversion was needed. The reply was typed by the call that produced it, and Σ-Intro is the point where the reply and its mode are tied together. Its type is convertible to $`\mathsf{Bool}`, since $`T(m)\equiv T(\mathsf{true})\equiv\mathsf{Bool}`, but inside the packet it keeps the type $`T(m)`, which says which mode it belongs to.

Why does Σ-Snd insist on the stored component? A rule that did not would be easier to state, and an author who thinks of non-dependent products might add it:

$$`\dfrac{\Gamma\vdash p:\Sigma x{:}A.\,B\qquad\Gamma\vdash b:A}{\Gamma\vdash\mathsf{snd}\ p:B[b/x]}\;\textsf{Snd-Any}`

In a non-dependent product, where $`B[b/x]=B`, the two rules have the same conclusion, and every derivation of the correct system is still a derivation. For a dependent family the new rule lets us choose the mode of the reply. Consider $`\langle\mathsf{true},\mathsf{true}\rangle`, a packet by Σ-Intro, since $`\mathsf{true}:T(\mathsf{true})\equiv\mathsf{Bool}`. Snd-Any with $`b=\mathsf{false}` gives $`\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle` the type $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`, so the reply may be applied to the signal $`\mathsf{true}`, and the call has the type $`\mathsf{Bool}`. Execution disagrees:

$$`(\mathsf{snd}\ \langle\mathsf{true},\mathsf{true}\rangle)\ \mathsf{true}\ \to_v\ \mathsf{true}\ \mathsf{true}`

The term $`\mathsf{true}\ \mathsf{true}` is not a value and no rule applies, the stuck term of Chapter 3 and Section 5.7. The packet says that its reply is a Boolean, and the mistaken rule let a caller read that reply as a function.

As in Section 5.7, the mistaken rule is added beside the correct one, so that every correct derivation survives: the companion file `DTBook/Demo/Ch06.lean` defines `HasBadSnd`, a copy of `Has` with the extra rule, and `ofHas` sends each derivation of `Has` to the copy. Section 6.5 derives the stuck call in it. This shows that the mistaken rule breaks the link between types and execution, not that the correct rules keep it, which would be the safety theorem of Section 5.10.

*Theorem 6.3 (Type of the consumer).* For every context $`\Gamma`, $`\Gamma\vdash\mathsf{consume}:\mathsf{Packet}\to\mathsf{Bool}`.

*Proof strategy.* Choose the eliminator motive $`F(z) = T(z) \to \mathsf{Bool}` so that eliminating the first projection `fst p : Bool` produces a handler of type $`T(\mathsf{fst}\ p) \to \mathsf{Bool}` whose domain syntactically matches the second projection's type `snd p : T(fst p)`.

*Proof.* Write $`F` for the family $`T(z)\to\mathsf{Bool}`, so that $`\mathsf{consume}=\lambda p.\,(\mathsf{case}\ \mathsf{fst}\ p\ \mathsf{return}\ z.F\ \mathsf{of}\ \mathsf{true}\Rightarrow\lambda x.\,x\mid\mathsf{false}\Rightarrow\lambda g.\,g\ \mathsf{true})\ (\mathsf{snd}\ p)`.

(1) The type. $`\Gamma\vdash\mathsf{Packet}:\mathsf{U}_0` by Σ-Form as in Example 6.4, and $`\mathsf{Bool}:\mathsf{U}_0`, so Π-Form gives $`\Gamma\vdash\mathsf{Packet}\to\mathsf{Bool}:\mathsf{U}_0`. In $`\Gamma,p{:}\mathsf{Packet}` the family is a type for every $`z`: in $`\Gamma,p{:}\mathsf{Packet},z{:}\mathsf{Bool}` the derivation of Theorem 4.3 gives $`T(z):\mathsf{U}_0`, and Π-Form gives $`F:\mathsf{U}_0`. That derivation needs no assumption on the context: the condition $`z` is a Boolean by Var, and the two branches $`\mathsf{Bool}` and $`\mathsf{Bool}\to\mathsf{Bool}` are in $`\mathsf{U}_0` by Bool-Form and Π-Form.

(2) The branches, in $`\Gamma,p{:}\mathsf{Packet}`. The branch for $`\mathsf{true}` is checked against $`F[\mathsf{true}/z]=T(\mathsf{true})\to\mathsf{Bool}`. In the context extended by $`x{:}T(\mathsf{true})` the variable has the type $`T(\mathsf{true})`, which converts to $`\mathsf{Bool}` by Theorem 4.3, so the conversion rule, whose target $`\mathsf{Bool}:\mathsf{U}_0` is a type, gives $`x:\mathsf{Bool}`, and Π-Intro, whose first premise is $`T(\mathsf{true})\to\mathsf{Bool}:\mathsf{U}_0` by Π-Form, gives $`\lambda x.\,x:T(\mathsf{true})\to\mathsf{Bool}`. The branch for $`\mathsf{false}` is checked against $`T(\mathsf{false})\to\mathsf{Bool}`. In the context extended by $`g{:}T(\mathsf{false})` the conversion $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}` gives $`g:\mathsf{Bool}\to\mathsf{Bool}`, Π-Elim with $`\mathsf{true}:\mathsf{Bool}` gives $`g\ \mathsf{true}:\mathsf{Bool}`, and Π-Intro closes the branch, with $`T(\mathsf{false})\to\mathsf{Bool}:\mathsf{U}_0` as its first premise and $`\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0` as the target of the conversion. The two conversions use different computation rules of the conditional.

(3) The function. The variable rule gives $`p:\mathsf{Packet}`, so $`\mathsf{fst}\ p:\mathsf{Bool}` by Σ-Fst, and Bool-Elim with the family and branches above gives the case the type $`F[\mathsf{fst}\ p/z]=T(\mathsf{fst}\ p)\to\mathsf{Bool}`.

(4) The argument. Σ-Snd gives $`\mathsf{snd}\ p:T(b)[\mathsf{fst}\ p/b]=T(\mathsf{fst}\ p)`.

(5) The body. The domain of the function in (3) and the type of the argument in (4) are the same expression $`T(\mathsf{fst}\ p)`, so Π-Elim gives the body the type $`\mathsf{Bool}`, and Π-Intro with (1) gives $`\Gamma\vdash\mathsf{consume}:\mathsf{Packet}\to\mathsf{Bool}`.

$$`\dfrac{\Gamma,p{:}\mathsf{Packet}\vdash\mathsf{case}\ \mathsf{fst}\ p\ \cdots:T(\mathsf{fst}\ p)\to\mathsf{Bool}\qquad\Gamma,p{:}\mathsf{Packet}\vdash\mathsf{snd}\ p:T(\mathsf{fst}\ p)}{\Gamma,p{:}\mathsf{Packet}\vdash(\mathsf{case}\ \mathsf{fst}\ p\ \cdots)\ (\mathsf{snd}\ p):\mathsf{Bool}}\;\Pi\textsf{-Elim}`

The sketch rests on one fact: the same expression $`\mathsf{fst}\ p` is the argument of $`T` in the domain of the function in (3) and in the type of the argument in (4), and this is what makes Π-Elim applicable. Snd-Any leaves this obligation as it is; the damage it does is to other terms, such as the stuck call above, which it types as a separate application. $`\square`

The theorem is stated for every context, as Theorem 5.3 was, and with the same caveat: the judgment does not check that $`\Gamma` is well formed. Combined with Example 6.4 it gives $`\vdash\mathsf{consume}\ \langle m,\mathsf{read}\ m\rangle:\mathsf{Bool}`, by Π-Elim with $`\mathsf{Packet}\to\mathsf{Bool}`, whose codomain does not mention its variable.

:::figureDiagram "ch06-sigma-packet"
In `Packet = Σ(b : Bool), T(b)`, `consume` branches on `fst p` with motive `z. T(z) → Bool` so the selected handler's domain `T(fst p)` matches `snd p : T(fst p)` directly.
:::

*Common pitfall: why direct branching on the first projection fails without a function motive.* Learners coming from simply typed languages often try to write the packet consumer directly as $`\lambda p.\,\mathsf{if}\ (\mathsf{fst}\ p)\ \mathsf{then}\ (\mathsf{snd}\ p)\ \mathsf{else}\ (\mathsf{snd}\ p)\ \mathsf{true}`, or with the dependent eliminator at a constant return motive $`z.\mathsf{Bool}`:

$$`\lambda p.\,\mathsf{case}\ (\mathsf{fst}\ p)\ \mathsf{return}\ z.\mathsf{Bool}\ \mathsf{of}\ \mathsf{true}\Rightarrow \mathsf{snd}\ p \mid \mathsf{false}\Rightarrow (\mathsf{snd}\ p)\ \mathsf{true}`

Both versions fail to typecheck in $`\Gamma, p{:}\mathsf{Packet}` for the same structural reason. In `Bool-Elim`, specializing the return motive $`z.P` at $`\mathsf{true}` and $`\mathsf{false}` substitutes literals for $`z` *only inside $`P`*—it does not rewrite occurrences of $`\mathsf{fst}\ p` inside the surrounding context or inside the branch expressions themselves! Inside both branches, $`p` remains an open variable of type $`\mathsf{Packet}`, so `Σ-Snd` still assigns $`\mathsf{snd}\ p` the unreduced open type $`T(\mathsf{fst}\ p)`. In the $`\mathsf{true}` branch, $`\mathsf{snd}\ p : T(\mathsf{fst}\ p)` cannot be converted to the expected $`P[\mathsf{true}/z] = \mathsf{Bool}` because $`\mathsf{fst}\ p` is neutral; in the $`\mathsf{false}` branch, $`(\mathsf{snd}\ p)\ \mathsf{true}` cannot even apply `Π-Elim` because $`T(\mathsf{fst}\ p)` is not convertible to $`\mathsf{Bool}\to\mathsf{Bool}`. Theorem 6.3 resolves this deadlock via the *convoy pattern*: lift the motive to the function family $`F(z) = T(z)\to\mathsf{Bool}` so that each branch abstracts a *fresh* payload parameter ($`x : T(\mathsf{true})` or $`g : T(\mathsf{false})`, whose types *do* compute!) before applying the resulting handler of type $`F[\mathsf{fst}\ p/z] = T(\mathsf{fst}\ p)\to\mathsf{Bool}` outside the eliminator to $`\mathsf{snd}\ p : T(\mathsf{fst}\ p)`.

# 6.5 The Lean Encoding and Lean's Σ
%%%
tag := "ch06-v2-s5"
number := false
%%%

The rules of Sections 6.2 and 6.3 are constructors of the shared `Has`, `Conv`, `Step` and `Value`. As in Section 5.5, each typing rule is an `example` that is the constructor itself, and so are a few computation rules.

```lean
namespace Dep

example (hA : Has Γ A (.univ i))
    (hB : Has (A :: Γ) B (.univ j)) :
    Has Γ (.sigma A B) (.univ (max i j)) :=
  Has.sigma hA hB

example (hS : Has Γ (.sigma A B) (.univ i))
    (ha : Has Γ a A) (hb : Has Γ b (inst B a)) :
    Has Γ (.pair a b) (.sigma A B) :=
  Has.pair hS ha hb

example (hp : Has Γ p (.sigma A B)) : Has Γ (.fst p) A :=
  Has.fst hp

example (hp : Has Γ p (.sigma A B)) :
    Has Γ (.snd p) (inst B (.fst p)) :=
  Has.snd hp

example : Conv (.fst (.pair a b)) a := .fstPair

example : Conv (.snd (.pair a b)) b := .sndPair

example (ha : Value a) (hb : Value b) :
    Step (.fst (.pair a b)) a :=
  .fstPair ha hb
```

As in `Has.pi`, the family of `.sigma A B` is checked in `A :: Γ`. In `Has.pair` the type `inst B a` of the second component is computed by the substitution of Π-Elim, and the first premise is the formation of the whole Σ-type. In `Has.snd` the conclusion `inst B (.fst p)` instantiates the family at the expression `.fst p`, which is not evaluated. `Conv.fstPair` and `Step.fstPair` are different constructors of different types; the expected type decides which one the dot notation means.

The consumer in de Bruijn notation uses the shared `T` and the arrow `arr` of Chapter 4. The family under the eliminator binds $`z` as `#0`, so $`T(z)\to\mathsf{Bool}` is `arr (T (.var 0)) .bool`; in the body, `#0` is the packet $`p`:

```lean
def consume : E :=
  .lam (.app
    (.elim (arr (T (.var 0)) .bool) (.fst (.var 0))
      (.lam (.var 0)) (.lam (.app (.var 0) (.lit true))))
    (.snd (.var 0)))
```

Lean confirms by direct evaluation of `inst` and `decide` why the convoy motive aligns syntactically with `Has.snd` while the unreduced projection type differs from `.bool`:

```lean -keep
example : inst (T (.var 0)) (.fst (.var 0)) =
    T (.fst (.var 0)) := rfl

example : inst (arr (T (.var 0)) .bool) (.fst (.var 0)) =
    arr (T (.fst (.var 0))) .bool := rfl

example : T (.fst (.var 0)) ≠ .bool := by decide
```

The proof of Theorem 6.3 is the five parts of the paper proof, as a `have` chain. `arrTyped` and `family` are part (1), `onTrue` and `onFalse` are part (2), `fn` is part (3) and `arg` is part (4). The final `exact` is part (5).

```lean
theorem consume_typed :
    Has Γ consume (arr Packet .bool) := by
  have arrTyped : Has Γ (arr Packet .bool) (.univ 0) :=
    Has.pi (i := 0) (j := 0) Packet_typed .bool
  have family : Has (.bool :: Packet :: Γ)
      (arr (T (.var 0)) .bool) (.univ 0) :=
    Has.pi (i := 0) (j := 0) (T_typed (.var .here)) .bool
  have onTrue : Has (Packet :: Γ) (.lam (.var 0))
      (inst (arr (T (.var 0)) .bool) (.lit true)) := by
    have hP : Has (Packet :: Γ) (arr (T (.lit true)) .bool)
        (.univ 0) :=
      Has.pi (i := 0) (j := 0) (T_typed .lit) .bool
    exact .lam hP (.conv (.var .here) T_true .bool)
  have onFalse : Has (Packet :: Γ)
      (.lam (.app (.var 0) (.lit true)))
      (inst (arr (T (.var 0)) .bool) (.lit false)) := by
    have hP : Has (Packet :: Γ) (arr (T (.lit false)) .bool)
        (.univ 0) :=
      Has.pi (i := 0) (j := 0) (T_typed .lit) .bool
    exact .lam hP (.app (B := .bool)
      (.conv (.var .here) T_false arr_bool_typed) .lit)
  have fn : Has (Packet :: Γ)
      (.elim (arr (T (.var 0)) .bool) (.fst (.var 0))
        (.lam (.var 0)) (.lam (.app (.var 0) (.lit true))))
      (arr (T (.fst (.var 0))) .bool) :=
    .elim family (.fst (.var .here)) onTrue onFalse
  have arg : Has (Packet :: Γ) (.snd (.var 0))
      (T (.fst (.var 0))) :=
    .snd (B := T (.var 0)) (.var .here)
  exact .lam arrTyped (.app fn arg)
```

In `onTrue` Lean accepts the variable's type `ren Nat.succ (T (.lit true))` as `T (.lit true)` by computing, and the object-language conversion is `T_true`. In `arg` the named argument `(B := T (.var 0))` fixes the family, because Lean cannot recover `B` from `inst B (.fst p) = T (.fst p)` (Section 5.8). The domain of `fn` and the type of `arg` are the same tree `T (.fst (.var 0))`, which is the point of the paper proof; the whole type of `fn` is the arrow from that domain to `.bool`. The packet of Example 6.4 and the call of the consumer on it use `read` and `readerAt` of Chapter 5, so their block is marked `-keep` and the standalone sheet files, which do not contain Chapter 5, leave it out:

```lean -keep
theorem packet_m_typed :
    Has [] (.pair m (.app read m)) Packet := by
  have hm : Has [] (.app read m) (inst (T (.var 0)) m) :=
    readerAt m_typed
  exact .pair Packet_typed m_typed hm

example :
    Has [] (.app consume (.pair m (.app read m))) .bool :=
  .app (B := .bool) consume_typed packet_m_typed
```

Lean accepts `readerAt m_typed` at `inst (T (.var 0)) m` because `inst` computes that expression to `T m`. The repair of Example 6.3 needs nothing from Chapter 5; its conversion argument is a `.trans` chain of the congruence of the conditional with `Conv.fstPair` and then `T_false`:

```lean
example : Has [] (.snd (.pair (.lit false) flipBit))
    (arr .bool .bool) :=
  .conv (.snd (A := .bool) (B := T (.var 0))
    (.pair Packet_typed .lit
      (.conv flipBit_typed (.symm T_false) (T_typed .lit))))
    (.trans (.ite .fstPair .refl .refl) T_false)
    arr_bool_typed
```

The execution of Example 6.1 is a step sequence, as in Section 5.6 (Exercise 6.1 asks for a packet whose reply is already computed). `.pairR` lifts the call of the reader into the pair, and `.lit` proves that the left component is a value:

```lean -keep
theorem consume_true :
    Steps (.app consume
      (.pair (.lit true) (.app read (.lit true))))
      (.lit true) :=
  .head (.appArg .lam (.pairR .lit (.beta .lit)))
   (.head (.appArg .lam (.pairR .lit .elimTrue))
    (.head (.beta (.pair .lit .lit))
     (.head (.appFun (.elimCond (.fstPair .lit .lit)))
      (.head (.appFun .elimTrue)
       (.head (.appArg .lam (.sndPair .lit .lit))
        (.head (.beta .lit) .refl))))))
```

In `.beta (.pair .lit .lit)` the argument proves by `Value.pair` that the packet is a value. The failure of Section 6.4 uses the companion file: the pair $`\langle\mathsf{true},\mathsf{true}\rangle` is a packet, and the mistaken rule `sndAny` gives its second projection the type $`T(\mathsf{false})`.

```lean
def pairTT : E := .pair (.lit true) (.lit true)

theorem pairTT_typed : Has Γ pairTT Packet :=
  .pair Packet_typed .lit
    (.conv .lit (.symm T_true) (T_typed .lit))

namespace BadSnd

def stuckSnd : E := .app (.snd pairTT) (.lit true)

theorem snd_bad :
    HasBadSnd Γ (.snd pairTT) (T (.lit false)) :=
  .sndAny (ofHas pairTT_typed) .lit

theorem stuckSnd_typed : HasBadSnd [] stuckSnd .bool := by
  have h : HasBadSnd [] (.snd pairTT) (arr .bool .bool) :=
    .conv snd_bad T_false (ofHas arr_bool_typed)
  exact .app (B := .bool) h .lit

theorem stuckSnd_runs :
    Steps stuckSnd (.app (.lit true) (.lit true)) :=
  .head (.appFun (.sndPair .lit .lit)) .refl

end BadSnd

end Dep
```

The argument `.lit` of `sndAny` is the term $`\mathsf{false}:\mathsf{Bool}`, the first component we chose. The final term is the stuck term of Section 5.7, for which `BadApp.stuck_not_value` and `BadApp.stuck_no_step` show that it is not a value and takes no step. The derivation lives in the copy `HasBadSnd`, not in `Has`.

:::disclosure
Lean 4 formalization · `Dep.BadSnd.ofHas`

The companion module `DTBook.Demo.Ch06` formalizes `HasBadSnd` with the unsound `sndAny` projection rule and embeds every valid `Has` derivation via `ofHas` to isolate the counterexample. [View full proof](lean/Ch06.html#ofHas).
:::

Lean is itself dependently typed and has this construct. The block below lives outside `Dep` and uses Lean's `Bool`, the `T` and `read` of Section 5.5, and Lean's `Sigma`. The type `(b : Bool) × T b` stands for `Sigma (fun b => T b)`, a structure with a first field and a second field whose type mentions the first, beside the dependent function type `(b : Bool) → T b`. The pair is written with the anonymous constructor `⟨a, v⟩`, and the fields are `.1` and `.2` (their names are `fst` and `snd`). When the second type does not mention `b`, the usual product `Bool × Nat` (`Prod`) has the same two fields:

```lean -keep
namespace LeanSide

def consume : ((b : Bool) × T b) → Bool
  | ⟨true, x⟩ => x
  | ⟨false, g⟩ => g true

example : consume ⟨true, read true⟩ = true := rfl

example : consume ⟨false, read false⟩ = false := rfl

example (p : (b : Bool) × T b) : T p.1 := p.2

end LeanSide
```

The function pattern-matches on the pair and, in the same pattern, on the stored mode, so the branches see `x : T true` and `g : T false`. Lean computes `T true` to `Bool` and `T false` to `Bool → Bool` by unfolding, as in Section 5.5, so `x` can be returned as a Boolean and `g` can be applied. The object language has no pattern matching: its `consume` projects, and the case on `fst p` selects the function. The last example is Σ-Snd: the type of `p.2` is `T p.1`.

Lean declares `Sigma` itself as a `structure`, an inductive type with one constructor and named fields. Writing the packet as a structure of our own gives the fields meaningful names:

```lean -keep
namespace LeanSide

structure Reply where
  mode : Bool
  answer : T mode

example (r : Reply) : T r.mode := r.answer

example (r : Reply) : r = ⟨r.mode, r.answer⟩ := rfl

end LeanSide
```

The type of the second field mentions the first by its name, `mode`, as in Σ. A structure has the *η rule*: a value is definitionally equal to the constructor applied to its fields, so the last example is `rfl`, and the same holds for `Sigma` with `p = ⟨p.1, p.2⟩`. Section 6.6 shows that this is not so for the pairs of the object language.

When the second component is a proof, we get a subtype. The type `{x : A // P x}` is a structure with a value `val : A` and a proof `property : P val`; the second component is a proposition, so the program cannot compute with it, and Lean treats any two proofs of the same proposition as equal (proof irrelevance, Section 4.8):

```lean
example : { b : Bool // b = true } := ⟨true, rfl⟩

example (x : { b : Bool // b = true }) : x.1 = true := x.2
```

The first example builds an element, the value `true` with a proof of `true = true`; the second extracts the proof.

# 6.6 Execution Order and a Trap
%%%
tag := "ch06-v2-s6"
number := false
%%%

The execution rules of Section 6.3 fix an order: a pair evaluates its left component, then its right component, and a projection or the consumer evaluates its pair argument before using it. For $`\langle m,\mathsf{read}\ m\rangle` the left component takes a step by Pair-L, to $`\langle\mathsf{true},\mathsf{read}\ m\rangle`, and the right component takes its three steps afterwards, by Pair-R, App-Arg, β and Case-True:

$$`\langle m,\mathsf{read}\ m\rangle\ \to_v\ \langle\mathsf{true},\mathsf{read}\ m\rangle\ \to_v\ \langle\mathsf{true},\mathsf{read}\ \mathsf{true}\rangle\ \to_v\ \langle\mathsf{true},\mathsf{case}\ \mathsf{true}\ \cdots\rangle\ \to_v\ \langle\mathsf{true},\mathsf{true}\rangle`

The first step changes the first component, and with it the type that the second component must have: it was $`T(m)`, and it is now $`T(\mathsf{true})`. The second component $`\mathsf{read}\ m` has the type $`T(m)`, and Σ-Intro for $`\langle\mathsf{true},\mathsf{read}\ m\rangle` asks for $`T(b)[\mathsf{true}/b]=T(\mathsf{true})`; the conversion rule bridges them with $`T(m)\equiv T(\mathsf{true})` (Chapter 4). The case Pair-L of a preservation theorem for Σ needs exactly this conversion; the other steps of the consumer need their own checks against the premises of the rules they use. The following checks the intermediate packet in Lean, by the conversion `T_m`:

```lean -keep
namespace Dep

theorem pair_step_typed :
    Has [] (.pair (.lit true) (.app read m)) Packet := by
  have h : Has [] (.app read m) (T m) := readerAt m_typed
  have hT : Has [] (T (.lit true)) (.univ 0) := T_typed .lit
  exact .pair Packet_typed .lit (.conv h T_m hT)

end Dep
```

The consumer of $`\langle m,\mathsf{read}\ m\rangle` runs in nine steps, four in the pair and five in the consumer; $`m` is computed twice, since both components mention it (Exercise 6.1 runs a variant whose reply is already a literal).

*Trap: Lean's η is not the book's η.* Section 6.5 showed that in Lean $`p=\langle p.1,p.2\rangle` holds by `rfl` for every $`p`, even for a variable. The conversion of this book has no rule that replaces $`p` itself by the rebuilt pair $`\langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle`. Its computation rules for pairs, $`\mathsf{fst}\ \langle a,b\rangle\equiv a` and $`\mathsf{snd}\ \langle a,b\rangle\equiv b`, apply only when the term is a pair. Each projection of the rebuilt pair does convert: $`\mathsf{fst}\ \langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle\equiv\mathsf{fst}\ p`, so $`T(\mathsf{fst}\ p)\equiv T(\mathsf{fst}\ \langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle)` by congruence of the conditional. What is missing is a rule for $`p` itself, so in an arbitrary type we may not replace $`p` by the rebuilt pair. Chapter 7's identity type can state the equation $`p=\langle\mathsf{fst}\ p,\mathsf{snd}\ p\rangle`; $`\mathsf{refl}\ p` does not prove it here. That no chain of conversions relates $`p` to the rebuilt pair is a statement about all derivations, which needs properties of conversion, such as confluence, that this book does not prove. Lean confirms the two positive facts and that the two syntax trees differ:

```lean
namespace Dep

example :
    Conv (T (.fst (.var 0)))
      (T (.fst (.pair (.fst (.var 0)) (.snd (.var 0))))) :=
  .ite (.symm .fstPair) .refl .refl

example :
    E.var 0 ≠ E.pair (.fst (.var 0)) (.snd (.var 0)) := by
  decide

end Dep
```

# 6.7 An Application: Lists with Their Length
%%%
tag := "ch06-v2-s7"
number := false
%%%

A mode with two values is the smallest case; a tag may be a number. In Lean, `Vector α n` is the type of sequences of exactly `n` elements, so the length is a value in the type, as in Hitchhiker's Guide §5.10, where `Vec α n` is the standard example of a type that depends on a term. A vector literal is written `#v[a, b]`. A vector of length 3 and one of length 4 have different types, so a list whose elements all have one fixed vector type cannot contain both; the pair of a length and a vector of that length is one type for both:

```lean
namespace LeanPairs

def row3 : Vector Nat 3 := #v[11, 23, 47]

def row4 : Vector Nat 4 := row3.push 59

def rows : List ((n : Nat) × Vector Nat n) :=
  [⟨3, row3⟩, ⟨4, row4⟩]

example :
    (⟨2, #v[5, 8]⟩ : (n : Nat) × Vector Nat n).2.toList =
      [5, 8] := rfl
```

The first component of an element of `(n : Nat) × Vector Nat n` is the tag, and it takes every natural number as a value instead of the two Booleans of $`\mathsf{Packet}`. The consumer for this tag is a function that matches on the number, as `consume` matched on the Boolean:

```lean
def lastOf : ((n : Nat) × Vector Nat n) → Option Nat
  | ⟨0, _⟩ => none
  | ⟨n + 1, v⟩ => some (v.get ⟨n, Nat.lt_succ_self n⟩)

example : lastOf ⟨3, row3⟩ = some 47 := rfl

example : lastOf ⟨4, row4⟩ = some 59 := rfl

example : lastOf ⟨0, #v[]⟩ = none := rfl
```

In the second branch the pattern fixes the length as `n + 1`, so the position `⟨n, _⟩` of type `Fin (n + 1)` is the last one, and `Nat.lt_succ_self n : n < n + 1` is its second component. A `Fin n` is itself a pair of this kind: a structure with a number `val` and a proof `isLt` that it is below `n`, the same two fields as the subtype of Section 6.5. Homework 6.7 uses it for a checked lookup.

```lean
example (i : Fin 3) : i.val < 3 := i.isLt

example (i : Fin 3) : i = ⟨i.val, i.isLt⟩ := rfl

end LeanPairs
```

A `Fin 3` has three elements, so `Fin n` bounds an index by the length in its type. The dependent pair is the same construct for two modes and for every length. What changes is the number of cases a consumer needs: the consumer of Section 6.3 has one branch for each of its two tags, while `lastOf` treats infinitely many tags by two cases, `0` and `n + 1`.

For a count-indexed type in the object language, see [Section 10.4](chapter-10/index.html#ch10-v2-s4).

# 6.8 Edge Cases and Limits
%%%
tag := "ch06-v2-s8"
number := false
%%%

The first limit is the one that motivates Chapter 7. A consumer works for a packet of any mode, but two modes that are equal under different names cannot exchange their replies. Take two Boolean variables $`b` and $`c` that we know to agree. An answer $`r:T(b)` does not have the type $`T(c)`: neither computation equation of the conditional applies to a variable, so the rules give no conversion between $`T(b)` and $`T(c)` (that none exists is a statement about all derivations, which we do not prove), and Σ-Intro cannot accept $`r` as the reply of $`\langle c,r\rangle:\mathsf{Packet}`, whereas $`\langle b,r\rangle` is fine. Moving $`r` along the equality of $`b` and $`c` needs evidence and a function that uses it, which Chapter 7 builds.

The following cases test the definitions at their edges.

*A first component that is an open variable.* In the context $`c{:}\mathsf{Bool}` the pair $`\langle c,\mathsf{read}\ c\rangle` is a packet: $`\mathsf{read}\ c:T(c)=T(b)[c/b]`, and Σ-Intro applies. Theorem 6.3 gives $`\mathsf{consume}\ \langle c,\mathsf{read}\ c\rangle:\mathsf{Bool}`. But the call cannot run. App-Arg needs the packet to take a step, and none applies: Pair-L needs a step of $`c`, which has none, and Pair-R needs $`c` to be a value, which a variable is not. So β never starts, and the projection and the case of the body are never reached (the case on a variable has no rule either, Section 5.9). Typing for open terms does not promise execution.

*A non-dependent Σ is a product.* If $`x` does not occur in $`B`, the family is the codomain raised by one index, as for the arrow of Chapter 5, and Σ-Snd specializes: instantiating the raised family at $`\mathsf{fst}\ p` returns $`B` (the law `inst_ren_succ`, Section 5.9), so $`\mathsf{snd}\ p` has the type $`B`. The pair $`\langle\mathsf{true},\mathsf{flip}\rangle` is an element of $`\Sigma x{:}\mathsf{Bool}.\,(\mathsf{Bool}\to\mathsf{Bool})`, an ordinary product.

*The pair $`\langle\mathsf{true},\mathsf{flip}\rangle` is not introduced as a packet.* For $`\Sigma b{:}\mathsf{Bool}.\,T(b)`, Σ-Intro asks for $`\mathsf{flip}:T(\mathsf{true})`. We know $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}` and $`T(\mathsf{true})\equiv\mathsf{Bool}`, so the direct derivation would need $`\mathsf{Bool}\to\mathsf{Bool}\equiv\mathsf{Bool}`, which no computation rule provides. That no derivation exists at all is a negative statement. It needs inversion for pairs and abstractions, since a derivation may end in conversions, and the separation of $`\mathsf{Bool}\to\mathsf{Bool}` from $`\mathsf{Bool}` under conversion; both are outside this chapter. What we can check is the two pairs that are derivable, one in the product with the arrow and one in $`\mathsf{Packet}`, with $`\mathsf{false}` as the mode:

```lean
namespace Dep

example : Has [] (.pair (.lit true) flipBit)
    (.sigma .bool (arr .bool .bool)) :=
  .pair (Has.sigma (i := 0) (j := 0) .bool arr_bool_typed)
    .lit flipBit_typed

example : Has [] (.pair (.lit false) flipBit) Packet :=
  .pair Packet_typed .lit
    (.conv flipBit_typed (.symm T_false) (T_typed .lit))

end Dep
```

Several matters are beyond this chapter. We take projections as the elimination of Σ, so that the type of $`\mathsf{snd}\ p` mentions the whole of $`p`. Mimram's §8.3.4 eliminates pairs by pattern matching instead, with the construct $`\mathsf{unpair}` whose motive may depend on the pair, and adds the η rule as a uniqueness rule. Projections can be defined from that eliminator, whereas defining the eliminator from projections uses the η rule; we carry out neither. Aspinall and Hofmann's §2.5 “Dependent Sum Types” (p. 61), in the chapter “Dependent Types” of _Advanced Topics in Types and Programming Languages_ (MIT Press, 2005), treats the dependent sum in a larger system. Nor do we prove that the correct rules keep execution and typing together; that is the safety theorem that Section 5.10 left open, and Pair-L adds to it the conversion $`T(m)\equiv T(\mathsf{true})` of Section 6.6.

::::proofExercise
*Board Exercise 6.1 (Preservation across `Pair-L`).* Suppose $`\vdash \langle a, v \rangle : \Sigma x{:}A.\,B` was introduced by `Σ-Intro` and the first component steps $`a \to_v a'`. Show how to re-derive $`\vdash \langle a', v \rangle : \Sigma x{:}A.\,B` assuming every execution step implies conversion ($`a \equiv a'`) and family instantiation respects conversion ($`B[a/x] \equiv B[a'/x]`).

:::disclosure
Proof outline

1. Inversion on `Σ-Intro` gives $`\vdash \Sigma x{:}A.\,B : \mathsf{U}_i` (with $`x{:}A \vdash B : \mathsf{U}_j`), $`\vdash a : A`, and $`\vdash v : B[a/x]`.
2. Preservation on the first component gives $`\vdash a' : A`, and Dependent Substitution (Lemma 5.4, `Has.inst_type`) yields the universe guard $`\vdash B[a'/x] : \mathsf{U}_j`.
3. Because $`a \to_v a'` implies $`a \equiv a'`, family congruence gives $`B[a/x] \equiv B[a'/x]`. Applying `Has.conv` transports $`v : B[a/x]` to $`v : B[a'/x]`, allowing `Σ-Intro` to reassemble $`\vdash \langle a', v \rangle : \Sigma x{:}A.\,B`.
:::
::::

# 6.9 New Lean Constructs in This Chapter
%%%
tag := "ch06-v2-s9"
number := false
%%%

Later chapters use these constructs without further explanation.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `(b : Bool) × T b`
  * Lean's dependent pair type, `Sigma (fun b => T b)`; the product `Bool × Nat` is the case without dependence.
  * 6.5
*
  * `⟨a, v⟩`
  * Anonymous constructor: builds a pair from `a` and a component of the family at `a`.
  * 6.5
*
  * `p.1`, `p.2`
  * The two fields of a pair; `p.2 : T p.1`.
  * 6.5
*
  * `structure S where …`
  * A one-constructor inductive type with named fields; a later field's type may mention an earlier field; η holds.
  * 6.5
*
  * `{ x : A // P x }`
  * Subtype: a value of `A` with a proof that it satisfies `P`.
  * 6.5
*
  * `Vector α n`, `Fin n`
  * Sequences of length exactly `n`, and numbers below `n` with their proof.
  * 6.7
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.

The rules follow Samuel Mimram's _Program = Proof_, [§8.3.4 “Dependent sums”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=395), pp. 395–396, whose pairs are eliminated by a pattern-matching construct; our projections follow the Agda definitions of [§6.5.8 “Σ-types”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=312), p. 312, where the second projection has the type $`B\ (\mathsf{proj}_1\ s)`.
