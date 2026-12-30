import VersoManual
import DTBook.Disclosure
import DTBook.Demo.Ch08
import DTBook.Ch07
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Bidirectional Type Checking" =>
%%%
tag := "ch08"
file := "chapter-08"
number := false
%%%

:::chapterGuide
*In this chapter.* Split typing into synthesis and checking, add type annotations and fueled head reduction with conversion certificates, and run the checker on the signal reader.

*Prerequisites.* Part 2 (Chapters 4–7: conversion, dependent functions, dependent pairs, and identity).

*Next.* Chapter 9 proves that every successful answer of this checker yields a well-formed context and a typing derivation.
:::

*Lean 4* · [DTBook.Demo.Ch08](lean/Ch08.html) (bidirectional checker and `compare_sound`) · [DTBook.Lang.DepMeta](lean/DepMeta.html) · [All Lean sources](lean/index.html)

:::keyTerms
*
  * Term
  * Symbol
  * Meaning
  * First use
*
  * [bidirectional type checking](glossary/index.html#term-bidirectional-type-checking)
  * $`\Rightarrow, \Leftarrow`
  * Algorithmic typing discipline separating bottom-up type synthesis from top-down type checking
  * [§8.1](chapter-08/index.html#ch08-v2-s1)
*
  * [synthesis](glossary/index.html#term-synthesis)
  * $`\Gamma \vdash t \Rightarrow A`
  * Mode `infer` computing an output type $`A` from context $`\Gamma` and term $`t`
  * [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * [checking](glossary/index.html#term-checking)
  * $`\Gamma \vdash t \Leftarrow A`
  * Mode `check` verifying that term $`t` inhabits a caller-supplied expected type $`A`
  * [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * [type annotation](glossary/index.html#term-type-annotation)
  * $`(t : A)`
  * Explicit ascription `E.ann t A` switching synthesis to checking and erased at runtime
  * [§8.3](chapter-08/index.html#ch08-v2-s3)
*
  * [head reduction](glossary/index.html#term-head-reduction)
  * `whnf`
  * Outermost conversion reduction exposing a type constructor (`Π`, `Σ`, `Id`, `Uᵢ`) on demand
  * [§8.4](chapter-08/index.html#ch08-v2-s4)
*
  * [conversion certificate](glossary/index.html#term-conversion-certificate)
  * `Certificate A B`
  * Proof-carrying `Conv A B` witness returned whenever `whnf` or `compare` succeeds
  * [§8.5](chapter-08/index.html#ch08-v2-s5)
:::

How can a checker choose rules that we previously chose by hand? To apply a reply in query mode, it has to discover that the reply’s type computes to a function type. We split synthesis from checking, run both on the signal reader, and track when the computation budget matters.

# 8.1 From Rules to an Algorithm
%%%
tag := "ch08-v2-s1"
number := false
%%%

Part 2 stated typing declaratively as an inductive relation `Has Γ t A`, leaving a human prover to choose every rule, motive, and intermediate conversion. Turning `Has` directly into a recursive checker fails for two distinct reasons. First, `Has.conv` is not syntax-directed: its conclusion $`\Gamma \vdash t : B` fits *every* expression $`t`, and reading it backwards requires guessing an unknown source type $`A` together with a conversion derivation $`A \equiv B`. Second, our introduction forms carry no domain or family annotations—$`\lambda x.\,b` does not record the parameter type $`A`, $`\langle a, v \rangle` does not record the dependent family $`B`, and $`\mathsf{refl}\ a` does not record off-diagonal endpoints convertible to $`a`.

Bidirectional type checking removes both guesses by tracking whether a type is an *output* or an *input*. For an elimination such as application $`f\,a`, we first *synthesize* ($`\Rightarrow`) the function's type, then use its domain to *check* ($`\Leftarrow`) the argument. Conversely, unannotated introductions such as $`\lambda x.\,b` and $`\langle a, v \rangle` are handled in checking mode, where the caller supplies the expected $`\Pi`- or $`\Sigma`-type, and explicit annotations $`(t : A)` supply an expected type whenever an introduction stands in a synthesis position. Conversion is localized to two places: exposing a demanded type constructor (`Π`, `Σ`, `Id`, `Uᵢ`) at the head of a type, and comparing synthesized with expected types at the single synthesis-to-checking switch.

Dependent types add one crucial twist beyond a simply typed checker: a synthesized function type such as $`T(\mathsf{false})` may be a conditional or elimination expression that *computes* to $`\mathsf{Bool} \to \mathsf{Bool}` rather than starting with $`\Pi`. Because unbounded conversion search might diverge on raw terms, our checker equips head reduction (`whnf`) and deep comparison (`compare`) with a natural-number fuel budget, returning three distinct outcomes (`ok`, `mismatch`, `exhausted`) and packing an explicit `Conv` certificate inside every `ok` answer.

# 8.2 Synthesis and Checking
%%%
tag := "ch08-v2-s2"
number := false
%%%

Read $`\Gamma\vdash t\Rightarrow A` as “in context $`\Gamma`, find the type of $`t` and return $`A`.” Read $`\Gamma\vdash t\Leftarrow A` as “in context $`\Gamma`, see whether $`t` fits the given type $`A`.” The turnstile still introduces the assumptions. The arrow tells us which data the caller supplies. In synthesis the term is input and the type is output. In checking both are input and a successful answer carries no new type. The directions describe the flow of information through the checker. They leave the direction of execution entirely to the rules for $`\to_v`.

Recall $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})` and $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`. The reader returns true in immediate mode and the function that flips a Boolean in query mode. A packet stores the mode and reply. Consider $`(\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b))\ \mathsf{false}\ \mathsf{true}`. Application associates to the left. Start at the outer application and work inward until the annotation supplies a type. Then follow the answers back out.

:::table +header
*
  * Request
  * Type information obtained or used
*
  * Synthesize the annotated reader.
  * Classify $`\Pi b{:}\mathsf{Bool}.\,T(b)`, check the reader at it and return it.
*
  * Synthesize the inner application.
  * The domain is $`\mathsf{Bool}`, so check $`\mathsf{false}` there. Substitution returns $`T(\mathsf{false})`.
*
  * Expose the type of the function at the outer application.
  * $`T(\mathsf{false})` computes to $`\mathsf{Bool}\to\mathsf{Bool}`.
*
  * Finish the outer application.
  * Check $`\mathsf{true}` at $`\mathsf{Bool}`. Substitution into the constant codomain returns $`\mathsf{Bool}`.
:::

Replace the first argument by $`\mathsf{true}` and the process changes at the third row. The inner application's type reduces to $`\mathsf{Bool}`, so there is no product to take a domain from. Replace the first argument instead by the open variable $`b` and the inner application returns $`T(b)`. Its conditional cannot choose a branch from the context entry $`b{:}\mathsf{Bool}` alone. The context tells us the type of the mode. It gives the checker no value to substitute for it. These three cases start with applications of the same reader and reach three different head shapes.

:::figureDiagram "ch08-bidir-trace"
Interactive bidirectional trace of `(read : Π(b : Bool), T(b)) false true`: step through synthesis `⇒`, checking `⇐`, head exposure `whnf`, and codomain instantiation.
:::

*Definition 8.1 (Bidirectional typing).* The two judgments are synthesis $`\Gamma\vdash t\Rightarrow A` and checking $`\Gamma\vdash t\Leftarrow A`. A type annotation classifies its written type, checks the enclosed term and synthesizes the written type. Computation erases the annotation. Application synthesizes the function type, exposes a product at its head and checks the argument at the domain. A lambda or pair checks against an expected product or Σ-type, respectively. Boolean elimination with a written family checks each branch at its own instance of the family. The projections synthesize from the type of the pair. Reflexivity checks that both endpoints of the expected identity type convert to its argument. Transport reads its two endpoints from the synthesized type of the evidence.

Write $`\Gamma\vdash A\,\mathsf{type}_i` when $`A` synthesizes a type whose head reduces to $`\mathsf{U}_i`. We call this *classification*. Write $`A\Downarrow_h A_0` when head reduction succeeds with result $`A_0`. Write $`A\sim B` for a successful comparison as defined in Section 8.5. These are procedures in premises. A successful head reduction supplies a conversion from its input to its result. A successful comparison supplies a conversion between its two inputs. One premise can therefore discover a shape, and another can justify using it in a derivation. Each rule below assumes a well-formed context, and every checking conclusion $`\Gamma\vdash t\Leftarrow A` additionally requires a classification of $`A`. The checker validates a context from its oldest assumption to its newest, using WF-Empty and WF-Ext from Definition 4.1.

The rules are displayed with their premises in the order that supplies the data for the next premise. The labels identify the corresponding rules of the declarative system. Var lifts a looked-up type across each binder traversed, including the binder at which it stops. Univ increments a level, Bool-Form produces the lowest universe, and Lit returns the Boolean type.

$$`\dfrac{\Gamma(i)=A}{\Gamma\vdash\#i\Rightarrow A}\ \textsf{Var}
\qquad \dfrac{}{\Gamma\vdash\mathsf{U}_i\Rightarrow\mathsf{U}_{i+1}}\ \textsf{Univ}
\qquad \dfrac{}{\Gamma\vdash\mathsf{Bool}\Rightarrow\mathsf{U}_0}\ \textsf{Bool-Form}
\qquad \dfrac{}{\Gamma\vdash\mathsf{true}\Rightarrow\mathsf{Bool}}\ \textsf{Lit}
\qquad \dfrac{}{\Gamma\vdash\mathsf{false}\Rightarrow\mathsf{Bool}}\ \textsf{Lit}`

Formation for products and Σ-types takes the higher of the two levels. Once the domain is classified, adding a variable of that type is legitimate. The two appearances of $`A` in each rule matter: the expression being classified in the first premise becomes the context entry used in the second. Id-Form classifies the carrier, then checks both endpoints at that same carrier. Its universe comes from the carrier alone.

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma,x{:}A\vdash B\,\mathsf{type}_j}{\Gamma\vdash\Pi x{:}A.\,B\Rightarrow\mathsf{U}_{\max(i,j)}}\ \textsf{Π-Form}
\qquad
\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma,x{:}A\vdash B\,\mathsf{type}_j}{\Gamma\vdash\Sigma x{:}A.\,B\Rightarrow\mathsf{U}_{\max(i,j)}}\ \textsf{Σ-Form}`

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma\vdash a\Leftarrow A\qquad\Gamma\vdash b\Leftarrow A}{\Gamma\vdash\mathrm{Id}_A(a,b)\Rightarrow\mathsf{U}_i}\ \textsf{Id-Form}`

For introductions, the expected type supplies information missing from the term. In Π-Intro, (1) expose a product, (2) classify the exposed product and (3) check the body at its codomain with its domain added to the context. In Σ-Intro, (1) expose and classify a Σ-type, (2) check the first component at the domain and (3) use the first component itself to instantiate the type of the second. Checking the pair in Section 6.4 follows these data dependencies. The stored tag determines which type the checker requires of the reply.

$$`\dfrac{F\Downarrow_h\Pi x{:}A.\,B\quad\Gamma\vdash(\Pi x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma,x{:}A\vdash t\Leftarrow B}{\Gamma\vdash\lambda x.\,t\Leftarrow F}\ \textsf{Π-Intro}`

$$`\dfrac{S\Downarrow_h\Sigma x{:}A.\,B\quad\Gamma\vdash(\Sigma x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma\vdash a\Leftarrow A\quad\Gamma\vdash b\Leftarrow B[a/x]}{\Gamma\vdash\langle a,b\rangle\Leftarrow S}\ \textsf{Σ-Intro}`

Elimination runs information in the other direction. The result type of application depends on the argument term. For the second projection the corresponding term is the first projection of the same input. There is no need to execute the input to a pair of values. Even if a variable stands for the pair, $`\mathsf{fst}\ p` is an expression the checker can substitute. Chapter 6's Snd-Any replaced that first projection by an arbitrary term.

$$`\dfrac{\Gamma\vdash f\Rightarrow F\quad F\Downarrow_h\Pi x{:}A.\,B\quad\Gamma\vdash(\Pi x{:}A.\,B)\,\mathsf{type}_i\quad\Gamma\vdash a\Leftarrow A}{\Gamma\vdash f\,a\Rightarrow B[a/x]}\ \textsf{Π-Elim}`

$$`\dfrac{\Gamma\vdash p\Rightarrow S\quad S\Downarrow_h\Sigma x{:}A.\,B\quad\Gamma\vdash(\Sigma x{:}A.\,B)\,\mathsf{type}_i}{\Gamma\vdash\mathsf{fst}\ p\Rightarrow A}\ \textsf{Σ-Fst}
\qquad
\dfrac{\Gamma\vdash p\Rightarrow S\quad S\Downarrow_h\Sigma x{:}A.\,B\quad\Gamma\vdash(\Sigma x{:}A.\,B)\,\mathsf{type}_i}{\Gamma\vdash\mathsf{snd}\ p\Rightarrow B[\mathsf{fst}\ p/x]}\ \textsf{Σ-Snd}`

Here is the distinction between a plain conditional and a dependent eliminator. In synthesis a plain conditional uses the type returned by the first branch to check the second. In checking the expected type is available for both, so even two unannotated lambdas can serve as branches at a known product type. Both rules inspect the condition as a Boolean and both inspect *both* branches, even when the condition is a literal. This differs from selecting an execution branch. It also prevents a return to the If-Type-Then mistake of Chapter 3. The eliminator's written family gives it a synthesis rule of its own.

$$`\dfrac{\Gamma\vdash c\Leftarrow\mathsf{Bool}\quad\Gamma\vdash t\Rightarrow A\quad\Gamma\vdash e\Leftarrow A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\Rightarrow A}\ \textsf{If}
\qquad
\dfrac{\Gamma\vdash c\Leftarrow\mathsf{Bool}\quad\Gamma\vdash t\Leftarrow A\quad\Gamma\vdash e\Leftarrow A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\Leftarrow A}\ \textsf{If}`

$$`\dfrac{\Gamma\vdash c\Leftarrow\mathsf{Bool}\quad\Gamma,z{:}\mathsf{Bool}\vdash P\,\mathsf{type}_i\quad\Gamma\vdash t\Leftarrow P[\mathsf{true}/z]\quad\Gamma\vdash e\Leftarrow P[\mathsf{false}/z]}{\Gamma\vdash\mathsf{case}\ c\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\Rightarrow P[c/z]}\ \textsf{Bool-Elim}`

The two branches of the reader illustrate why checking matters here. The immediate reply is a literal and fits the family's true instance after comparison. The reply in query mode is a lambda and its product type comes from exposing the family's false instance. Synthesis for the deferred reply on its own would need somebody to choose a domain. The family already makes that choice. After checking both branches, plug the actual scrutinised expression into the family, even when the expression is a variable.

Reflexivity checks against an identity type. Check the argument at the carrier and compare it separately with the left and right endpoints. For example, to check $`\mathsf{refl}\ \mathsf{true}` at $`\mathrm{Id}_{\mathsf{Bool}}(m,\mathsf{true})`, the left comparison takes the If-False step in $`m` and the right comparison succeeds on identical trees. Id-Refl takes both endpoints from one term. The checker compares that term with each given endpoint. It therefore asks for the premise the mistaken rule in Section 7.4 omitted.

$$`\dfrac{I\Downarrow_h\mathrm{Id}_A(a,b)\quad\Gamma\vdash\mathrm{Id}_A(a,b)\,\mathsf{type}_i\quad\Gamma\vdash t\Leftarrow A\quad t\sim a\quad t\sim b}{\Gamma\vdash\mathsf{refl}\ t\Leftarrow I}\ \textsf{Id-Refl}`

The identity proof supplies the endpoints and their carrier for transport. (1) Synthesize the proof's type and expose and classify its identity head. (2) Use the carrier to classify the family under one binder. (3) Check the reply at the source instance, and return the destination instance. In the open setting of Theorem 7.3, synthesizing a variable $`h` obtains its identity type through Var. No computation of $`h` is required to discover either endpoint. For the closed example where the evidence is written as a reflexivity term, give it an annotation when it appears in this synthesis position.

$$`\dfrac{\Gamma\vdash h\Rightarrow I\quad I\Downarrow_h\mathrm{Id}_A(a,b)\quad\Gamma\vdash\mathrm{Id}_A(a,b)\,\mathsf{type}_i\quad\Gamma,x{:}A\vdash P\,\mathsf{type}_j\quad\Gamma\vdash r\Leftarrow P[a/x]}{\Gamma\vdash\mathsf{transport}[P]\ h\ r\Rightarrow P[b/x]}\ \textsf{Transport}`

If the term can synthesize, we can use its answer when checking. The conversion premise now has both inputs. The formation premise gives the checker the target's universe and will later let us apply declarative Conv. The implementation uses this rule when there is no dedicated checking case, so a lambda, pair, reflexivity term or plain conditional in checking mode uses the rules just given.

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\quad\Gamma\vdash t\Rightarrow B\quad B\sim A}{\Gamma\vdash t\Leftarrow A}\ \textsf{Conv}`

In a synthesis request the destination $`A` is still unknown. Running Conv backwards would require guessing it before classification could begin. Checking has a destination already, and an annotation supplies one where synthesis is required.

:::annotatedFormula
Anatomy of Algorithmic Application and the Direction-Switch Rule

$$`\dfrac{\overbrace{\Gamma \vdash f \Rightarrow F}^{\text{1. synth fn}} \quad \overbrace{F \Downarrow_h \Pi x{:}A.\,B}^{\text{2. expose Π}} \quad \Gamma \vdash (\Pi x{:}A.\,B)\,\mathsf{type}_i \quad \overbrace{\Gamma \vdash a \Leftarrow A}^{\text{3. check arg}}}{\Gamma \vdash f\,a \Rightarrow B[a/x]}\;\textsf{Π-Elim} \qquad \dfrac{\Gamma \vdash A\,\mathsf{type}_i \quad \Gamma \vdash t \Rightarrow B \quad \overbrace{B \sim A}^{\text{4. certified compare}}}{\Gamma \vdash t \Leftarrow A}\;\textsf{Conv}`

* *1 & 2. Synthesize then expose:* `inferCore` computes $`F` for $`f`, and `whnf` reduces $`F` only until an outer `E.pi A B` appears, certifying `Conv F (.pi A B)`.
* *3. Propagate domain inward:* Knowing domain $`A` lets `checkCore` validate even an unannotated `λ` or pair argument $`a` before returning `inst B a`.
* *4. Localized conversion check:* Rather than guessing conversions everywhere, `compare` runs only when switching from synthesized $`B` to a pre-classified target $`A`.
:::

*Table 8.2 (Synthesis mode vs checking mode).*

:::table +header
*
  * Aspect
  * Synthesis $`\Gamma \vdash t \Rightarrow A` (`infer`)
  * Checking $`\Gamma \vdash t \Leftarrow A` (`check`)
*
  * Inputs & output
  * Inputs: $`\Gamma, t` · Output: `.ok A`
  * Inputs: $`\Gamma, t, A` · Output: `.ok ()`
*
  * Typical term forms
  * Variables, universes, formations, eliminations (`app`, `fst`, `snd`, `elim`, `transport`), `(t : A)`
  * Unannotated introductions (`lam`, `pair`, `refl`), `ite`, plus fallback via `Conv`
*
  * Conversion work
  * `whnf` exposes `Π`, `Σ`, `Id`, or `Uᵢ` on synthesized subterm types
  * `whnf` exposes head of expected $`A`, or `compare` tests $`B \sim A`
*
  * Behavior on bare `λx. b`
  * Immediate `.mismatch` (domain $`A` unknown)
  * Succeeds if $`A \Downarrow_h \Pi x{:}D.\,C` and body checks at $`C`
:::

# 8.3 Annotations
%%%
tag := "ch08-v2-s3"
number := false
%%%

The rule for $`(t:A)` takes $`A` from the expression, classifies it, then checks $`t`. A successful request returns the written expression $`A`, even if a different tree is convertible to it. Reading the annotation as a promise prompts two checks: that the type is a legitimate promise and that the term keeps it. For instance, a literal annotating a term in type position can fail the first test, before any comparison of term types is needed.

$$`\dfrac{\Gamma\vdash A\,\mathsf{type}_i\qquad\Gamma\vdash t\Leftarrow A}{\Gamma\vdash(t:A)\Rightarrow A}\ \textsf{Ann}`

In the implementation the call to the checking routine includes the classification premise. This avoids performing the same formation test twice at the annotation. The underlying declarative typing rule is `Has.ann`. Conversion has `Conv.annErase`, and execution has `Step.annErase`. Their roles can be written side by side.

$$`(t:A)\equiv t\qquad (t:A)\to_v t`

Execution erases the annotation before computing the term and never evaluates $`A`. Conversion also erases annotations within expressions, such as in the condition of the family $`T`. A caller therefore gets the same reply after erasure.

In $`(\mathsf{read}\ \mathsf{false}:T(\mathsf{false}))` the annotation supplies the expected type for the application. The application still has to synthesize its function, the bare reader. Put the annotation on the reader to supply its product type. When checking a pair at $`\mathsf{Packet}`, the expected type already guides both component checks.

# 8.4 Exposing a Product
%%%
tag := "ch08-v2-s4"
number := false
%%%

When applying a function, the checker wants a product with a domain and a codomain it can use separately. The synthesized type may be a computation. In the reader call, $`T(\mathsf{false})` has an outer conditional, but If-False in conversion exposes an arrow. The arrow is the constant-codomain instance of the product. If the function type is $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}`, on the other hand, its head already is a product. The application can start checking an argument at $`T(\mathsf{true})` immediately. Comparing that expected domain to a literal's type is a later operation, with its own budget.

*Definition 8.2 (Head reduction and its answers).* Head reduction computes only far enough to expose the outer form of an expression or to stop on an expression whose demanded part cannot take a step. A bounded procedure returns `ok` with its result on success, `mismatch` when a requested test fails, or `exhausted` when it needs another step or recursive call and has no budget for it. In `whnf` itself, a stopped head yields `ok` even when a variable blocks computation. A caller asking for a product, Σ-type, identity type or universe tests the returned form and may report `mismatch`.

To find a head step for an application, inspect its function position. If it is a lambda, use β in conversion immediately. Otherwise search for a head step of the function. To find a head step for a conditional or a dependent eliminator, inspect its condition. If the condition is a literal, apply the matching conversion equation. Otherwise search its head. A projection similarly demands a pair from its argument and transport demands a reflexivity term from its evidence. An annotation disappears at once. Introduction and formation constructors such as a lambda, pair, product or identity type have no head step. A variable stays a variable. In all these cases, the same policy both discovers the form and gives a reason to convert to it.

For a small computation, start with $`T(m)`. It is a conditional whose condition is another conditional. A head step of the inner condition uses If-False from Definition 4.2. Bringing it up through the outer conditional uses Cong-If. The next head step uses If-True on the outer conditional. The result is $`\mathsf{Bool}`, so trying to take a domain from the result fails. Head reduction itself succeeded and returned a precise answer. If the mode had been a variable, head reduction would instead return the original conditional because no head rule could expose a literal there.

These steps use the conversion equations. Call-by-value execution has its own rules. For an application with a lambda at its head, conversion β can substitute before the argument is a value. Executable App-Arg and β from Chapters 2 and 3 must respect the value premises. In the same way, conversion reads either component of a visible pair immediately, while Fst-Pair and Snd-Pair in execution require values. Transport-Refl in conversion can erase transport before running the reply. The distinction lets the checker do the limited computation it needs even on open expressions.

When a head is exposed, the checker also classifies the exposed type before using it in a rule that needs that type's formation. Consider the product in Π-Elim. For a declarative derivation we need a derivation for the function at that product. Conv will require the *destination* product to have a universe. A conversion certificate between the input and the exposed product supplies the middle premise of Conv. The explicit formation check supplies the third. Chapter 9 uses both pieces to reconstruct the application rule.


# 8.5 Comparison with Evidence
%%%
tag := "ch08-v2-s5"
number := false
%%%

Suppose comparison accepts matching root constructors without inspecting their children. Only when the constructors differ does it reduce both heads and compare the resulting constructors. In this example the reader carries its product annotation. Checking $`\mathsf{true}\Leftarrow T(\mathsf{true})` succeeds after head reduction exposes $`\mathsf{Bool}`. But $`T(\mathsf{true})` and $`T(\mathsf{false})` are both conditionals, so comparison accepts the reply at the written type before reducing either. The checker then exposes a product in that type and accepts $`(\mathsf{read}\ \mathsf{true}:T(\mathsf{false}))\ \mathsf{true}`. App-Fun lifts annotation erasure and the next two steps through the outer application.

$$`\begin{aligned}
(\mathsf{read}\ \mathsf{true}:T(\mathsf{false}))\ \mathsf{true}
    &\to_v(\mathsf{read}\ \mathsf{true})\ \mathsf{true}\\
    &\to_v(\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\\
    &\to_v\mathsf{true}\ \mathsf{true}.
\end{aligned}`

In the last expression the two literals are values. App-Fun and App-Arg have no step to lift, and execution β requires a lambda in function position. The application itself is no value. Thus the incorrect comparison would allow a closed expression that gets stuck. Section 8.7 runs the shortcut and proves where execution gets stuck.

An opposite mistake is to require the two head paths to reach the very same tree. This comparison would be sound by symmetry and transitivity of conversion along those paths. It would miss the convertible types $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}` and $`\Pi z{:}\mathsf{Bool}.\,\mathsf{Bool}` from Section 4.9. Both paths stop immediately, because head reduction cannot enter a product's domain. The two stopped trees differ, although If-True in conversion and Cong-Π give a derivation relating them. The checker uses head reduction when looking for a constructor and uses a traversal inside the constructor when comparing expressions.

*Definition 8.3 (Comparison with evidence).* Identical syntax trees succeed immediately. For different trees, reduce each within its budget using the outer computation rules first. When no head rule applies, descend into children from the left, giving an eliminator's demanded child priority. These children include arguments, product domains and codomains, lambda bodies, and eliminator and transport families. Use the congruence rules of Definition 4.2 to record where each step occurred. If both traversals finish and the resulting trees agree, return a certificate of conversion. If the trees differ after both traversals have stopped, return `mismatch`. If a traversal still has a step after its budget is spent, return `exhausted`.

The demanded child is the function of an application, the condition of either Boolean construct, the argument of a projection, or the proof of a transport. A step in that position may unlock a computation rule at the parent. Visit that parent again after each step. If a demanded child has stopped and the parent still has no equation, continue with the remaining children in written order. For instance, when a dependent Boolean eliminator is stuck on a variable, the family is visited before the true and false branches. The family can contain its own computations under its own binder. Under paired constructors and under a product or Σ-type, the earlier component is visited first. When the product in Section 4.9 takes its step, the left field changes by If-True in conversion. Cong-Π uses that proof and Refl on the codomain.

The test compares de Bruijn trees. Once their level numbers, constructor choices and children agree, there are no names left to reconcile. Two corresponding bound variables have the same index. A free variable stays open and a proof assumption gives no new computation rule. For example, a context containing $`h:\mathrm{Id}_{\mathsf{Bool}}(b,c)` cannot on its own make the comparison of $`T(b)` and $`T(c)` succeed for distinct open variables. The program from Chapter 7 uses $`h` through the typing rule for transport.

*Lemma 8.4 (Soundness of comparison).* If `Dep.Check.compare` returns `ok`, there is a `Conv` witness between the two inputs. This holds for every budget and does not require the inputs to be well-formed types. The comparison result in Lean gives the certificate the two input expressions as indices. The lemma `Dep.Check.compare_sound` retrieves its proof field. To see why the implementation can supply that field, follow the cases that construct a successful result.

*Proof strategy.* Maintain a conversion certificate `Conv A a` as an invariant across every fueled step of `reduce`: structural search in `next` wraps each root computation equation in congruence constructors (`Conv.pi`, `Conv.ite`, etc.), `reduce` chains steps via `Conv.trans`, and `compare` joins the two stopped normal-form paths $`A \equiv a = b \equiv B` with `Conv.symm` and `Conv.trans`.

_In the identical-tree case_, equality of Lean data lets us replace the second input by the first in the goal. Refl proves conversion at the common tree. In the remaining case there are two reduction runs. For a run starting at $`A`, maintain that its result $`a` comes with $`A\equiv a`. If there is no next step, use Refl. If an equation applies at the root, such as Case-False for an eliminator on a false condition, that equation is already a `Conv` constructor. If a step occurs in a child, use its conversion in the corresponding congruence rule and Refl in the other positions. For example, an argument step $`s\equiv s'` under an application gives $`f\,s\equiv f\,s'` by the congruence for application. A step in the family of an eliminator uses the family premise of its congruence. The binder stays in the tree and the two bodies being compared are under the same binder. In either step case, compose the single-step proof with the proof for the run on the new expression. The recursive run has less fuel, even when substitution grew the expression.

_At the end of two successful runs_, let the certificates be $`A\equiv a` and $`B\equiv b`. If the final trees agree, identify $`a` and $`b` by Lean's equality, reverse the second conversion and compose by Trans to obtain $`A\equiv B`. If the final trees differ, there is no success to certify. The same applies to an unfinished run. The argument gives a proof even when computation took place under binders or in a type that could not itself pass the formation check. Formation belongs to the typing rules, so Chapter 9 will have to obtain it from those rules.

:::disclosure
Lean 4 formalization · `Dep.Check.compare_sound`

The companion module `DTBook.Demo.Ch08` defines `whnf`, `compare`, and the certificate soundness lemma `compare_sound`. [View full proof](lean/Ch08.html#compare_sound).
:::

# 8.6 Fuel and the Results ok, mismatch, exhausted
%%%
tag := "ch08-v2-s6"
number := false
%%%

For reduction, fuel measures the length of the path we allow the traversal to take. The search for one step is structural on the current tree. It can inspect several children to find a redex, an expression to which a computation equation applies. This search costs no reduction step. Once it finds a redex, taking the step costs one unit, and the search starts again at the resulting tree. Checking uses the same number in a different way. Each nested typing or classification call receives a smaller bound. Sibling premises receive their own copies of the remaining bound. A fuel of 32 is therefore neither a wall-clock limit nor a promise that only 32 rules will be visited.

A practical way to choose a starting bound is to count the deeply nested premises of a hand trace and the reductions performed by its longest comparison. Leave room for calls that validate the context and classify expected types. A literal test in an empty context has only a few such calls. The reader's dependent branches have more. If an example that should succeed returns `exhausted`, try a larger bound and isolate the expression being reduced or the premise being checked. A persistent `exhausted` still means the particular computation did not finish within the supplied bound. Converting it into `mismatch` would make a valid call with limited fuel look like a type error.

With fuel zero, `infer` and `check` report `exhausted`, even on the empty context and a literal. A reduction call at zero can still discover that the head is stable without taking a step. The head of $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}` is already stable, so head reduction succeeds at zero, but comparing it to $`\Pi z{:}\mathsf{Bool}.\,\mathsf{Bool}` needs a step in the domain. Identical-tree comparison succeeds at zero before it tries either reduction. These boundaries follow from what each function charges for. They are easier to check by tracing a single expression than by treating fuel as a global count.

When an answer is `mismatch`, we can read it as a failed test in this procedure. For example, the checker can see that a head is not the requested product, or find unequal trees after both comparisons stop. We have not established that every declaratively typable term can be made to pass the chosen procedure as written. The two answers differ operationally even before that theorem is considered: the failed test has finished, whereas an exhausted search has work left under its current strategy.

An evaluator report shows the result of one run. A Lean equality proved by `rfl` or `decide` fixes an expected result in a statement that can itself serve as a premise. If a later edit changes that run from `mismatch` to `ok`, the equality declaration stops elaborating. A finite list of these equalities gives concrete examples of an implementation's behaviour. The general claim about comparison needs the proof of Lemma 8.4 because its inputs and fuel are arbitrary.

# 8.7 Lean: The Checker as Functions
%%%
tag := "ch08-v2-s7"
number := false
%%%

The companion module `DTBook.Demo.Ch08` uses the same `E` for both directions. The following declaration is the result type. Its parameter is the kind of data available only on success. Synthesis returns an expression, checking returns `Unit`, and comparison returns a certificate. `ResultIllustration` is a local copy of `Result` with its sequencing operations.

```lean -keep
namespace Dep.Check

inductive ResultIllustration (α : Type) where
  | ok (value : α)
  | mismatch
  | exhausted
  deriving DecidableEq, Repr

def ResultIllustration.bind (r : ResultIllustration α)
    (next : α → ResultIllustration β) :
    ResultIllustration β :=
  match r with
  | .ok a => next a
  | .mismatch => .mismatch
  | .exhausted => .exhausted

instance : Monad ResultIllustration where
  pure := .ok
  bind := ResultIllustration.bind

end Dep.Check
```

The clause `deriving DecidableEq, Repr` asks Lean to generate two implementations. `DecidableEq` provides a decision procedure for equality, and `Repr` provides a display for results. They use the corresponding operations on payloads where those are available, so printing `Result E` works because `E` derives `Repr`. It is the equality decision on `E` that lets comparison make the test `if h : a = b then … else …`. In the first branch Lean gives us `h` as a proof of equality, which can rewrite a certificate's endpoint. In the second it is evidence of inequality. Here this is equality of Lean data, distinct from the object language's `Conv`. There is no generated decision procedure for `Conv`.

Fueled structural recursion is useful when a recursive call needs an expression that is larger than its input. This book leaves decidability of conversion open. A fuel bound guarantees that the comparison procedure returns an answer even if its unbounded search would continue. Contracting β can duplicate the argument, so measuring the size of the new expression would not justify recursion. The companion's `reduce` first asks `next` for a certified step. In the `n+1` case, the recursive call takes `n` and the new expression, and its certificate is joined to the first. The following equation shows that branch. A successful step is stored as a subtype. Its first field is the reduct. Its second is the conversion to that reduct, which Lean's executable code erases.

```lean -keep
namespace Dep.Check

example (deep : Bool) (n : Nat) (t : E) :
    reduce deep (n+1) t =
      match next deep t with
      | none => .ok ⟨t, .refl⟩
      | some ⟨u, h⟩ =>
          (reduce deep n u).bind
            (fun ⟨v, k⟩ => .ok ⟨v, .trans h k⟩) := by
  rw [reduce] <;> cases next deep t <;> rfl

end Dep.Check
```

Here `Result.bind` proceeds to its continuation only for `ok`, handing it the returned value. Either of the other constructors propagates unchanged. The declaration `instance : Monad Result` tells Lean which operations to use for sequencing these results. Here `pure` wraps a successful answer with `.ok` and `bind` uses `Result.bind`. In a `do` block, `let x ← e` with remaining body `rest` is read as `Result.bind e (fun x => rest)`. A failed premise ends that block with its original response. The proof above uses `<;>` from Chapter 3: after `rw [reduce]`, inspect the step result in each remaining goal, then use `rfl` in every resulting case. The recursion that finds one step, `next`, is structural on `E` itself and rebuilds the surrounding constructor with its congruence proof. The flag selects just the head for `whnf` or the deeper traversal for `compare`.

The equation for `compare` displays both equality tests. By putting `Conv` in the success payload, we make Lean check the witness whenever the comparison returns `ok`. Chapter 9 uses that witness as a premise in the recovered derivation.

```lean -keep
namespace Dep.Check

example (fuel : Nat) (A B : E) :
    compare fuel A B =
      (if h : A = B then .ok ⟨h ▸ Conv.refl⟩
       else do
         let ⟨a, ha⟩ ← reduce true fuel A
         let ⟨b, hb⟩ ← reduce true fuel B
         if h : a = b then
           .ok ⟨.trans ha (.symm (h.symm ▸ hb))⟩
         else .mismatch) := rfl

example {c : Certificate A B}
    (h : compare fuel A B = .ok c) : Conv A B :=
  compare_sound h

end Dep.Check
```

In the reduction branch the two certificates meet at the common final tree.

The functions `inferCore`, `checkCore` and `classify` are written inside one `mutual` block. Each `def` in the block may call the others. Lean checks decreasing recursion across the block, so a call from synthesis to checking followed by a return to synthesis still has to decrease. In the positive-fuel branches each recursive typing call uses the predecessor. In applications the function call obtains information for checking the argument. In the ordinary checking case, synthesis obtains information for comparing with the expected type. Finally classification synthesizes and asks for the head of that answer. Reusing the original fuel when switching directions would remove the decreasing argument on that call.

The two equations below display those switches. The application branch stores the product expression returned by `whnf`, then passes it to `classify` and checks the argument at its exposed domain. The lambda branch reads its domain from the expected type and checks a body in an extended scope. In both cases the exposed expression is classified even if it happens to be written exactly like the input type. The public `infer` and `check` call `context` first and run the core functions only after successful validation.

```lean -keep
namespace Dep.Check

example (n : Nat) (Γ : List E) (f a : E) :
    inferCore (n+1) Γ (.app f a) = (do
      let F ← inferCore n Γ f
      let ⟨head, _⟩ ← whnf n F
      match head with
      | .pi A B =>
          let _ ← classify n Γ head
          let _ ← checkCore n Γ a A
          pure (inst B a)
      | _ => .mismatch) := rfl

example (n : Nat) (Γ : List E) (body F : E) :
    checkCore (n+1) Γ (.lam body) F = (do
      let _ ← classify n Γ F
      let ⟨head, _⟩ ← whnf n F
      match head with
      | .pi A B =>
          let _ ← classify n Γ head
          checkCore n (A :: Γ) body B
      | _ => .mismatch) := rfl

end Dep.Check
```

`#eval` runs a closed executable expression and displays its result. For a conversion certificate one can display just the response constructor. Here synthesis returns printable syntax. The calls take the same reader but use different modes. The second call also annotates the reply.

```lean
namespace Dep

def readerSignature : E := .pi .bool (T (.var 0))

def checkedReaderCall (reader : E) : E :=
  .app (.app (.ann reader readerSignature) (.lit false))
    (.lit true)

def misannotatedReaderCall (reader : E) : E :=
  let immediate := .app (.ann reader readerSignature)
    (.lit true)
  .app (.ann immediate (T (.lit false))) (.lit true)

end Dep
```

Run synthesis with the reader of Chapter 5 at a bound large enough for both traces.

```lean -keep
namespace Dep

#eval Check.infer 32 [] (checkedReaderCall read)
#eval Check.infer 32 [] (misannotatedReaderCall read)

example : Check.infer 32 [] (checkedReaderCall read) =
    .ok .bool := by decide

example : Check.infer 32 [] (misannotatedReaderCall read) =
    .mismatch := rfl

end Dep
```

The results are `ok` with `.bool` and `mismatch`. The executable bad term includes an annotation of the reader in the inner function position, so synthesis reaches the bad annotation instead of failing sooner on a bare lambda. Below is the execution described in Section 8.5 with that inner annotation made explicit. The inner annotation contributes one extra use of `Step.annErase` before β. The tactic `unfold f` replaces a named definition by its defining body in the goal. Unfolding just the call and the reader makes each required execution rule visible without expanding every auxiliary definition. For the conclusion that the last application is stuck, `constructor` applies the constructor of the conjunction and leaves its two parts as goals. We invert the possible value and execution constructors in those goals.

```lean -keep
namespace Dep

example : Steps (misannotatedReaderCall read)
    (.app (.lit true) (.lit true)) := by
  unfold misannotatedReaderCall
  apply Steps.head (.appFun .annErase)
  apply Steps.head (.appFun (.appFun .annErase))
  unfold read
  apply Steps.head (.appFun (.beta .lit))
  exact .head (.appFun .elimTrue) .refl

example (u : E) : ¬ Value (.app (.lit true) (.lit true)) ∧
    ¬ Step (.app (.lit true) (.lit true)) u := by
  constructor
  · intro h
    cases h
  · intro h
    cases h with
    | appFun h => cases h
    | appArg _ h => cases h

end Dep
```

Now replay Ann and the outer Π-Elim with the faulty comparison at the reply annotation. The trace reuses the checker for the other premises. Lean's `ctorIdx` gives each constructor a number, ignoring its fields. Matching numbers bypass both calls to head reduction.

```lean -keep
namespace Dep

def compareReaderRoots (fuel : Nat) (A B : E) :
    Check.Result Unit := do
  if A.ctorIdx == B.ctorIdx then
    pure ()
  else
    let ⟨a, _⟩ ← Check.whnf fuel A
    let ⟨b, _⟩ ← Check.whnf fuel B
    if a.ctorIdx == b.ctorIdx then pure () else .mismatch

def inferReplyWithRootShortcut (t : E) : Check.Result E :=
  match t with
  | .app (.ann reply A) arg => do
      let _ ← Check.classify 32 [] A
      let B ← Check.infer 32 [] reply
      let _ ← compareReaderRoots 32 B A
      let ⟨head, _⟩ ← Check.whnf 32 A
      match head with
      | .pi dom cod =>
          let _ ← Check.classify 32 [] head
          let _ ← Check.check 32 [] arg dom
          pure (inst cod arg)
      | _ => .mismatch
  | _ => .mismatch

#eval inferReplyWithRootShortcut
  (misannotatedReaderCall read)
example : inferReplyWithRootShortcut
    (misannotatedReaderCall read) = .ok .bool := rfl

end Dep
```

The trace returns `ok .bool` because the two conditional roots match before reduction. The execution above ends at the stuck application.

The natural-number cases of this same checker are detailed in [Section 10.7](chapter-10/index.html#ch10-v2-s7).

# 8.8 Following the Reader Check
%%%
tag := "ch08-v2-s8"
number := false
%%%

We can now fill the first row of the table with a derivation, then complete the other rows. Write $`F=\Pi b{:}\mathsf{Bool}.\,T(b)` and $`f=(\mathsf{read}:F)`. In the body of the reader, the condition is $`b` and the family is $`z.T(z)`. In the context containing $`b`, the latter is classified in the extension containing $`z` as well. The two variable occurrences have distinct roles. The scrutinee refers to the reader parameter, while the family is allowed to mention the locally bound placeholder. Instantiating it at the scrutinee returns $`T(b)`. Neither instance for a branch requires computing the open variable $`b`.

$$`\dfrac{b{:}\mathsf{Bool}\vdash b\Leftarrow\mathsf{Bool}\quad
 b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z)\,\mathsf{type}_0\quad
 b{:}\mathsf{Bool}\vdash\mathsf{true}\Leftarrow T(\mathsf{true})\quad
 b{:}\mathsf{Bool}\vdash\mathsf{flip}\Leftarrow T(\mathsf{false})}
 {b{:}\mathsf{Bool}\vdash
 \mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}
 \Rightarrow T(b)}\ \textsf{Bool-Elim}`

In that tree, the first premise comes from Var and the direction switch Conv with identical Boolean trees. For the second, use If in synthesis on the family. Its first branch $`\mathsf{Bool}` synthesizes $`\mathsf{U}_0`. The false branch $`\mathsf{Bool}\to\mathsf{Bool}` checks at $`\mathsf{U}_0` by Π-Form and the direction switch. For the true branch of the reader, Lit gives $`\mathsf{Bool}` and comparison reverses If-True in conversion to reach $`T(\mathsf{true})`. For the false branch, head reduction reaches a product. Π-Intro checks the body of the flip function in the context extended by a Boolean. The condition uses Var and both literal replies check at $`\mathsf{Bool}` by Lit and the direction switch.

Use Conv again to check the whole case expression against $`T(b)` by identical-tree comparison. Now Π-Intro checks `read` at $`F`. Classification of $`F` uses the family calculation in the smaller context containing just $`b`. The annotation synthesizes $`F`, giving us the top left premise of the inner application. For the outer application, the result of the inner one becomes the function type. The following tree leaves the two target-product classifications visible. Both are at level zero.

$$`\dfrac{
 \dfrac{\vdash f\Rightarrow F\quad F\Downarrow_h F\quad\vdash F\,\mathsf{type}_0\quad
        \vdash\mathsf{false}\Leftarrow\mathsf{Bool}}
       {\vdash f\,\mathsf{false}\Rightarrow T(\mathsf{false})}\ \textsf{Π-Elim}
 \qquad T(\mathsf{false})\Downarrow_h(\mathsf{Bool}\to\mathsf{Bool})
 \qquad\vdash(\mathsf{Bool}\to\mathsf{Bool})\,\mathsf{type}_0
 \qquad\vdash\mathsf{true}\Leftarrow\mathsf{Bool}}
 {\vdash f\,\mathsf{false}\,\mathsf{true}\Rightarrow\mathsf{Bool}}\ \textsf{Π-Elim}`

The two literal checks use Lit and Conv with Refl. Both substitutions in the displayed applications are essential: the first replaces the bound mode in the family, and the second eliminates the unused argument binder of an arrow and leaves its constant codomain. This is the algorithmic counterpart of the hand derivation in Section 5.4 and of the Lean derivation in Section 5.6. Its result is a successful synthesis response. In Chapter 9 we will recover from that response a `Has` derivation in the rule system of Chapters 4–7 by reading the successful run back into the corresponding rules.

The difference between the two directions can be seen before supplying any argument. A bare reader is a lambda, so it gives `mismatch` when asked to synthesize with positive fuel in the empty context. Given $`F` it checks successfully. Another boundary is $`\mathsf{U}_0:\mathsf{U}_0`. Asking to check $`\mathsf{U}_0` at $`\mathsf{U}_0` requires a comparison between $`\mathsf{U}_1` and $`\mathsf{U}_0`. Both have visible heads, and their levels disagree. This is the checker response for this term. A general theorem about the absence of declarative self-typing would need a separate argument.

```lean -keep
namespace Dep

#eval Check.infer 32 [] read
#eval Check.check 32 [] read readerSignature
#eval Check.infer 0 [] (checkedReaderCall read)

example : Check.infer 32 [] read = .mismatch := rfl
example : Check.check 32 [] read readerSignature =
    .ok () := rfl
example : Check.infer 0 [] (checkedReaderCall read) =
    .exhausted := rfl
example : Check.check 32 [] (.univ 0) (.univ 0) =
    .mismatch := rfl

end Dep
```

The checker also works with assumptions. For an open $`p:\mathsf{Packet}`, the consumer of Theorem 6.3 can synthesize the reply's type through the projection rule. In its body, $`\mathsf{snd}\ p` synthesizes $`T(\mathsf{fst}\ p)` and the case expression on the same tag synthesizes a function type from the written family. That type's domain and the reply's type fit even though the tag cannot run. In the open context of Theorem 7.3 the new pair checks against $`\mathsf{Packet}`. The tag $`c` fixes the expected second component at $`T(c)`. The proof type of $`h` guides transport of the reply from $`T(b)` to $`T(c)`. In both cases the syntax exposes exactly where the argument to the family comes from.

The consumer is written out below. In the second example the newest entries are the reply and the identity evidence, followed by the destination and source modes.

```lean -keep
namespace Dep

def checkerConsumerExample : E :=
  .lam (.app
    (.elim (arr (T (.var 0)) .bool) (.fst (.var 0))
      (.lam (.var 0)) (.lam (.app (.var 0) (.lit true))))
    (.snd (.var 0)))

example : Check.check 32 [] checkerConsumerExample
    (arr Packet .bool) = .ok () := rfl

example : Check.check 32
    [T (.var 2), .id .bool (.var 1) (.var 0), .bool, .bool]
    (moveReply (.var 2) (.var 1) (.var 0)) Packet =
      .ok () := rfl

end Dep
```

*Worked trace: checking a dependent pair when tag and reply types meet only after reduction.* Consider checking the packet $`\langle\mathsf{true},\,(\mathsf{read}:F)\ m\rangle` against $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`, where the stored tag is the literal $`\mathsf{true}` while the reply was produced at the unreduced circuit $`m`:

1. *Target classification and Σ-exposure:* `checkCore` classifies `Packet` at `.univ 0` and calls `whnf` on `Packet`, which stops in zero steps at `.sigma .bool (T (.var 0))` with certificate `Conv.refl`.
2. *Tag check and family instantiation:* `checkCore` checks the first component `.lit true` against `.bool` (`Lit` synthesizes `.bool` and `compare` takes the fast identical-tree branch), then instantiates the family at that exact first component: `inst (T (.var 0)) (.lit true) = T (.lit true)`.
3. *Direction switch and two-sided `compare`:* Checking `(.app (.ann read F) m)` against `T (.lit true)` falls through to `Conv`: `classify` verifies `T (.lit true) : .univ 0`, `inferCore` synthesizes `T m` for the reader call, and `compare` receives `T m` versus `T (.lit true)`. Because those trees differ, `reduce true` runs two steps on `T m` (`m` to `true`, then `T(true)` to `Bool`) with certificate `ha : Conv (T m) .bool` and one step on `T (.lit true)` with `hb : Conv (T (.lit true)) .bool`, joining them at `.bool` via `Conv.trans ha (.symm hb)`. With fuel `1`, the two-step left path runs out of budget and reports `.exhausted`; with fuel `2`, `compare` succeeds:

```lean -keep
namespace Dep

example : Check.compare 1 (T m) (T (.lit true)) =
    .exhausted := rfl

example : (∃ c, Check.compare 2 (T m) (T (.lit true)) =
    .ok c) := ⟨_, rfl⟩

example : Check.check 32 []
    (.pair (.lit true)
      (.app (.ann read readerSignature) m)) Packet =
    .ok () := rfl

end Dep
```

Lemma 8.4 covers comparison. The harder question is whether each successful checker response yields a derivation, including the well-formedness of the context and the classification of the checking target. Chapter 9 proves that correspondence in the success direction. Completeness and termination of an unbounded conversion procedure are outside this chapter's scope. Another design is normalization by evaluation, which computes in a semantic domain and reads values back as syntax for comparison. For a worked implementation and the role of neutral expressions in read-back, see Christiansen, [§5, pp. 21–25](https://davidchristiansen.dk/tutorials/implementing-types-hs.pdf#page=21).

*Worked walkthrough: Normalization by Evaluation (`eval` into closures and `quote` under fresh levels).* Repeated syntactic reduction (`reduce true`) traverses and shifts de Bruijn trees on every `inst` step. Production kernels and elaborators (including Lean 4 and Agda) avoid repeated shifting via *Normalization by Evaluation (NbE)*, which splits normalization into `eval` (from syntax using de Bruijn *indices* into a semantic domain `Val`) and `quote` (from `Val` back to normal-form syntax at a binder depth `l` using de Bruijn *levels*):

1. *Semantic closures and neutral spines (`eval ρ t`):* Instead of substituting into a λ-body immediately, `eval ρ (.lam b)` allocates a *closure* `vlam ρ b` pairing the body with its semantic environment `ρ : List Val`, while eliminations blocked on open variables accumulate as *neutral* values `vneu` (`nvar k`, `napp n v`) that carry their *de Bruijn level* `k`—counted *inward from the root* of the context rather than outward from the nearest binder.
2. *Read-back without shifting (`quote l v`):* To read `vlam ρ b` back at binder depth `l`, `quote` creates a fresh neutral variable `x_l = vneu (nvar l)` at level `l`, evaluates `b` in `x_l :: ρ`, and wraps `.lam` around `quote (l + 1) …`. Because a level `k` is anchored to the root of the context, opening deeper binders `l + 1, l + 2, …` never changes `k`, so semantic environments never need `ren Nat.succ`! Only when `quote l` reaches a variable leaf `vneu (nvar k)` does it convert level `k` back into de Bruijn index `l - k - 1`.
3. *Step-by-step trace across two binders:* Take $`t = \lambda x.\,\lambda z.\,(\lambda y.\,x)\ z`, written with de Bruijn indices as `.lam (.lam (.app (.lam (.var 2)) (.var 0)))` (inside `λy`, `#0` is `y`, `#1` is `z`, and `#2` is `x`). Starting at `l = 0`, `eval [] t` returns `vlam [] (.lam …)`. Outer `quote 0` pushes `x₀ = vneu (nvar 0)` (`l` becomes `1`); inner `quote 1` pushes `z₁ = vneu (nvar 1)` (`l` becomes `2`, environment `[z₁, x₀]`). Evaluating `(.lam (.var 2))` captures `[z₁, x₀]`, and applying that closure to `z₁` extends the environment to `[z₁, z₁, x₀]`, where `.var 2` looks up `x₀ = vneu (nvar 0)` in one step with zero tree traversals. Finally, `quote 2 (vneu (nvar 0))` computes index `2 - 0 - 1 = 1`, returning `.lam (.lam (.var 1))` ($`\lambda x.\,\lambda z.\,x`). In type-directed NbE, quoting *every* value `v` of type $`\Pi x{:}A.\,B` as `.lam (quote (l + 1) (vapp v x_l))` simultaneously yields η-normal forms ($`f \mapsto \lambda x.\,f\,x`).

```lean -keep
namespace NbEWalkthrough

inductive Tm where
  | var (i : Nat)
  | lam (b : Tm)
  | app (f a : Tm)
  deriving DecidableEq, Repr

mutual
  inductive Neu where
    | nvar (lvl : Nat)
    | napp (fn : Neu) (arg : Val)

  inductive Val where
    | vneu (n : Neu)
    | vlam (env : List Val) (body : Tm)
end

def eval : Nat → List Val → Tm → Option Val
  | 0, _, _ => none
  | _ + 1, ρ, .var i => ρ[i]?
  | _ + 1, ρ, .lam b => some (.vlam ρ b)
  | n + 1, ρ, .app f a => do
      let vf ← eval n ρ f
      let va ← eval n ρ a
      match vf with
      | .vlam ρ' b => eval n (va :: ρ') b
      | .vneu neu => some (.vneu (.napp neu va))

mutual
  def quote : Nat → Nat → Val → Option Tm
    | 0, _, _ => none
    | n + 1, l, .vneu neu => quoteNeu n l neu
    | n + 1, l, .vlam ρ b => do
        let vb ← eval n (.vneu (.nvar l) :: ρ) b
        let tb ← quote n (l + 1) vb
        some (.lam tb)

  def quoteNeu : Nat → Nat → Neu → Option Tm
    | 0, _, _ => none
    | _ + 1, l, .nvar k => some (.var (l - k - 1))
    | n + 1, l, .napp fn arg => do
        let tf ← quoteNeu n l fn
        let ta ← quote n l arg
        some (.app tf ta)
end

def nbe (fuel : Nat) (t : Tm) : Option Tm := do
  let v ← eval fuel [] t
  quote fuel 0 v

example : nbe 8 (.lam (.app (.lam (.var 0)) (.var 0))) =
    some (.lam (.var 0)) := rfl

example :
    nbe 8 (.lam (.lam (.app (.lam (.var 2)) (.var 0)))) =
      some (.lam (.lam (.var 1))) := rfl

end NbEWalkthrough
```

In Exercise 8.1, build a declarative derivation of the annotated reader call before comparing your work with the run of the checker. In Exercises 8.2 and 8.3, predict the two comparisons before running Lean. Homework 8.4 adds an outer send form that checks the expanded pair at `Packet`. Homework 8.5 applies the same contract to Boolean negation. In each homework, the general equations preserve the checker’s answers for every context and budget. The executable examples let you test the consequences of those equations on particular inputs.

::::proofExercise
*Board Exercise 8.1 (Why `(λx. x) true` fails both modes without an annotation).* Trace both `Check.infer 8 [] (.app (.lam (.var 0)) (.lit true))` and `Check.check 8 [] (.app (.lam (.var 0)) (.lit true)) .bool`, explain why supplying expected type `.bool` to the outer application still fails, and write the minimal `E.ann` placement that makes synthesis return `.ok .bool`.

:::disclosure
Proof outline

1. In `infer`, `.app f a` immediately calls `inferCore` on the function `f = .lam (.var 0)`. Because bare `.lam` has no synthesis rule, `inferCore` returns `.mismatch`, which `Result.bind` propagates out of the application.
2. In `check` at target `.bool`, `.app` has no dedicated checking clause, so `checkCore` falls through to the direction-switch rule: it classifies `.bool` and then calls `inferCore` on `.app (.lam (.var 0)) (.lit true)`, hitting the very same `.mismatch` on the bare lambda because `.bool` constrains only the *codomain*, never the unknown domain of the function.
3. Placing the annotation on the function—`.app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true)`—lets `Ann` switch `.lam (.var 0)` into checking mode against `arr .bool .bool` and synthesize `.ok .bool` for the application.
:::
::::

# 8.9 New Lean Constructs in This Chapter
%%%
tag := "ch08-v2-s9"
number := false
%%%

The following constructs support the step bound, the two directions and the display of concrete runs.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * Fueled structural recursion
  * Recurse on the predecessor of the fuel even when the syntax argument grows.
  * 8.7
*
  * `mutual` definitions
  * Put cooperating functions in one block and check the decreasing argument across calls between them.
  * 8.7
*
  * `Result` with `ok`, `mismatch` and `exhausted`
  * Carry a value only on success and keep a failed test distinct from an unfinished run.
  * 8.7
*
  * `if h : a = b then … else …`
  * Test decidable equality and name its evidence inside each branch.
  * 8.7
*
  * `deriving DecidableEq, Repr`
  * Generate equality testing and printable representations when the fields support them.
  * 8.7
*
  * `instance : Monad Result`
  * Gives Lean the operations for composing responses and wrapping a success.
  * 8.7
*
  * `do` and `let … ← …`
  * Name the value from each successful premise and propagate the first failure or exhaustion.
  * 8.7
*
  * `unfold`
  * Replace a named definition in the goal with its body.
  * 8.7
*
  * `constructor`
  * Apply the goal type's constructor and make its required fields into goals.
  * 8.7
*
  * `#eval`
  * Run executable Lean code and display its result.
  * 8.7
:::

The exercise sheet, the homework sheet and their solutions are separate Lean files in the panel below the chapter.

The two directions and the role of annotations follow Löh, McBride and Swierstra, [§§2.3–2.4, pp. 1004–1007](https://www.andres-loeh.de/LambdaPi/LambdaPi.pdf#page=4). The move from rules to a program guided by user annotations also has a precedent in _The Hitchhiker's Guide to Logical Verification_, §10.6, pp. 148–150, where loop invariants guide a verification condition generator.
