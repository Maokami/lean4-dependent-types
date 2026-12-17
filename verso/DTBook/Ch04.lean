import VersoManual
import DTBook.Disclosure
import DTBook.Lang.DepMeta
import DTBook.Demo.Ch04
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Computation in Types" =>
%%%
tag := "ch04"
file := "chapter-04"
number := false
%%%

:::chapterGuide
*In this chapter.* Unify terms and types in one grammar, introduce universes, well-formed contexts, and conversion, and prove the embedding from Part 1.

*Prerequisites.* Part 1 (Chapters 1–3: simple typing, substitution, and type safety).

*Next.* Chapter 5 introduces dependent products and the dependent eliminator of Bool.
:::

*Lean 4* · [DTBook.Lang.Dep](lean/Dep.html) · [DTBook.Demo.Ch04](lean/Ch04.html) (embedding) · [All Lean sources](lean/index.html)

Can the signal reader choose the type of its reply by computing the input mode? Its two replies are a Boolean and a function. We put types and terms in one syntax, classify types by universes, and use conversion to compare the resulting types.

# 4.1 Two Branches, Two Types
%%%
tag := "ch04-v2-s1"
number := false
%%%

The signal reader has two modes. In immediate mode it returns the Boolean $`\mathsf{true}`; in query mode it returns the function $`\mathsf{flip}`, which the caller applies to a further signal. The natural program is $`\lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip}`, and Section 3.7 explained why Part 1 rejects it: the conditional rule asks for both branches at one type, and $`\mathsf{Bool}` is not $`\mathsf{Bool}\to\mathsf{Bool}`.

What the caller needs is a type that depends on the mode. Write it as a conditional:

$$`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})`

For the mode $`\mathsf{true}` this should be $`\mathsf{Bool}`, for $`\mathsf{false}` it should be $`\mathsf{Bool}\to\mathsf{Bool}`, and for a mode that is still a variable it should stay $`T(b)`. The chapter's question is whether this expression can be a type: can we write down the type of the signal reader's reply before we know the mode?

Three things stand in the way. In Part 1 terms and types live in two grammars, so a conditional cannot have types as branches; Section 4.2 merges the grammars. Once types are terms we must say which terms are types, since $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}` should not be one; Section 4.3 introduces universes and a judgment for contexts that make sense. And $`T(\mathsf{true})` is not literally $`\mathsf{Bool}` but a conditional that computes to it; Section 4.4 lets typing see through such computation by a relation called *conversion*. No answer of type $`T(b)` is built yet; Section 4.9 shows what blocks it, and Chapter 5 removes the block.

# 4.2 Terms and Types in One Grammar
%%%
tag := "ch04-v2-s2"
number := false
%%%

The language of Parts 2 and 3 has one syntactic category, *expressions*, containing both terms and types. Its whole grammar is declared here, once:

$$`\begin{aligned}e\ ::=\ &\#i\mid\mathsf{U}_i\mid\mathsf{Bool}\mid\mathsf{true}\mid\mathsf{false}\mid\Pi x{:}e.\,e\mid\lambda x.\,e\mid e\ e\mid\mathsf{if}\ e\ \mathsf{then}\ e\ \mathsf{else}\ e\\&\mid\mathsf{case}\ e\ \mathsf{return}\ z.e\ \mathsf{of}\ \mathsf{true}\Rightarrow e\mid\mathsf{false}\Rightarrow e\mid\Sigma x{:}e.\,e\mid\langle e,e\rangle\mid\mathsf{fst}\ e\mid\mathsf{snd}\ e\\&\mid\mathrm{Id}_e(e,e)\mid\mathsf{refl}\ e\mid\mathsf{transport}[z.e]\ e\ e\mid(e:e)\end{aligned}`

Chapter 10 adds natural numbers, Unit and Empty.

$$`e\ ::=\ \cdots\mid\mathsf{Nat}\mid0\mid S e\mid\mathsf{natrec}[z.e]\ e\ (k\ r.e)\ e\mid\mathsf{Unit}\mid\mathsf{tt}\mid\mathsf{Empty}\mid\mathsf{absurd}\ e\ e`

Variables are de Bruijn indices, as in Chapter 2; the names $`x` and $`z` only mark binders. The first line is this chapter's language: variables, universes $`\mathsf{U}_i`, $`\mathsf{Bool}` and its literals, products, abstractions, applications and conditionals. The remaining lines show what later chapters cover. The shared module contains all the rules. Chapters 5–8 explain the rules for the earlier constructors, and Chapter 10 explains the rules for the new natural number, Unit and Empty constructors. Chapter 7 writes transport as $`\mathsf{transport}[P]\ h\ r` with $`z` bound in $`P`. In Lean the grammar is `Dep.E` of `DTBook/Lang/Dep.lean`, and the blocks below list each constructor with its arity, which Lean checks:

```lean
namespace Dep

example : Nat → E := E.var
example : Nat → E := E.univ
example : E := E.bool
example : Bool → E := E.lit
example : E → E → E := E.pi
example : E → E := E.lam
example : E → E → E := E.app
example : E → E → E → E := E.ite
```

`E.pi A B` is $`\Pi x{:}A.\,B` with $`x` bound in `B`, and `E.lam b` is $`\lambda x.\,b`, without a type annotation, as in Part 1. The remaining constructors, and the chapters that explain them:

```lean
example : E → E → E → E → E := E.elim       -- Chapter 5
example : E → E → E := E.sigma               -- Chapter 6
example : E → E → E := E.pair
example : E → E := E.fst
example : E → E := E.snd
example : E → E → E → E := E.id              -- Chapter 7
example : E → E := E.refl
example : E → E → E → E := E.transport
example : E → E → E := E.ann                 -- Chapter 8
```

Chapter 10 adds the following constructors to the same expression type.

```lean -keep
example : E := E.nat
example : E := E.zero
example : E → E := E.succ
example : E → E → E → E → E := E.natrec
example : E := E.unit
example : E := E.tt
example : E := E.empty
example : E → E → E := E.absurd
```

Nothing in the grammar says that $`\mathsf{Bool}` is a type and $`\mathsf{true}` a term; both are expressions, and so is $`\mathsf{true}\ \mathsf{Bool}`. The typing judgment of Section 4.3 must rule out nonsense that the grammar admits.

The running examples keep their shape. The arrow is not a constructor: $`A\to B` abbreviates a product whose codomain ignores the bound variable, which with de Bruijn indices means raising every free index of $`B` by one so that $`B` does not see the new binder. The shared module defines `arr A B` as `E.pi A (ren Nat.succ B)`:

```lean
example :
    m = E.ite (E.lit false) (E.lit false) (E.lit true) :=
  rfl

example : flipBit =
    E.lam (E.ite (E.var 0) (E.lit false) (E.lit true)) :=
  rfl

example (b : E) :
    T b = E.ite b E.bool (arr E.bool E.bool) :=
  rfl
```

`T` is a Lean function that builds a tree, not a function of the object language: $`T(b)` abbreviates one conditional expression for each $`b`. Raising the indices of $`\mathsf{Bool}` changes nothing, so $`\mathsf{Bool}\to\mathsf{Bool}` is the product $`\Pi x{:}\mathsf{Bool}.\,\mathsf{Bool}`.

Renaming and substitution are defined as in Chapter 2, one clause per constructor. What is new is the number of binders. In Part 1 only λ bound a variable; now there are five binder positions: the body of an abstraction, the codomain of a product, the family of an eliminator, the second component of a Σ-type and the family of a transport. At each of them renaming passes `up ρ`, which keeps `#0` and sends `#(i+1)` to `#(ρ i + 1)`, and substitution passes `lift σ`, which keeps `#0` and sends `#(i+1)` to `σ i` with its free indices raised. Two of the five:

```lean
example (ρ : Nat → Nat) (A B : E) :
    ren ρ (E.pi A B) = E.pi (ren ρ A) (ren (up ρ) B) :=
  rfl

example (ρ : Nat → Nat) (P c t e : E) :
    ren ρ (E.elim P c t e) =
      E.elim (ren (up ρ) P) (ren ρ c) (ren ρ t) (ren ρ e) :=
  rfl
```

A forgotten `up` is an easy mistake, because the domain of a product sits outside its binder and the codomain inside. A concrete computation shows the difference:

```lean
example : ren Nat.succ (E.pi E.bool (T (E.var 0))) =
    E.pi E.bool (T (E.var 0)) :=
  rfl

example : ren Nat.succ (E.pi E.bool (T (E.var 1))) =
    E.pi E.bool (T (E.var 2)) :=
  rfl

example : inst (T (E.var 0)) m = T m :=
  rfl
```

In the first product $`\#0` is the product's own variable and stays; in the second $`\#1` is free and becomes $`\#2`. The last line is the instance $`T(z)[m/z]=T(m)`: `inst B a` replaces $`\#0` by `a` and lowers the other free indices, as in Chapter 2.

# 4.3 Universes and Well-Formed Contexts
%%%
tag := "ch04-v2-s3"
number := false
%%%

If types are expressions, “$`A` is a type” becomes a typing judgment about types whose elements are types. These are the *universes* $`\mathsf{U}_0,\mathsf{U}_1,\ldots`. The judgment $`\Gamma\vdash A:\mathsf{U}_i` reads “$`A` is a type of level $`i`”. $`\mathsf{Bool}` and $`\mathsf{Bool}\to\mathsf{Bool}` are types of level $`0`. $`\mathsf{U}_0` is a type of level $`1`.

Why not one universe with $`\mathsf{U}:\mathsf{U}`? Mimram's [§8.2.1](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=380) calls this the type-in-type rule and recalls Girard's result that it makes the system inconsistent, by a variant of Russell's paradox. The repair is a hierarchy $`\mathsf{U}_0:\mathsf{U}_1:\mathsf{U}_2:\cdots` in which a type built from types of levels $`i` and $`j` lives at level $`\max(i,j)`.

The second question is when a context makes sense. In Part 1 any list of types would do. Now a type may mention earlier variables: in $`b{:}\mathsf{Bool},\ r{:}T(b)` the type of $`r` refers to $`b`. The order matters. The reversed context $`r{:}T(b),\ b{:}\mathsf{Bool}` mentions $`b` before declaring it, and $`b{:}\mathsf{U}_0,\ r{:}T(b)` declares it with a type that makes the condition of $`T(b)` a non-Boolean. A context is *well formed*, written $`\vdash\Gamma`, when each of its types is a type in the context of the assumptions before it.

*Definition 4.1 (Well-formed contexts and universes).* The empty context is well formed. If $`\Gamma` is well formed and $`\Gamma\vdash A:\mathsf{U}_i` for some level $`i`, then $`\Gamma,x{:}A` is well formed, and no other context is:

$$`\dfrac{}{\vdash\cdot}\;\textsf{WF-Empty}\qquad\dfrac{\vdash\Gamma\qquad\Gamma\vdash A:\mathsf{U}_i}{\vdash\Gamma,x{:}A}\;\textsf{WF-Ext}`

In every context, $`\mathsf{Bool}` is a type of level $`0` and each universe is a type of the next level:

$$`\dfrac{}{\Gamma\vdash\mathsf{Bool}:\mathsf{U}_0}\;\textsf{Bool-Form}\qquad\dfrac{}{\Gamma\vdash\mathsf{U}_i:\mathsf{U}_{i+1}}\;\textsf{Univ}`

There is no cumulativity rule: from $`\Gamma\vdash A:\mathsf{U}_i` no rule concludes $`\Gamma\vdash A:\mathsf{U}_{i+1}`.

Rocq has such a rule; Agda by default and Lean do not, and neither do we (Mimram §8.2.4 compares the two choices). Product formation therefore lets its two parts live at different levels and takes the larger:

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash B:\mathsf{U}_j}{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_{\max(i,j)}}\;\Pi\textsf{-Form}`

Chapter 5 restates this rule in Definition 5.1, with the rules that build and apply functions, and explains why $`B` may mention $`x`. Here we need it for arrows: when $`A` and $`B` are types of levels $`i` and $`j`, so is $`A\to B` of level $`\max(i,j)`, and in particular $`\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_{\max(0,0)}=\mathsf{U}_0`.

The remaining rules are those of Part 1 in the new grammar:

$$`\dfrac{b\in\{\mathsf{true},\mathsf{false}\}}{\Gamma\vdash b:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{\Gamma\vdash c:\mathsf{Bool}\qquad\Gamma\vdash t:A\qquad\Gamma\vdash e:A}{\Gamma\vdash\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e:A}\;\textsf{If}`

$$`\dfrac{\Gamma=\Gamma_1,x{:}A,\Gamma_2\qquad\Gamma_2\ \text{has}\ i\ \text{entries}}{\Gamma\vdash\#i:{\uparrow}^{i+1}A}\;\textsf{Var}`

The If rule is that of Part 1, but $`A` may now be a universe. With $`A=\mathsf{U}_0` the conditional chooses between two types: the whole idea of $`T(b)`.

The variable rule needs a closer reading. Write $`{\uparrow}A` for $`A` with every free index raised by one (`ren Nat.succ A`), and $`{\uparrow}^{k}A` for $`k` raises. The type $`A` of $`x` was written in $`\Gamma_1`, where $`\#0` meant the newest assumption of $`\Gamma_1`. Seen from the whole context, that assumption lies behind $`x` and the $`i` entries of $`\Gamma_2`, so every free index of $`A` must be raised $`i+1` times. In $`b{:}\mathsf{Bool},\ r{:}T(b)`, newest first the list $`[T(\#0),\mathsf{Bool}]`, the variable $`r` is $`\#0` and receives the type $`T(\#1)`.

The typing judgment never inspects the whole context: the variable rule reads one position, and no rule asks for $`\vdash\Gamma`. Section 4.6 explains why.

# 4.4 Conversion
%%%
tag := "ch04-v2-s4"
number := false
%%%

The If rule makes $`T(\mathsf{true})` a type of level $`0`, but not the same type as $`\mathsf{Bool}`. Yet a value of type $`T(\mathsf{true})` should be a Boolean, and $`\mathsf{true}` should have the type $`T(\mathsf{true})`. We need a relation $`A\equiv B`, read “$`A` and $`B` are equal by computation”, and a rule that lets a term of type $`A` be used at type $`B`.

*Example 4.1.* In Chapter 1 the input line computed inside a conditional in two steps, $`\mathsf{if}\ m\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\to_v\mathsf{false}`. The type $`T(m)` has the same shape with types in the branches, and the same two computations apply:

$$`T(m)=\mathsf{if}\ m\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})\ \equiv\ \mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})\ \equiv\ \mathsf{Bool}`

The first equation computes inside the condition, where $`m` selects its else branch $`\mathsf{true}`; in Chapter 1 the step rule for the condition position did this job, and here a congruence rule does it. The second selects the then branch at the root. Nothing is executed; the two expressions just denote the same type.

Unlike execution, conversion computes anywhere, also in the domain of a product, and it is symmetric: to give $`\mathsf{true}` the type $`T(\mathsf{true})` we use $`\mathsf{Bool}\equiv T(\mathsf{true})`, the computation read backwards.

*Definition 4.2 (Conversion).* Conversion $`\equiv` is the least relation on expressions that contains the computation equations, is a congruence and is an equivalence. The computation equations of this chapter are

$$`(\lambda x.\,b)\,a\equiv b[a/x]\;\beta\qquad\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\equiv t\;\textsf{If-True}\qquad\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\equiv e\;\textsf{If-False}`

Congruence means one rule per constructor, relating two expressions with the same constructor and convertible parts; for conditionals and products

$$`\dfrac{c\equiv c'\qquad t\equiv t'\qquad e\equiv e'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\equiv\mathsf{if}\ c'\ \mathsf{then}\ t'\ \mathsf{else}\ e'}\;\textsf{Cong-If}\qquad\dfrac{A\equiv A'\qquad B\equiv B'}{\Pi x{:}A.\,B\equiv\Pi x{:}A'.\,B'}\;\textsf{Cong-}\Pi`

and likewise for every other constructor; a literal, a variable or a universe has no parts, and Refl covers it. Equivalence means

$$`\dfrac{}{A\equiv A}\;\textsf{Refl}\qquad\dfrac{A\equiv B}{B\equiv A}\;\textsf{Sym}\qquad\dfrac{A\equiv B\qquad B\equiv C}{A\equiv C}\;\textsf{Trans}`

Conversion enters typing through one rule:

$$`\dfrac{\Gamma\vdash t:A\qquad A\equiv B\qquad\Gamma\vdash B:\mathsf{U}_i}{\Gamma\vdash t:B}\;\textsf{Conv}`

Chapters 5–8 display the computation equations of their constructors, which the shared definition already contains. “Least” means that two expressions are convertible only if some finite derivation from these rules relates them. A positive fact is proved by exhibiting a derivation; a negative one such as $`\mathsf{Bool}\not\equiv\mathsf{Bool}\to\mathsf{Bool}` requires showing that no derivation exists, which Section 4.9 leaves out of scope.

The Conv rule reads: if (1) $`t` is an element of $`A`, (2) $`A` and $`B` are equal by computation, and (3) $`B` is a type, then $`t` is an element of $`B`. Premise (3) is needed because conversion does not know which expressions are types. By If-True read backwards, $`\mathsf{Bool}\equiv\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`. Without premise (3), Conv would give $`\vdash\mathsf{true}:\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{true}`, whose right side is not a type: to form it, the If rule would need the literal $`\mathsf{true}` to be a type of the same level as $`\mathsf{Bool}`. Chapter 9 meets this expression again, in a checker that forgets to classify the expected type. Mimram's §8.1.7 avoids the premise by typing conversion, $`\Gamma\vdash A=B:\mathsf{Type}`.

Execution in Part 2 is call by value, and its rules for applications and conditionals are those of Chapters 1 and 2:

$$`\dfrac{f\to_v f'}{f\,a\to_v f'\,a}\;\textsf{App-Fun}\qquad\dfrac{v\ \text{value}\qquad a\to_v a'}{v\,a\to_v v\,a'}\;\textsf{App-Arg}\qquad\dfrac{v\ \text{value}}{(\lambda x.\,b)\,v\to_v b[v/x]}\;\beta`

$$`\dfrac{c\to_v c'}{\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v\mathsf{if}\ c'\ \mathsf{then}\ t\ \mathsf{else}\ e}\;\textsf{If-Cond}\qquad\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v t\;\textsf{If-True}\qquad\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ t\ \mathsf{else}\ e\to_v e\;\textsf{If-False}`

The computation rules β, If-True and If-False share their names with the equations of Definition 4.2, and the context says which judgment a name means. The position rules App-Fun, App-Arg and If-Cond correspond to congruences instead; If-Cond, for instance, to Cong-If with Refl for the branches. So every step is matched by a conversion, but not conversely. What changes is the set of values: besides literals and abstractions, universes, $`\mathsf{Bool}` and products are values, because a function may now take a type as its argument. $`(\lambda X.\,\mathsf{true})\ \mathsf{Bool}` is closed and has the type $`\mathsf{Bool}`, since $`\Pi X{:}\mathsf{U}_0.\,\mathsf{Bool}` is a type of level $`1`. If $`\mathsf{Bool}` were not a value, App-Arg would need a step from it and β would not apply, so this typed term would be stuck.

```lean
example :
    Step (E.app (E.lam (E.lit true)) E.bool) (E.lit true) :=
  Step.beta Value.bool

example : Steps (E.app flipBit m) (E.lit false) :=
  Steps.head (Step.appArg Value.lam Step.iteFalse)
    (Steps.head (Step.beta Value.lit)
      (Steps.head Step.iteTrue Steps.refl))
```

The second block is Chapter 2's $`\mathsf{flip}\ m\to_v\mathsf{flip}\ \mathsf{true}\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\to_v\mathsf{false}`, unchanged in the new grammar.

# 4.5 Deriving the Type of a Reply
%%%
tag := "ch04-v2-s5"
number := false
%%%

*Theorem 4.3 (The family of reply types).* Let $`\Gamma` be well formed. If $`\Gamma\vdash b:\mathsf{Bool}`, then $`\Gamma\vdash T(b):\mathsf{U}_0`. Moreover $`T(\mathsf{true})\equiv\mathsf{Bool}` and $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`.

*Proof.* Formation is one use of the If rule with $`A=\mathsf{U}_0`. Its premises are the hypothesis $`\Gamma\vdash b:\mathsf{Bool}`, $`\Gamma\vdash\mathsf{Bool}:\mathsf{U}_0` by Bool-Form, and $`\Gamma\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_0` by Π-Form from Bool-Form in $`\Gamma` and in $`\Gamma,x{:}\mathsf{Bool}`, at level $`\max(0,0)=0`. The conversions are If-True and If-False. $`\square`

The instance that answers the chapter's question has a variable as the mode. The context $`b{:}\mathsf{Bool}` is well formed by WF-Ext from WF-Empty and Bool-Form, the variable rule gives $`b:{\uparrow}\mathsf{Bool}=\mathsf{Bool}`, and every leaf of the derivation is an axiom:

$$`\dfrac{\dfrac{}{b{:}\mathsf{Bool}\vdash b:\mathsf{Bool}}\;\textsf{Var}\qquad\dfrac{}{b{:}\mathsf{Bool}\vdash\mathsf{Bool}:\mathsf{U}_0}\;\textsf{Bool-Form}\qquad\dfrac{b{:}\mathsf{Bool}\vdash\mathsf{Bool}:\mathsf{U}_0\qquad b{:}\mathsf{Bool},x{:}\mathsf{Bool}\vdash\mathsf{Bool}:\mathsf{U}_0}{b{:}\mathsf{Bool}\vdash\mathsf{Bool}\to\mathsf{Bool}:\mathsf{U}_{\max(0,0)}}\;\Pi\textsf{-Form}}{b{:}\mathsf{Bool}\vdash T(b):\mathsf{U}_0}\;\textsf{If}`

Nothing is known about $`b`, and still $`T(b)` is a type of level $`0`. By WF-Ext the context $`b{:}\mathsf{Bool},\ r{:}T(b)` is now well formed, and it is the context in which Chapter 5 checks the signal reader's reply.

The second derivation gives a known term a type that is a conditional: $`\vdash\mathsf{true}:T(\mathsf{true})`. The If rule cannot help, because $`\mathsf{true}` is not a conditional. The Lit rule gives $`\mathsf{true}:\mathsf{Bool}`, and Conv moves it, with premise (2) the equation If-True read backwards by Sym and premise (3) the formation part of Theorem 4.3:

$$`\dfrac{\dfrac{}{\vdash\mathsf{true}:\mathsf{Bool}}\;\textsf{Lit}\qquad\dfrac{T(\mathsf{true})\equiv\mathsf{Bool}}{\mathsf{Bool}\equiv T(\mathsf{true})}\;\textsf{Sym}\qquad\dfrac{\vdash\mathsf{true}:\mathsf{Bool}\quad\cdots}{\vdash T(\mathsf{true}):\mathsf{U}_0}\;\textsf{If}}{\vdash\mathsf{true}:T(\mathsf{true})}\;\textsf{Conv}`

$`\vdash\mathsf{flip}:T(\mathsf{false})` is derived the same way with If-False, and $`\vdash\mathsf{true}:T(m)` with the chain of Example 4.1 in place of a single equation. In each case the typing derivation has one rule; the work lies in the conversion.

# 4.6 Lean: Judgments and Well-Formedness
%%%
tag := "ch04-v2-s6"
number := false
%%%

The shared module declares the rules of Sections 4.3 and 4.4 as three inductive relations, one constructor per rule: the typing judgment `Has Γ t A`, well-formedness `WF Γ` and conversion `Conv A B`. A context is a list with the newest assumption first, so `A :: Γ` is $`\Gamma,x{:}A`. Each rule of this chapter, as an `example` whose proof is the constructor:

```lean
example : WF [] :=
  WF.nil

example (hΓ : WF Γ) (hA : Has Γ A (E.univ i)) :
    WF (A :: Γ) :=
  WF.cons hΓ hA

example : Has Γ E.bool (E.univ 0) :=
  Has.bool

example : Has Γ (E.univ i) (E.univ (i + 1)) :=
  Has.univ

example (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ j)) :
    Has Γ (E.pi A B) (E.univ (max i j)) :=
  Has.pi hA hB

example : Has Γ (E.lit b) E.bool :=
  Has.lit

example (hc : Has Γ c E.bool) (ht : Has Γ t A)
    (he : Has Γ e A) :
    Has Γ (E.ite c t e) A :=
  Has.ite hc ht he

example (h : Lookup Γ i A) : Has Γ (E.var i) A :=
  Has.var h

example : Lookup (A :: Γ) 0 (ren Nat.succ A) :=
  Lookup.here

example (ht : Has Γ t A) (hc : Conv A B)
    (hB : Has Γ B (E.univ i)) :
    Has Γ t B :=
  Has.conv ht hc hB
```

A level is a `Nat`, and the conclusion of `Has.pi` contains `max i j`, Lean's maximum of two natural numbers. The variable rule is split in two: `Lookup` finds a position and raises the stored type once per entry passed, `here` for the newest and `there` for each older one, and `Has.var` turns the lookup into a typing. The conversion rules used in this chapter:

```lean
example : Conv A A := Conv.refl
example (h : Conv A B) : Conv B A := Conv.symm h
example (h₁ : Conv A B) (h₂ : Conv B C) : Conv A C :=
  Conv.trans h₁ h₂

example : Conv (E.app (E.lam b) a) (inst b a) := Conv.beta
example : Conv (E.ite (E.lit true) t e) t := Conv.iteTrue
example : Conv (E.ite (E.lit false) t e) e := Conv.iteFalse

example (hc : Conv c c') (ht : Conv t t') (he : Conv e e') :
    Conv (E.ite c t e) (E.ite c' t' e') :=
  Conv.ite hc ht he

example (hA : Conv A A') (hB : Conv B B') :
    Conv (E.pi A B) (E.pi A' B') :=
  Conv.pi hA hB
```

*Two judgments, two definitions.* `Has` never mentions `WF`, and `WF` uses `Has` in a premise. Mimram's [§8.1.5](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) instead defines the three judgments at once, so that its variable rule can ask for a well-formed context. Lean can declare such definitions with `mutual … end`, but its `induction` tactic refuses them, stopping with “The `induction` tactic does not support the type … because it is mutually inductive”. The lemmas that renaming and substitution preserve typing, Chapter 5's substitution lemma among them, are inductions on derivations; with the judgments split, each is a plain `induction`, as in `Has.rename` and `Has.subst` of `DTBook/Lang/DepMeta.lean`. The price is that `Has` also derives judgments in contexts that make no sense, so theorems that care assume `WF Γ` or are read for well-formed contexts; Chapter 5 shows such a meaningless derivation.

A level computed by `max` must match the goal's level. When the premises fix both levels, Lean computes the maximum itself:

```lean
example : Has [] (arr E.bool E.bool) (E.univ 0) :=
  Has.pi Has.bool Has.bool
```

Lean's computation stops at variables, however. `max i i` equals `i` for every `i`, but that is a fact about numbers, not something unfolding `max` reveals, so a product of two types of an unknown level `i` is rejected at level `i`:

```lean -keep +error
example (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ i)) :
    Has Γ (E.pi A B) (E.univ i) :=
  Has.pi hA hB
```

Lean reports a mismatch between `E.univ (max i i)` and `E.univ i`. The same happens when a premise is a variable read from the context: Lean must match `max ?i ?j` with the goal's level before it has computed the lookup that fixes `?i` and `?j`. The remedy is to state the level equation as a separate goal:

```lean
theorem Has.piAtLevel (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ j)) (hk : max i j = k) :
    Has Γ (E.pi A B) (E.univ k) := by
  rw [← hk]
  exact Has.pi hA hB

example (hA : Has Γ A (E.univ i))
    (hB : Has (A :: Γ) B (E.univ i)) :
    Has Γ (E.pi A B) (E.univ i) :=
  Has.piAtLevel hA hB (by omega)
```

`rw [← hk]` replaces `k` in the goal by `max i j`, where `Has.pi` fits. Two new tactics prove such equations. `omega` proves linear arithmetic over natural numbers and integers, with variables, numerals, `+`, `≤`, `<`, `=`, `max` and `min`; it proves `max i i = i` and `max i j = max j i`, but no equation between expressions. `decide` proves a proposition without free variables by evaluating Lean's decision procedure for it, such as `max 1 0 = 1` or `T (E.lit true) ≠ E.bool`; it fails on `max i i = i`, whose variable it cannot evaluate.

The derivations of Section 4.5 become Lean terms:

```lean
theorem familyIsType :
    Has [E.bool] (T (E.var 0)) (E.univ 0) :=
  Has.ite (Has.var Lookup.here) Has.bool
    (Has.pi Has.bool Has.bool)

theorem trueAtTrue : Has [] (E.lit true) (T (E.lit true)) :=
  Has.conv Has.lit (Conv.symm T_true) (T_typed Has.lit)

example : WF [T (E.var 0), E.bool] :=
  WF.cons (WF.cons WF.nil Has.bool) familyIsType

example :
    Has [T (E.var 0), E.bool] (E.var 0) (T (E.var 1)) :=
  Has.var Lookup.here
```

`familyIsType` and `trueAtTrue` are the two trees of Section 4.5; Lean computes `ren Nat.succ E.bool` to `E.bool`, so `Lookup.here` fits. `T_true`, `T_false` and `T_typed` are the shared module's names for the three parts of Theorem 4.3. The last two examples check $`b{:}\mathsf{Bool},\ r{:}T(b)`: it is well formed, and $`r` receives the raised type $`T(\#1)`.

*The direction of a conversion.* `T_true` is stated from the redex to its result, `Conv (T (E.lit true)) E.bool`, while `Has.conv` needs a conversion from the type we have to the type we want. To move `true` from `Bool` to `T(true)` the forward fact is rejected:

```lean -keep +error
example : Has [] (E.lit true) (T (E.lit true)) :=
  Has.conv Has.lit T_true (T_typed Has.lit)
```

Lean reports that `T_true` has type `Conv (T (E.lit true)) E.bool` where `Conv E.bool (T (E.lit true))` is expected. The fix is `Conv.symm`. A good habit is to state every computation equation from redex to result, as execution goes, and to apply `Conv.symm` where a type must grow; turning `T(true)` into `Bool`, as a caller of Chapter 5's reader does, needs no `symm`.

*Computing inside a type.* Example 4.1 becomes a chain of `Conv.trans` whose links are either an equation at the root or a congruence that wraps an equation and keeps the other parts with `Conv.refl`. The arguments of the congruence mark the position of the computation:

```lean
example : Conv (T m) E.bool :=
  Conv.trans
    (Conv.ite Conv.iteFalse Conv.refl Conv.refl)
    Conv.iteTrue

example : Has [] (E.lit true) (T m) :=
  Has.conv Has.lit
    (Conv.symm (Conv.trans T_m T_true))
    (T_typed m_typed)
```

The first argument of `Conv.ite` is the condition, where `Conv.iteFalse` rewrites $`m` to $`\mathsf{true}`; the branches stay. The second link is If-True at the root. The shared module names the first link `T_m`, and the second block uses it.

Lean has a hierarchy of universes too. `Bool : Type`, `Type : Type 1`, `Type 1 : Type 2`, and so on, with `Type` short for `Type 0`; propositions live in `Prop : Type`. Lean writes `Sort u` to include `Prop`: `Sort 0` is `Prop` and `Sort (u + 1)` is `Type u`. A function type whose codomain is a proposition is itself a proposition; any other function type lives at the larger level of its domain and codomain, as in Π-Form:

```lean
end Dep

namespace LeanTypes

example : Type := Bool → Bool
example : Type 1 := Type
example : Sort 1 := Bool
example : Type 1 := (X : Type) → X → X

end LeanTypes
```

The last line is Lean's version of $`\Pi X{:}\mathsf{U}_0.\,X\to X:\mathsf{U}_1`, which Section 4.9 derives in our language. Lean has no cumulativity either:

```lean -keep +error
example : Type 1 := Bool
```

Lean reports that `Bool` has type `Type` where `Type 1` is expected; `ULift` moves a small type up explicitly. Unlike ours, Lean's levels may be variables, and its `Prop` is impredicative: `∀ p : Prop, p → p` is itself a proposition (Section 12.2 of _The Hitchhiker's Guide_).

# 4.7 Embedding Part 1 into Part 2
%%%
tag := "ch04-v2-s7"
number := false
%%%

If the new language could not type $`\mathsf{flip}` and $`m`, Chapters 1–3 would have been a detour. The two languages are related by a translation $`\ulcorner t\urcorner`, read “the embedding of $`t`”. It changes only the type constructors: $`\ulcorner\mathsf{Bool}\urcorner=\mathsf{Bool}`, an arrow becomes the arrow of the new grammar, terms keep their shape and indices, and $`\ulcorner\Gamma\urcorner` translates each assumption. The companion file `DTBook/Demo/Ch04.lean` defines the translations by structural recursion:

```lean
namespace Dep

example : embedTy Simple.Ty.bool = E.bool :=
  rfl

example (A B : Simple.Ty) :
    embedTy (Simple.Ty.arr A B) =
      arr (embedTy A) (embedTy B) :=
  rfl

example (b : Simple.Tm) :
    embed (Simple.Tm.lam b) = E.lam (embed b) :=
  rfl

example (Γ : List Simple.Ty) : embedCtx Γ = Γ.map embedTy :=
  rfl
```

*Theorem 4.4 (Embedding).* If $`\Gamma\vdash t:A` in Part 1, then $`\ulcorner\Gamma\urcorner\vdash\ulcorner t\urcorner:\ulcorner A\urcorner` in Part 2. The arrow is translated as $`\ulcorner A\to B\urcorner=\mathsf{arr}\ \ulcorner A\urcorner\ \ulcorner B\urcorner`.

The care is in the arrow. Translating it as a product of the same two trees, without raising the codomain's indices, works for Part 1 only because simple types have no variables. Take the context $`x{:}\mathsf{Bool}` and the type $`T(x)\to T(x)` of a function from replies in mode $`x` to replies in the same mode, Chapter 5's post-processor $`\mathsf{post}`. With $`x=\#0` the naive tree is $`\Pi(T(\#0)).\,T(\#0)`. In the codomain, however, $`\#0` is the reply that the product binds, and $`x` has become $`\#1`. The codomain now uses the reply as a condition, and its formation breaks: the variable rule gives the reply the type $`T(\#1)`, and the If rule needs a $`\mathsf{Bool}`. The correct translation is $`\Pi(T(\#0)).\,T(\#1)`, which is what `arr` produces:

```lean
example : arr (T (E.var 0)) (T (E.var 0)) =
    E.pi (T (E.var 0)) (T (E.var 1)) :=
  rfl

example : Lookup [T (E.var 0), E.bool] 0 (T (E.var 1)) :=
  Lookup.here

example : Has [E.bool] (arr (T (E.var 0)) (T (E.var 0)))
    (E.univ 0) :=
  Has.pi (T_typed (Has.var Lookup.here))
    (T_typed (Has.var (Lookup.there Lookup.here)))

example :
    inst (E.pi (T (E.var 0)) (T (E.var 0))) (E.lit true) =
      E.pi (T (E.lit true)) (T (E.var 0)) :=
  rfl
```

The second example is the obstacle: in the codomain's context, `#0` has the type $`T(\#1)`. No rule gives it $`\mathsf{Bool}`; that no chain of conversions does either is the negative fact $`T(\#1)\not\equiv\mathsf{Bool}`, out of scope as Section 4.9 explains. The third example derives the correct type. The last shows what the naive tree means once the mode is known: substituting $`\mathsf{true}` for $`x` gives $`\Pi r{:}T(\mathsf{true}).\,T(r)`, a function whose result type depends on the reply it receives. That is not $`T(\mathsf{true})\to T(\mathsf{true})`: where the mistake type-checks, it means something else.

*Proof.* By induction on the derivation of $`\Gamma\vdash t:A`. Two facts about translated types, both by induction on the simple type, are used throughout. A translated type is closed, so raising does not change it, $`{\uparrow}\ulcorner A\urcorner=\ulcorner A\urcorner`, and $`\ulcorner A\to B\urcorner=\Pi x{:}\ulcorner A\urcorner.\,\ulcorner B\urcorner`. And a translated type is a type of level $`0` in every context: $`\mathsf{Bool}` by Bool-Form, an arrow by Π-Form at level $`\max(0,0)=0`.

*Case LIT and Case IF.* The rules of the two parts are the same, and the induction hypotheses supply the premises.

*Case VAR.* Part 1 finds $`A` at position $`i` of $`\Gamma`; Part 2 finds $`\ulcorner A\urcorner` at the same position of $`\ulcorner\Gamma\urcorner`, raised once per position passed. A closed type is unchanged by raising, so the variable receives $`\ulcorner A\urcorner`.

*Case LAM.* Part 1's λ rule has one premise, whose translation is the induction hypothesis $`\ulcorner\Gamma\urcorner,x{:}\ulcorner A\urcorner\vdash\ulcorner b\urcorner:\ulcorner B\urcorner`. Part 2's λ rule, Π-Intro in Chapter 5, also asks that the product $`\Pi x{:}\ulcorner A\urcorner.\,\ulcorner B\urcorner` be a type. That premise comes from the closed types, not from the derivation: both parts are types of level $`0` in every context, so Π-Form applies.

*Case APP.* The induction hypotheses give $`\ulcorner f\urcorner:\ulcorner A\to B\urcorner` and $`\ulcorner a\urcorner:\ulcorner A\urcorner`. Part 2's application rule, Π-Elim in Chapter 5, substitutes the argument into the codomain $`{\uparrow}\ulcorner B\urcorner`, in which the bound variable does not occur, and the result is $`\ulcorner B\urcorner`. $`\square`

The Lean proof is `embed_typed` in the companion file: `embed_lookup` is Case VAR, `embedTy_typed` gives the formation premise of Case LAM, and Case APP rewrites with the shared law `inst_ren_succ`, which says that instantiating a raised expression gives the expression back. The file also proves that translated contexts are well formed:

```lean
example (h : Simple.HasType Γ t A) :
    Has (embedCtx Γ) (embed t) (embedTy A) :=
  embed_typed h

example : WF (embedCtx Γ) :=
  embedCtx_wf Γ
```

:::disclosure
Lean 4 formalization · `Dep.embed_typed`

The companion module `DTBook.Demo.Ch04` defines the embedding `embed` and proves `embedCtx_wf` and `embed_typed` for every Part 1 typing derivation. [View full proof](lean/Ch04.html#embed_typed).
:::

The translations of $`m` and $`\mathsf{flip}` are the trees `m` and `flipBit` of the shared module, and Chapter 2's derivation of $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}` translates:

```lean
example : embed Simple.m = m := rfl
example : embed Simple.flipBit = flipBit := rfl

theorem flipFromPart1 :
    Has [] flipBit (arr E.bool E.bool) := by
  show Has (embedCtx []) (embed Simple.flipBit)
    (embedTy (Simple.Ty.arr Simple.Ty.bool Simple.Ty.bool))
  exact embed_typed Simple.flipBit_typed
```

`show` restates the goal in the form in which `embed_typed` concludes; both forms compute to the same trees. The homework sheet does the same for $`\mathsf{let}\ s=m\ \mathsf{in}\ \mathsf{flip}\ s`.

Theorem 4.4 transfers derivations, not theorems: Corollary 3.4 says nothing about programs only the new language can type, such as Chapter 5's reader. Nor is the converse claimed: $`\mathsf{flip}` also has the type $`T(\mathsf{false})`, which translates no simple type.

# 4.8 Three Kinds of Sameness
%%%
tag := "ch04-v2-s8"
number := false
%%%

This chapter has used three relations that deserve the word “equal”.

*Equality of syntax trees.* `T (E.lit true) = E.bool` is a Lean proposition about two values of the Lean type `E`, and it is false: one tree is a conditional, the other a constant. Lean decides such equations, because `E` derives `DecidableEq`, and `decide` proves the disequation.

*Conversion.* $`T(\mathsf{true})\equiv\mathsf{Bool}`, in Lean `Conv (T (E.lit true)) E.bool`, is a judgment of the object language, and it holds by If-True. Nobody computes it for us: we build a derivation and Lean checks that it is made of constructors of `Conv`. The relation means exactly what Definition 4.2 allows; for instance it has no η rule relating $`\lambda x.\,f\,x` and $`f`.

*Definitional equality in Lean.* When Lean accepts `rfl` as a proof of the proposition `a = b`, or a term of type `A` where `B` is expected, it has judged the two sides definitionally equal: they compute to the same term by Lean's own rules of unfolding definitions, β-reduction and matching on constructors. This relation belongs to Lean, and Lean's type checker checks it with its own algorithm, without a derivation from us. It is why `inst (T (E.var 0)) m = T m` held by `rfl` in Section 4.2.

The command `#reduce e` computes `e` as far as Lean's definitional equality allows and prints the result. On our `T` it unfolds the Lean function and stops at the object-language conditional:

```lean
#reduce T (E.lit true)

example : T (E.lit true) ≠ E.bool := by
  decide

example : Conv (T (E.lit true)) E.bool :=
  T_true
```

The output `(E.lit true).ite E.bool (E.bool.pi E.bool)` is the tree `E.ite (E.lit true) E.bool (E.pi E.bool E.bool)`; Lean prints `E.ite c t e` as `c.ite t e`, with the first explicit argument in front. The arrow has become a product, because `arr` and `ren` are Lean functions, but the conditional has not become `E.bool`, because If-True is a constructor of `Conv`, not a computation that Lean performs.

Lean can also choose a type by a conditional, and then Lean itself computes the choice. A function from `Bool` into `Type`, defined by cases on its argument, is a *large elimination*: it eliminates a Boolean into a universe rather than into a type of data.

```lean
end Dep

namespace LeanTypes

def T (b : Bool) : Type := if b then Bool else (Bool → Bool)

#reduce (types := true) T true

example : T true := true
example : T false := fun x => !x
example : T true = Bool := rfl

end LeanTypes
```

`#reduce` normally leaves types alone; the option `(types := true)` makes it compute inside them, and it prints `Bool`. Here `T true` and `Bool` are definitionally equal, so `true` is accepted at type `T true` without a conversion step. Because Lean judges `T true` and `Bool` definitionally equal, `rfl` proves the equation `T true = Bool` for its own `T`; for our `T` the corresponding fact is a conversion that we derive.

Lean's definitional equality also contains two rules that are not computation: η for functions, which makes `fun x => f x` and `f` equal, and proof irrelevance, which makes any two proofs of one proposition equal.

```lean
example (f : Nat → Nat) : (fun x => f x) = f := rfl

example (p q : 2 + 2 = 4) : p = q := rfl
```

Neither carries over. Definition 4.2 has no η rule and no rule of proof irrelevance: two proof terms of one identity type of Chapter 7 are not convertible merely because they have the same type. A Lean intuition such as “obviously the same function” proves nothing about $`\equiv`.

:::table +header
*
  * Sameness
  * Symbol
  * Relates
  * Decided by
  * Example
*
  * Equality of syntax trees
  * `a = b` on `E`
  * Lean values of type `E`
  * Lean (`decide`)
  * `T (E.lit true) ≠ E.bool`
*
  * Conversion
  * $`A\equiv B`, `Conv A B`
  * expressions of the object language
  * us, with a derivation
  * $`T(\mathsf{true})\equiv\mathsf{Bool}`
*
  * Definitional equality
  * accepted by `rfl`
  * Lean terms
  * Lean's type checker
  * `inst (T (E.var 0)) m = T m`
:::

Chapter 7 adds a fourth: an object-language term $`h:\mathrm{Id}_A(a,b)`, evidence of an equation that a program can receive, pass on and use.

# 4.9 Edge Cases and Limits
%%%
tag := "ch04-v2-s9"
number := false
%%%

The chapter has a type for the signal reader's reply but has yet to implement the device. $`\lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip}` still fails, and conversion does not rescue it, because the If rule gives both branches one type $`A`:

```lean
namespace Dep

example (hb : Has Γ b E.bool)
    (ht : Has Γ (E.lit true) A) (he : Has Γ flipBit A) :
    Has Γ (E.ite b (E.lit true) flipBit) A :=
  Has.ite hb ht he
```

The candidate is $`A=T(b)`. In the context $`b{:}\mathsf{Bool}`, conversion turns $`\mathsf{true}:\mathsf{Bool}` into $`\mathsf{true}:T(\mathsf{true})` but not into $`\mathsf{true}:T(b)`, since no computation equation, read from left to right, reduces a conditional on a variable. In the then branch we know that $`b` is $`\mathsf{true}`, but the If rule checks both branches in the same context at the same type and never uses that knowledge. Chapter 5 adds a dependent eliminator that checks each branch against the family at its own literal.

*An open family does not compute.* For $`T(\#0)` execution has no step: If-Cond needs a step of the condition, and If-True and If-False need a literal.

```lean
theorem T_var_no_step : ¬ Step (T (E.var 0)) e := by
  intro h
  cases h with
  | iteCond h => cases h
```

`cases h` tries every constructor of `Step` that could step a conditional; only `iteCond` fits, and its premise, a step from `E.var 0`, has no constructor. In conversion, likewise, no computation equation has a conditional on a variable as its left side, so $`T(b)` is not computed to either branch type. Conversion can still give an answer $`r:T(b)` a type that computes to $`T(b)`, such as $`\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ T(b)\ \mathsf{else}\ T(b)`, but using it as a Boolean or a function requires branching on the mode, which the If rule does not exploit.

*Computation in the domain.* $`\Pi z{:}T(\mathsf{true}).\,\mathsf{Bool}` and $`\Pi z{:}\mathsf{Bool}.\,\mathsf{Bool}` are convertible by Cong-Π, with If-True in the domain:

```lean
example : Conv (E.pi (T (E.lit true)) E.bool)
    (E.pi E.bool E.bool) :=
  Conv.pi T_true Conv.refl
```

A comparison confined to the outermost position stops at both products and sees two different trees. The computation is in the domain of the first product, where If-True reduces the conditional to the Boolean type. Cong-Π lifts that equality to the whole product while leaving the codomain fixed. Chapter 8’s checker must find this conversion on its own.

*No rule gives $`\mathsf{U}_0:\mathsf{U}_0`.* Univ gives $`\mathsf{U}_0:\mathsf{U}_1`; that no chain of conversions reaches $`\mathsf{U}_0:\mathsf{U}_0` needs $`\mathsf{U}_0\not\equiv\mathsf{U}_1`, a separation discussed below.

*Two ways to classify a product.* Barendregt’s λ-cube classifies products by two sorts, $`\ast` for types and $`\square` for kinds. A rule $`(s_1,s_2)` forms $`\Pi x{:}A.\,B` from $`A:s_1` and $`B:s_2` and puts it in $`s_2`; System F has the first two rules of the table. By its rule $`(\square,\ast)`, the polymorphic identity type $`\Pi\alpha{:}\ast.\,\alpha\to\alpha` is in $`\ast`, among the types it quantifies over: it is impredicative, like Lean's `Prop`.

:::table +header
*
  * Rule
  * Functions
  * Example
*
  * $`(\ast,\ast)`
  * from terms to terms
  * $`\mathsf{Bool}\to\mathsf{Bool}`
*
  * $`(\square,\ast)`
  * from types to terms
  * $`\Pi\alpha{:}\ast.\,\alpha\to\alpha`
*
  * $`(\square,\square)`
  * from types to types
  * $`\ast\to\ast`
*
  * $`(\ast,\square)`
  * from terms to types
  * $`\mathsf{Bool}\to\ast`
:::

Our Π-Form takes the maximum of both levels, and the domain $`\mathsf{U}_0` lives in $`\mathsf{U}_1`, so the same type lands one level up:

```lean
theorem polyIdBody :
    Has [E.univ 0] (arr (E.var 0) (E.var 0)) (E.univ 0) :=
  Has.piAtLevel (Has.var Lookup.here)
    (Has.var (Lookup.there Lookup.here)) (by decide)

example : Has [] (E.pi (E.univ 0) (arr (E.var 0) (E.var 0)))
    (E.univ 1) :=
  Has.piAtLevel Has.univ polyIdBody (by decide)

end Dep
```

In `polyIdBody` the context is $`X{:}\mathsf{U}_0`; the domain $`X` is $`\#0`, of type $`{\uparrow}\mathsf{U}_0=\mathsf{U}_0`, and under the arrow's binder $`X` is $`\#1`. The outer product has levels $`1` and $`0`, and `decide` proves `max 1 0 = 1`.

*Beyond this chapter.* Several facts the chapter needed are negative: $`T(\#1)\not\equiv\mathsf{Bool}` in Section 4.7, that $`\mathsf{true}` is not a type for premise (3) of Conv, and $`\mathsf{U}_i\not\equiv\mathsf{U}_{i+1}`. The standard tool is confluence (the Church–Rosser property) of the computation equations read left to right: convertible expressions compute to a common expression. A universe and $`\mathsf{Bool}` compute only to themselves and a product only to products, so convertible expressions of these forms share their outermost constructor, and two universes also their level; convertible products need not be equal trees, as the domain example shows. $`T(\#1)` and $`\mathsf{Bool}` contain nothing to compute and differ, so they could not compute to a common expression either. Confluence, usually proved by parallel reduction, is beyond this book's scope; Chapter 5 points to the literature. Chapter 8's checker works around the gap with a budget of steps and an answer “exhausted”.

Homework 4.7 asks for a separation result about execution. No execution step leaves a universe, so every finite execution from it ends at that same universe. If two universes have a common execution result, their levels must agree. Conversion also allows equations backwards and inside expressions. Even a universe can be related to a conditional that reduces to it, so the execution argument leaves separation under conversion open.

# 4.10 New Lean Constructs in This Chapter
%%%
tag := "ch04-v2-s10"
number := false
%%%

Later chapters use these constructs without further explanation.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * Two inductive judgments
  * `WF` uses `Has` in a premise and `Has` does not mention `WF`, so each is proved about by plain `induction`, which refuses mutually inductive definitions.
  * 4.6
*
  * `Nat` levels and `max`
  * Universe levels are natural numbers, and the level of a product is `max i j`.
  * 4.6
*
  * `omega`
  * Proves linear arithmetic over `Nat` and `Int`, with variables, `max` and `min`.
  * 4.6
*
  * `decide`
  * Proves a closed decidable proposition, such as `max 0 0 = 0` or a disequation of syntax trees, by evaluating its decision procedure.
  * 4.6, 4.8
*
  * `Type`, `Type u`, `Sort u`
  * Lean's universes: `Sort 0` is `Prop`, `Sort (u + 1)` is `Type u`, and `Type u : Type (u + 1)`; there is no cumulativity.
  * 4.6
*
  * `def T (b : Bool) : Type := …`
  * Large elimination: a function into a universe, defined by cases on its argument; Lean computes its values definitionally.
  * 4.8
*
  * `#reduce e`
  * Prints `e` computed by Lean's definitional equality; `(types := true)` also computes inside types.
  * 4.8
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.

The rules follow Samuel Mimram's _Program = Proof_: [§8.1.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=374) motivates definitional equality, [§§8.1.6–8.1.7](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=375) give the rules for contexts and conversion, and [§8.2.4](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=388) the hierarchy of universes. Section 4.6 of _The Hitchhiker's Guide to Logical Verification_ states the point behind the single grammar: the types to the right of a colon must be checked by the same type system as the terms to its left. Its Section 12.1 describes Lean's universes.
