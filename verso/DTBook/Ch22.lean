import VersoManual
import DTBook.Disclosure
import DTBook.Lang.DepMeta
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Dependent Functions" =>
%%%
tag := "ch22"
file := "chapter-22"
number := false
%%%

If the conversion of Chapter 4 is an executor that runs inside types, the dependent product is the contract that lets a function's result type run on the function's own argument. A simple function type promises “give me an element of $`A` and I return an element of $`B`”; a dependent function type promises “give me an element $`a` of $`A` and I return an element of the type that $`a` selects”. Chapter 4 built the expression $`T(b)` that selects the type of the reader's answer from its mode $`b`. This chapter builds the function $`\mathsf{read}` that returns an answer of that type, proves $`\Gamma\vdash\mathsf{read}\ q:T(q)` for every mode $`q`, and shows why the application rule must substitute the argument into the result type. The rules follow Samuel Mimram's _Program = Proof_, [§8.1.10 “Rules for Π-types”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=377) for the product and [§8.3.6 “Booleans”](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=398) for the eliminator, whose rule $`\mathrm{ite}(t, x\mapsto A, u, v):A[t/x]` is the dependent eliminator of this chapter; _The Hitchhiker's Guide to Logical Verification_ gives the same application and abstraction rules as App′ and Fun′ in its §4.6.

:::disclosure
Notation from Chapters 1–4

One grammar contains terms and types (Lean: `E`): de Bruijn indices $`\#0,\#1,\ldots` counted outward from the innermost binder, universes $`\mathsf{U}_0,\mathsf{U}_1,\ldots`, the type $`\mathsf{Bool}` with $`\mathsf{true}` and $`\mathsf{false}`, the product $`\Pi x{:}A.\,B`, the abstraction $`\lambda x.\,b`, the application $`f\,a`, the conditional $`\mathsf{if}\ c\ \mathsf{then}\ t\ \mathsf{else}\ e`, and the eliminator of this chapter. The substitution $`B[a/x]` is `inst B a`, and the arrow $`A\to B` is `arr A B`. All Lean names are in the namespace `Dep`.

The running examples are the input line $`m=\mathsf{if}\ \mathsf{false}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` (`m`, typed by `m_typed`), the function $`\mathsf{flip}=\lambda x.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}` (`flipBit`, with $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}` by `flipBit_typed`), and the type $`T(b)=\mathsf{if}\ b\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ (\mathsf{Bool}\to\mathsf{Bool})` (`T`), a conditional of the object language whose condition may be any term.

The judgment $`\Gamma\vdash t:A` is `Has Γ t A`. A context is a list with the newest assumption first, and the variable rule looks up a position (`Lookup`). Well-formed contexts are a separate judgment, `WF`. Conversion $`A\equiv B` (`Conv A B`) is the least congruence and equivalence that contains β and the computation rules of the conditionals. Execution $`t\to_v u` (`Step t u`) is call by value; values (`Value`) are literals and λ-abstractions, and $`t\to_v^{*}u` (`Steps t u`) is a finite execution. The conversion rule (`Has.conv`) is

$$`\dfrac{\Gamma\vdash t:A\qquad A\equiv B\qquad\Gamma\vdash B:\mathsf{U}_i}{\Gamma\vdash t:B}\;\textsf{Conv}`

Chapter 4 proves Theorem 4.3: if $`\Gamma\vdash b:\mathsf{Bool}` then $`\Gamma\vdash T(b):\mathsf{U}_0` (`T_typed`), and $`T(\mathsf{true})\equiv\mathsf{Bool}` (`T_true`), $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}` (`T_false`). It also computes $`T(m)\equiv T(\mathsf{true})` (`T_m`). Chapter 4 states the theorem for well-formed contexts; the Lean form needs no such premise, for the reason given in Section 5.4.
:::

# 5.1 Two Kinds of Callers
%%%
tag := "ch22-s1"
number := false
%%%

The reader answers in one of two modes. In immediate mode it returns the Boolean $`\mathsf{true}`; in query mode it returns the function $`\mathsf{flip}`, into which the caller feeds a further signal, as in $`(\mathsf{read}\ \mathsf{false})\ \mathsf{true}`. Each caller is right only because it knows which mode it asked for. An immediate-mode caller that applied its answer would execute $`\mathsf{true}\ \mathsf{true}`, a stuck term in the sense of Chapter 3.

The obvious program, $`\lambda b.\,\mathsf{if}\ b\ \mathsf{then}\ \mathsf{true}\ \mathsf{else}\ \mathsf{flip}`, is rejected by the conditional rule of Part 1, which asks for both branches at one type. The branches have the types $`\mathsf{Bool}` and $`\mathsf{Bool}\to\mathsf{Bool}`, and no simple type $`\mathsf{Bool}\to A` fits. A simple type contains no terms, so it cannot mention $`b` and cannot say which branch was taken. Chapter 4 has written the right result type, $`T(b)`. What is missing is a type for a function whose result type is $`T(b)` for its own argument $`b`: the dependent product $`\Pi b{:}\mathsf{Bool}.\,T(b)`.

The judgment $`\Gamma\vdash f:\Pi x{:}A.\,B` reads: for every element $`a` of $`A`, applying $`f` to $`a` gives an element of $`B` with $`a` in place of $`x`. The variable $`x` is bound in $`B`; it names the argument so that the result type can mention it. For the reader: for every mode $`q`, $`\mathsf{read}\ q` is an element of $`T(q)`, which conversion turns into $`\mathsf{Bool}` for $`q=\mathsf{true}` and into $`\mathsf{Bool}\to\mathsf{Bool}` for $`q=\mathsf{false}`. The type tells each caller what it may do with the answer, provided the caller knows the mode.

The term needs a conditional whose result type may depend on the condition, written $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e`. It computes like $`\mathsf{if}`, but it carries a *family* $`z.P`, a type with a bound variable $`z` that stands for the value of the condition. With the family $`z.T(z)` the reader is

$$`\mathsf{read}=\lambda b.\,\mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}`

The family uses its own variable $`z`: it describes the result type for any condition, and the condition here happens to be $`b`.

*Example 5.1.* Execution is call by value, as in Chapter 2: a function and then its argument are evaluated to values before a β step. Since $`\mathsf{true}` is a value, $`\mathsf{read}\ \mathsf{true}` takes a β step at once:

$$`\mathsf{read}\ \mathsf{true}\ \to_v\ \mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}\ \to_v\ \mathsf{true}`

The β step replaces the condition $`b` by $`\mathsf{true}`; the family's $`z` is a different variable and the branches are closed, so nothing else changes. The second step selects the first branch.

*Example 5.2.* A caller in query mode applies the answer to the signal $`\mathsf{true}`:

$$`\begin{aligned}(\mathsf{read}\ \mathsf{false})\ \mathsf{true}&\to_v(\mathsf{case}\ \mathsf{false}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\\&\to_v\mathsf{flip}\ \mathsf{true}\\&\to_v\mathsf{if}\ \mathsf{true}\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}\\&\to_v\mathsf{false}\end{aligned}`

The outer application cannot take a β step while its function position is not a value, so the first two steps happen there: the β step of $`\mathsf{read}\ \mathsf{false}` and the selection of the second branch. The last two steps are the β step and the conditional step of $`\mathsf{flip}\ \mathsf{true}` from Chapter 2. Neither execution looked at the family. Execution carries it along without evaluating it, and it never enters the unselected branch; the family is for the type checker only.

# 5.2 Rules for the Dependent Product
%%%
tag := "ch22-s2"
number := false
%%%

*Definition 5.1 (Dependent product).* In the product $`\Pi x{:}A.\,B` the variable $`x` is bound in $`B`, and in the abstraction $`\lambda x.\,b` it is bound in $`b`; the abstraction carries no type annotation. The typing rules are formation, introduction and elimination:

$$`\dfrac{\Gamma\vdash A:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash B:\mathsf{U}_j}{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_{\max(i,j)}}\;\Pi\textsf{-Form}\qquad\dfrac{\Gamma\vdash\Pi x{:}A.\,B:\mathsf{U}_i\qquad\Gamma,x{:}A\vdash b:B}{\Gamma\vdash\lambda x.\,b:\Pi x{:}A.\,B}\;\Pi\textsf{-Intro}`

$$`\dfrac{\Gamma\vdash f:\Pi x{:}A.\,B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B[a/x]}\;\Pi\textsf{-Elim}`

Execution of applications is that of Chapter 2, and conversion contains $`(\lambda x.\,b)\,a\equiv b[a/x]` and is a congruence for all three constructors (Chapter 4):

$$`\dfrac{f\to_v f'}{f\,a\to_v f'\,a}\;\textsf{App-Fun}\qquad\dfrac{v\ \text{value}\qquad a\to_v a'}{v\,a\to_v v\,a'}\;\textsf{App-Arg}\qquad\dfrac{v\ \text{value}}{(\lambda x.\,b)\,v\to_v b[v/x]}\;\beta`

The second premise of Π-Form is a judgment in the extended context $`\Gamma,x{:}A`; this is what allows $`B` to mention $`x`. The product lands in the larger of the two levels. For the reader both are $`0`, so $`\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_0`. In $`\Pi X{:}\mathsf{U}_0.\,X\to X` the domain $`\mathsf{U}_0` is an element of $`\mathsf{U}_1`, so the product is in $`\mathsf{U}_{\max(1,0)}=\mathsf{U}_1`.

Π-Intro borrows the assumption $`x{:}A`, checks the body under it, and discharges it by binding $`x`. Its first premise asks that the whole product be a type: the abstraction has no annotation, so nothing else would check that $`A` is a type and that $`B` is a type for every $`x`.

Π-Elim is the rule that is new compared with Chapter 2. It reads: if (1) $`f` returns, for every $`x` in $`A`, an element of $`B`, and (2) $`a` is an element of $`A`, then $`f\,a` is an element of $`B` with the argument $`a` in place of $`x`. The result type of an application is not read off the function's type; it is computed from that type and the argument. Section 5.7 shows what goes wrong without the substitution.

Another view of the product is as a generalized arrow. The arrow $`A\to B` of Chapter 4 is the product in which $`x` does not occur in $`B`. Then $`B[a/x]=B`, Π-Elim becomes the application rule of Chapter 2, and Π-Intro becomes the λ rule with an explicit domain check. With de Bruijn indices, $`A\to B` is the product whose codomain is $`B` with every free index raised by one, so that $`B` does not see the new bound variable; Section 5.9 checks that instantiating such a codomain gives $`B` back.

Because types now contain variables, the order of a context matters. In $`b{:}\mathsf{Bool},\ r{:}T(b)` the type of $`r` mentions $`b`, and the context is well formed because each type is a type in the context of the older assumptions. The reversal $`r{:}T(b),\ b{:}\mathsf{Bool}` would need $`T(b)` to be a type in the empty context, where there is no $`b` to look up; Section 5.9 proves that it is not well formed.

# 5.3 Branches of Different Types
%%%
tag := "ch22-s3"
number := false
%%%

*Definition 5.2 (Dependent elimination of Bool).* The eliminator $`\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e` binds $`z` in $`P` and nowhere else. Its typing rule is

$$`\dfrac{\Gamma,z{:}\mathsf{Bool}\vdash P:\mathsf{U}_i\qquad\Gamma\vdash q:\mathsf{Bool}\qquad\Gamma\vdash t:P[\mathsf{true}/z]\qquad\Gamma\vdash e:P[\mathsf{false}/z]}{\Gamma\vdash\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e:P[q/z]}\;\textsf{Bool-Elim}`

and it executes by evaluating the condition and then selecting a branch:

$$`\dfrac{q\to_v q'}{\mathsf{case}\ q\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ \mathsf{case}\ q'\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e}\;\textsf{Case-Cond}`

$$`\dfrac{}{\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ t}\;\textsf{Case-True}\qquad\dfrac{}{\mathsf{case}\ \mathsf{false}\ \mathsf{return}\ z.P\ \mathsf{of}\ \mathsf{true}\Rightarrow t\mid\mathsf{false}\Rightarrow e\ \to_v\ e}\;\textsf{Case-False}`

Conversion contains the two selections as equations and is a congruence for all four parts, the family included (Chapter 4).

Bool-Elim reads: if (1) $`P` is a type for every Boolean $`z`, (2) $`q` is a Boolean, (3) $`t` is an element of the type that $`P` gives for $`\mathsf{true}`, and (4) $`e` is an element of the type that $`P` gives for $`\mathsf{false}`, then the eliminator is an element of the type that $`P` gives for $`q`. Each branch is checked against its own instance of the family, so the branches may have different types. The conclusion keeps the condition, because for an open $`q` nobody knows yet which branch will run.

For the reader the family is $`z.T(z)`. Premise (1) is Theorem 4.3. Premise (3) asks for $`\mathsf{true}:T(\mathsf{true})` and premise (4) for $`\mathsf{flip}:T(\mathsf{false})`; both branches reach these types only through the conversion rule. The conclusion for the condition $`b` is $`T(z)[b/z]=T(b)`.

No execution rule reduces inside the family or inside a branch, so the unselected branch is never run. The conditional of Part 1 is the special case of a constant family: if $`z` does not occur in $`P=A`, then all three instances of the family are $`A`, and the rule is the old one with both branches at type $`A`. The dependent eliminator keeps the discipline of the conditional and relaxes it exactly as far as the family allows.

# 5.4 Deriving the Type of the Reader
%%%
tag := "ch22-s4"
number := false
%%%

*Theorem 5.3 (Type of the reader).* For every context $`\Gamma` and every term $`q`, if $`\Gamma\vdash q:\mathsf{Bool}` then $`\Gamma\vdash\mathsf{read}\ q:T(q)`.

The statement has no premise on $`\Gamma`. The typing judgment never inspects the context, since the variable rule only looks up a position, and well-formedness is the separate judgment of Chapter 4. The theorem therefore holds in every context, in particular in every well-formed one, where a derivation means what it says.

*Proof.* (1) The type. In $`\Gamma,b{:}\mathsf{Bool}` the variable rule gives $`b:\mathsf{Bool}` and Theorem 4.3 gives $`T(b):\mathsf{U}_0`. With $`\mathsf{Bool}:\mathsf{U}_0`, Π-Form gives $`\Gamma\vdash\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_{\max(0,0)}=\mathsf{U}_0`.

(2) The branches, in $`\Gamma,b{:}\mathsf{Bool}`. From $`\mathsf{true}:\mathsf{Bool}`, $`\mathsf{Bool}\equiv T(\mathsf{true})` (Theorem 4.3 and symmetry) and $`T(\mathsf{true}):\mathsf{U}_0`, the conversion rule gives $`\mathsf{true}:T(\mathsf{true})`; the false branch is the same with $`\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}` and $`T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`. The two conversions use different computation rules of the conditional.

$$`\dfrac{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{true}:\mathsf{Bool}\qquad\mathsf{Bool}\equiv T(\mathsf{true})\qquad\Gamma,b{:}\mathsf{Bool}\vdash T(\mathsf{true}):\mathsf{U}_0}{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{true}:T(\mathsf{true})}\;\textsf{Conv}`

$$`\dfrac{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{flip}:\mathsf{Bool}\to\mathsf{Bool}\qquad\mathsf{Bool}\to\mathsf{Bool}\equiv T(\mathsf{false})\qquad\Gamma,b{:}\mathsf{Bool}\vdash T(\mathsf{false}):\mathsf{U}_0}{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{flip}:T(\mathsf{false})}\;\textsf{Conv}`

(3) The body. Write $`\mathsf{body}` for $`\mathsf{case}\ b\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip}`. The variable rule gives $`b:\mathsf{Bool}`, Theorem 4.3 gives the family $`\Gamma,b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z):\mathsf{U}_0`, and Bool-Elim with the branches of part (2) gives the body the type $`T(z)[b/z]=T(b)`.

$$`\dfrac{\Gamma,b{:}\mathsf{Bool},z{:}\mathsf{Bool}\vdash T(z):\mathsf{U}_0\qquad\Gamma,b{:}\mathsf{Bool}\vdash b:\mathsf{Bool}\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{true}:T(\mathsf{true})\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{flip}:T(\mathsf{false})}{\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{body}:T(b)}\;\textsf{Bool-Elim}`

(4) The function and the call. Π-Intro with parts (1) and (3) gives $`\Gamma\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)`, and Π-Elim with $`\Gamma\vdash q:\mathsf{Bool}` gives $`\mathsf{read}\ q` the type $`T(b)[q/b]`. The only free occurrence of $`b` in $`T(b)` is the condition, so this is $`T(q)`.

$$`\dfrac{\dfrac{\Gamma\vdash\Pi b{:}\mathsf{Bool}.\,T(b):\mathsf{U}_0\qquad\Gamma,b{:}\mathsf{Bool}\vdash\mathsf{body}:T(b)}{\Gamma\vdash\mathsf{read}:\Pi b{:}\mathsf{Bool}.\,T(b)}\;\Pi\textsf{-Intro}\qquad\Gamma\vdash q:\mathsf{Bool}}{\Gamma\vdash\mathsf{read}\ q:T(q)}\;\Pi\textsf{-Elim}`

The theorem gives each caller its permission. Conversion turns $`\mathsf{read}\ \mathsf{true}:T(\mathsf{true})` into $`\mathsf{read}\ \mathsf{true}:\mathsf{Bool}`, and $`\mathsf{read}\ \mathsf{false}:T(\mathsf{false})` into $`\mathsf{read}\ \mathsf{false}:\mathsf{Bool}\to\mathsf{Bool}`, which Π-Elim applies to $`\mathsf{true}`. For the input line, $`T(m)\equiv T(\mathsf{true})\equiv\mathsf{Bool}` lets the caller use $`\mathsf{read}\ m` as a Boolean without running $`m`. For a variable $`c{:}\mathsf{Bool}` of the context the theorem gives $`\mathsf{read}\ c:T(c)` and no more, because no computation rule matches a variable condition: the answer's type is exactly as well known as the mode.

# 5.5 The Lean Encoding
%%%
tag := "ch22-s5"
number := false
%%%

The shared language declares `E`, `Has`, `Conv` and `Step` once, for Chapters 4–9, and each typing rule of Sections 5.2 and 5.3 is one constructor of `Has`. We display each rule as an `example` whose proof is the constructor itself:

```lean
namespace Dep

example (hA : Has Γ A (.univ i))
    (hB : Has (A :: Γ) B (.univ j)) :
    Has Γ (.pi A B) (.univ (max i j)) :=
  Has.pi hA hB

example (hP : Has Γ (.pi A B) (.univ i))
    (hb : Has (A :: Γ) b B) :
    Has Γ (.lam b) (.pi A B) :=
  Has.lam hP hb

example (hf : Has Γ f (.pi A B)) (ha : Has Γ a A) :
    Has Γ (.app f a) (inst B a) :=
  Has.app hf ha

example (hP : Has (.bool :: Γ) P (.univ i))
    (hq : Has Γ q .bool)
    (ht : Has Γ t (inst P (.lit true)))
    (he : Has Γ e (inst P (.lit false))) :
    Has Γ (.elim P q t e) (inst P q) :=
  Has.elim hP hq ht he
```

A context is a list with the newest assumption at the head, so `A :: Γ` is $`\Gamma,x{:}A`, and the variable bound by a product, an abstraction or a family is `.var 0`. In `Has.pi` the first premise lives in `Γ` and the second in `A :: Γ`, as in Π-Form. In `Has.lam` the first premise is the formation of the whole product. In `Has.app` the conclusion `inst B a` replaces the index `#0` of the codomain by `a` and lowers every other free index by one, because one binder has disappeared. In `Has.elim` the family lives in `.bool :: Γ`, where `#0` is $`z`, and its three instances are all of the form `inst P _`. The execution rules are `Step.appFun`, `Step.appArg`, `Step.beta`, `Step.elimCond`, `Step.elimTrue` and `Step.elimFalse`; the conversion equations are `Conv.beta`, `Conv.elimTrue` and `Conv.elimFalse`.

Most derivations below use the *dot-constructor notation* `.c a₁ … aₙ`, which means the constructor or function `c` in the namespace of the expected type: `.conv` is `Has.conv` where a `Has` proof is expected, `.lit true` is `E.lit true` where an `E` is expected, and `.here` is `Lookup.here` where a `Lookup` is expected. It keeps derivations close to the rule names on paper, but it needs an expected type whose head is known; otherwise the full name must be written.

Two design decisions deserve a reason. First, the eliminator carries its family, which Lean's own eliminators call the *motive*, because a checker cannot recover it from the branches. The branches $`\mathsf{true}` and $`\mathsf{false}` fit the constant family $`z.\mathsf{Bool}` and also $`z.\,\mathsf{if}\ z\ \mathsf{then}\ \mathsf{Bool}\ \mathsf{else}\ \mathsf{Bool}`, and for a variable condition the two families give different result types:

```lean
example : Has [.bool]
    (.elim .bool (.var 0) (.lit true) (.lit false))
    .bool :=
  .elim .bool (.var .here) .lit .lit

example : Has [.bool]
    (.elim (.ite (.var 0) .bool .bool) (.var 0)
      (.lit true) (.lit false))
    (.ite (.var 0) .bool .bool) :=
  .elim (.ite (.var .here) .bool .bool) (.var .here)
    (.conv .lit (.symm .iteTrue) (.ite .lit .bool .bool))
    (.conv .lit (.symm .iteFalse) (.ite .lit .bool .bool))
```

The second result type is a conditional on a variable, to which no computation rule applies, so it does not compute to $`\mathsf{Bool}`. Which type the program has depends on which family we meant; writing the family makes the result type part of the program.

Second, $`\mathsf{read}` is defined, not assumed. With an assumption $`f:\Pi b{:}\mathsf{Bool}.\,T(b)` in the context, $`f\,q:T(q)` takes one use of Π-Elim:

```lean
example (hf : Has Γ f (.pi .bool (T (.var 0))))
    (hq : Has Γ q .bool) :
    Has Γ (.app f q) (T q) :=
  .app hf hq
```

The work has merely moved into the hypothesis `hf`. The example speaks about every function of this type, if there is one, but not about whether one exists, and an assumed $`f` has no execution. A reader with two branches has to be written, with an eliminator that combines them; defining $`\mathsf{read}` exhibits an element of the product, and the same term runs.

Lean is itself dependently typed, and the reader can be written in Lean directly. The comparison shows what Lean does for us. The block lives outside `Dep` and uses Lean's own `Bool` and `Type`:

```lean
end Dep

namespace LeanSide

def T (b : Bool) : Type := if b then Bool else (Bool → Bool)

def flip : Bool → Bool := fun x => if x then false else true

def read : (b : Bool) → T b
  | true => true
  | false => flip

noncomputable def readRec : (b : Bool) → T b :=
  fun b => Bool.rec (motive := fun z => T z) flip true b

example : read true = true := rfl
example : read false true = false := rfl
example (b : Bool) : read b = readRec b := by
  cases b
  · rfl
  · rfl

end LeanSide
```

`(b : Bool) → T b` is Lean's dependent function type, written `Bool → …` when the result does not mention `b`. Lean computes `T true` to `Bool` by unfolding definitions, so `read true = true` holds by `rfl` and `read false` can be applied at all. In the object language, $`T(\mathsf{true})\equiv\mathsf{Bool}` is a `Conv` derivation that we build ourselves.

`Bool.rec` is Lean's dependent eliminator. It takes the motive, the case for `false`, the case for `true` (the order of Lean's constructors), and the Boolean. The motive is passed as a *named argument*: `f (x := e)` supplies the argument of `f` whose parameter is called `x`, explicit or implicit, here the implicit motive of `Bool.rec`, which Lean cannot infer for the reason just given. Lean's code generator does not compile recursors, so `readRec` is marked `noncomputable`: no executable code is generated, but the definition still computes in proofs. Pattern matching, as in `read`, is translated into an auxiliary function built from the same eliminator, which the compiler handles; the last example checks that the two definitions agree.

# 5.6 The Reader in Lean
%%%
tag := "ch22-s6"
number := false
%%%

The Lean proof of Theorem 5.3 follows the paper proof step for step. The reader in de Bruijn notation is

```lean
namespace Dep

def read : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)
```

The λ binds `#0` in its body, so the condition `.var 0` is $`b`. The family `T (.var 0)` sits under one more binder, its own $`z`, so there `#0` is $`z` and $`b` would be `#1`.

The proof is a `have` chain. The tactic `have name : type := proof` proves `type` and adds it to the local context as `name`. A chain of such lines builds the premises of a rule one at a time, a final `exact` applies the rule, and an error points at the premise that is wrong. Since `have` forgets how its proof was built, it suits derivations, which later steps use but never inspect.

```lean
theorem read_typed :
    Has Γ read (.pi .bool (T (.var 0))) := by
  have piTyped : Has Γ (.pi .bool (T (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  have family :
      Has (.bool :: .bool :: Γ) (T (.var 0)) (.univ 0) :=
    T_typed (.var .here)
  have onBranch : Has (.bool :: Γ) (.lit true)
      (inst (T (.var 0)) (.lit true)) :=
    .conv .lit (.symm T_true) (T_typed .lit)
  have offBranch : Has (.bool :: Γ) flipBit
      (inst (T (.var 0)) (.lit false)) :=
    .conv flipBit_typed (.symm T_false) (T_typed .lit)
  exact .lam piTyped
    (.elim family (.var .here) onBranch offBranch)

theorem readerAt (h : Has Γ q .bool) :
    Has Γ (.app read q) (T q) :=
  .app read_typed h
```

`piTyped` is part (1). The named arguments `(i := 0)` and `(j := 0)` fill the implicit levels of `Has.pi` and record that both are `0`, so the conclusion's `max 0 0` is the goal's level `0`. The risk of a named argument is that the call depends on parameter names, which are not part of the type: renaming `i` in the shared file would break this line.

`family` is premise (1) of Bool-Elim, in the context `.bool :: .bool :: Γ` whose head is $`z`. `onBranch` and `offBranch` are part (2); their types are the family's instances as `Has.elim` states them. Lean accepts `.conv .lit (.symm T_true) (T_typed .lit)` at the type `inst (T (.var 0)) (.lit true)` because `inst` computes that expression to `T (.lit true)`. That is Lean evaluating a function on syntax trees; the object-language conversion is the middle argument, `.symm T_true`. The final `exact` is part (3) followed by Π-Intro: the body's type `inst (T (.var 0)) (.var 0)` computes to the codomain `T (.var 0)` that `.lam` requires. `readerAt` is Theorem 5.3, one use of `Has.app`, whose conclusion `inst (T (.var 0)) q` computes to `T q`. The uses of Section 5.4 follow:

```lean
example : Has [] (.app read (.lit true)) .bool :=
  .conv (readerAt .lit) T_true .bool

example : Has []
    (.app (.app read (.lit false)) (.lit true)) .bool :=
  .app (B := .bool)
    (.conv (readerAt .lit) T_false arr_bool_typed) .lit

example : Has [] (.app read m) .bool :=
  .conv (readerAt m_typed) (.trans T_m T_true) .bool

example : Has [.bool] (.app read (.var 0)) (T (.var 0)) :=
  readerAt (.var .here)
```

In the first example the last argument `.bool` is the third premise of the conversion rule. In the second the named argument `(B := .bool)` fixes the codomain of the arrow; otherwise Lean would have to solve `inst ?B (.lit true) = .bool`, an equation of the kind discussed in Section 5.8. The third chains `T_m` and `T_true`, so the caller never runs $`m`. In the fourth the mode is the variable $`\#0` of the context $`[\mathsf{Bool}]`, and the type stays $`T(\#0)`.

The executions of Examples 5.1 and 5.2 are finite step sequences; `Steps.head s rest` puts the step `s` in front of `rest`, and `Steps.refl` ends the sequence:

```lean
theorem run_true :
    Steps (.app read (.lit true)) (.lit true) :=
  .head (.beta .lit) (.head .elimTrue .refl)

theorem run_false :
    Steps (.app (.app read (.lit false)) (.lit true))
      (.lit false) :=
  .head (.appFun (.beta .lit))
    (.head (.appFun .elimFalse)
      (.head (.beta .lit) (.head .iteTrue .refl)))
```

Each `.head` is one line of the hand computation, and in `.beta .lit` the argument proves that the literal is a value. In `run_false` the first two steps are wrapped in `.appFun` because they happen in the function position. Lean computes every intermediate term with `inst`, so the proof need not write them out.

# 5.7 Substitution Reaches the Type
%%%
tag := "ch22-s7"
number := false
%%%

It is tempting to see the substitution in Π-Elim as bookkeeping for exotic types. A realistic mistake shows otherwise. For arrows $`B[a/x]=B`, so an author thinking mainly of arrows might add a second application rule that saves the substitution:

$$`\dfrac{\Gamma\vdash f:\Pi x{:}A.\,B\qquad\Gamma\vdash a:A}{\Gamma\vdash f\,a:B}\;\textsf{App-Shortcut}`

For arrows the shortcut agrees with Π-Elim. For a dependent product it lets the bound variable escape into the context.

*Example 5.3.* In the context $`c{:}\mathsf{Bool}`, part (4) of the proof of Theorem 5.3 gives $`\mathsf{read}:\Pi c{:}\mathsf{Bool}.\,T(c)`, with the bound variable renamed to $`c`; with de Bruijn indices there is no name at all, only $`\#0`. App-Shortcut with $`\mathsf{true}` gives $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ \mathsf{true}:T(c)`, a result type that mentions the context's variable. Π-Intro gives $`\vdash\lambda c.\,\mathsf{read}\ \mathsf{true}:\Pi c{:}\mathsf{Bool}.\,T(c)`. The correct rule now gives $`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}:T(\mathsf{false})\equiv\mathsf{Bool}\to\mathsf{Bool}`, and one more application gives $`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}\ \mathsf{true}:\mathsf{Bool}`. Execution disagrees:

$$`(\lambda c.\,\mathsf{read}\ \mathsf{true})\ \mathsf{false}\ \mathsf{true}\ \to_v\ \mathsf{read}\ \mathsf{true}\ \mathsf{true}\ \to_v\ (\mathsf{case}\ \mathsf{true}\ \mathsf{return}\ z.T(z)\ \mathsf{of}\ \mathsf{true}\Rightarrow\mathsf{true}\mid\mathsf{false}\Rightarrow\mathsf{flip})\ \mathsf{true}\ \to_v\ \mathsf{true}\ \mathsf{true}`

The program ignores its mode and always answers in immediate mode, but the shortcut let its type promise query mode for $`\mathsf{false}`. The final term is not a value and no rule applies to it.

The shortcut is added beside Π-Elim, not in its place. Had it replaced Π-Elim, the mistake would show at once: in the empty context $`\mathsf{read}\ \mathsf{false}` would get the type $`T(\#0)`, which mentions a variable that does not exist, and $`(\mathsf{read}\ \mathsf{false})\ \mathsf{true}` would lose the type it needs. The added rule is dangerous because every correct derivation survives and only some new ones are wrong. In Lean we copy the typing judgment, keep every rule, and add `appShortcut`:

```lean
namespace BadApp

inductive HasBadApp : List E → E → E → Prop where
  | var : Lookup Γ i A → HasBadApp Γ (.var i) A
  | univ : HasBadApp Γ (.univ l) (.univ (l+1))
  | bool : HasBadApp Γ .bool (.univ 0)
  | lit : HasBadApp Γ (.lit b) .bool
  | pi : HasBadApp Γ A (.univ i) →
      HasBadApp (A :: Γ) B (.univ j) →
      HasBadApp Γ (.pi A B) (.univ (max i j))
  | lam : HasBadApp Γ (.pi A B) (.univ i) →
      HasBadApp (A :: Γ) b B →
      HasBadApp Γ (.lam b) (.pi A B)
  | app : HasBadApp Γ f (.pi A B) → HasBadApp Γ a A →
      HasBadApp Γ (.app f a) (inst B a)
  | appShortcut : HasBadApp Γ f (.pi A B) →
      HasBadApp Γ a A →
      HasBadApp Γ (.app f a) B
  | ite : HasBadApp Γ c .bool → HasBadApp Γ t A →
      HasBadApp Γ e A → HasBadApp Γ (.ite c t e) A
  | elim : HasBadApp (.bool :: Γ) P (.univ i) →
      HasBadApp Γ c .bool →
      HasBadApp Γ t (inst P (.lit true)) →
      HasBadApp Γ e (inst P (.lit false)) →
      HasBadApp Γ (.elim P c t e) (inst P c)
  | conv : HasBadApp Γ t A → Conv A B →
      HasBadApp Γ B (.univ i) → HasBadApp Γ t B

theorem ofHas (h : Has Γ t A) : HasBadApp Γ t A := by
  induction h with
  | var hl => exact .var hl
  | univ => exact .univ
  | bool => exact .bool
  | lit => exact .lit
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | lam _ _ ihP ihb => exact .lam ihP ihb
  | app _ _ ihf iha => exact .app ihf iha
  | ite _ _ _ ihc iht ihe => exact .ite ihc iht ihe
  | elim _ _ _ _ ihP ihc iht ihe =>
    exact .elim ihP ihc iht ihe
  | conv _ hc _ iht ihB => exact .conv iht hc ihB
```

`ofHas` sends each constructor of `Has` to the one of the same name, so every correct derivation, `read_typed` included, is also a derivation of the mistaken system. The derivation of Example 5.3 and its execution:

```lean
def ignoresMode : E := .lam (.app read (.lit true))

def stuckCall : E :=
  .app (.app ignoresMode (.lit false)) (.lit true)

theorem ignoresMode_typed :
    HasBadApp [] ignoresMode (.pi .bool (T (.var 0))) := by
  have inner : HasBadApp [.bool]
      (.app read (.lit true)) (T (.var 0)) :=
    .appShortcut (ofHas read_typed) .lit
  have piTyped :
      Has [] (.pi .bool (T (.var 0))) (.univ 0) :=
    Has.pi (i := 0) (j := 0) .bool (T_typed (.var .here))
  exact .lam (ofHas piTyped) inner

theorem stuckCall_typed : HasBadApp [] stuckCall .bool := by
  have half : HasBadApp [] (.app ignoresMode (.lit false))
      (arr .bool .bool) :=
    .conv (.app ignoresMode_typed .lit) T_false
      (ofHas arr_bool_typed)
  exact .app (B := .bool) half .lit

theorem stuckCall_runs :
    Steps stuckCall (.app (.lit true) (.lit true)) :=
  .head (.appFun (.beta .lit))
    (.head (.appFun (.beta .lit))
      (.head (.appFun .elimTrue) .refl))

theorem stuck_not_value :
    ¬ Value (.app (.lit true) (.lit true)) := by
  intro h
  cases h

theorem stuck_no_step :
    ¬ Step (.app (.lit true) (.lit true)) u := by
  intro h
  cases h with
  | appFun h => cases h
  | appArg _ h => cases h

end BadApp
```

In `inner` the type `T (.var 0)` is the codomain of `read` taken as it is, so the index that meant the product's bound variable now means $`c`, the head of the context. Everything after it uses correct rules. In `stuck_no_step` the only candidates are `appFun` and `appArg`, and each needs a step from a literal, which no constructor provides; β needs a λ-abstraction in function position.

This shows that the shortcut breaks the link between types and execution, not that the correct rules keep it. That would be the safety theorem for the whole language, which Section 5.10 places out of scope. What we prove is the ingredient that makes Π-Elim right.

*Lemma 5.4 (Dependent substitution).* If $`\Gamma\vdash a:A` and $`\Gamma,x{:}A\vdash t:B`, then $`\Gamma\vdash t[a/x]:B[a/x]`. In particular, if $`\Gamma,x{:}A\vdash B:\mathsf{U}_j` then $`\Gamma\vdash B[a/x]:\mathsf{U}_j`.

The lemma makes the conclusion of Π-Elim agree with execution. If $`\Gamma,x{:}A\vdash b:B` and $`a:A`, Π-Elim gives $`(\lambda x.\,b)\,a` the type $`B[a/x]`, and the lemma gives the result $`b[a/x]` of its β step the same type. The second half is used whenever an instance of a family must be a type, as in the third premise of a conversion.

The lemma is a special case of a statement about simultaneous substitutions, which survives induction. A substitution $`\sigma` maps each index $`\#i` to an expression $`\sigma(i)`, and $`t[\sigma]` is its action. Say that $`\sigma` sends $`\Gamma` to $`\Delta` if $`\Delta\vdash\sigma(i):C[\sigma]` for every assumption $`\#i:C` of $`\Gamma`. The general statement: if $`\Gamma\vdash t:S` and $`\sigma` sends $`\Gamma` to $`\Delta`, then $`\Delta\vdash t[\sigma]:S[\sigma]`. Lemma 5.4 uses the substitution that sends $`\#0` to $`a` and $`\#(i+1)` to $`\#i`, which sends $`\Gamma,x{:}A` to $`\Gamma`.

*Proof.* By induction on the derivation of $`\Gamma\vdash t:S`, for all $`\Delta` and $`\sigma`. The rules for universes, $`\mathsf{Bool}` and literals have no variables, and the conditional follows from its induction hypotheses.

*Case var.* That $`\sigma` sends $`\Gamma` to $`\Delta` says exactly that $`\Delta\vdash\sigma(i):S[\sigma]`.

*Case Π-Form and Π-Intro.* The second premise lives in $`\Gamma,x{:}A`, so the induction hypothesis is used with the lifted substitution $`\sigma^{\uparrow}`, which keeps $`\#0` and sends $`\#(i+1)` to $`\sigma(i)` with its free indices raised by one. It sends $`\Gamma,x{:}A` to $`\Delta,x{:}A[\sigma]`: the new variable has the right type by a commutation law of renaming and substitution, and an old variable $`\#(i+1)` keeps its type in the larger context by *weakening*, the instance of the renaming lemma that adds one assumption, proved earlier by the same induction.

*Case Π-Elim.* The induction hypotheses give $`f[\sigma]:\Pi x{:}A[\sigma].\,B[\sigma^{\uparrow}]` and $`a[\sigma]:A[\sigma]`, so Π-Elim gives the type $`B[\sigma^{\uparrow}][a[\sigma]/x]`. The goal is $`B[a/x][\sigma]`, and the two agree by the commutation law $`B[a/x][\sigma]=B[\sigma^{\uparrow}][a[\sigma]/x]`. Here the substitution in Π-Elim meets the substitution of the lemma.

*Case Bool-Elim.* The family is handled like a codomain, with $`\sigma^{\uparrow}`, and its three instances are rewritten by the same commutation law; a literal is unchanged by substitution.

*Case Conv.* The rule needs $`A[\sigma]\equiv B[\sigma]`. Conversion is closed under substitution, by induction on $`A\equiv B`: congruence and equivalence steps and the conditional equations survive directly, and β survives by the commutation law.

The Lean proof is in the companion file of the shared language. `Has.subst` is the general statement, with `SubOK Δ σ Γ` for “$`\sigma` sends $`\Gamma` to $`\Delta`”; `SubOK.lift` is the lifted substitution and uses `Has.weaken`, an instance of `Has.rename`; the commutation law is `sub_inst`; `Conv.sub` is closure of conversion under substitution; and Lemma 5.4 is `Has.inst`, with its second half `Has.inst_type`:

```lean
example (ha : Has Γ a A) (h : Has (A :: Γ) t B) :
    Has Γ (inst t a) (inst B a) :=
  Has.inst ha h

example :
    Has [] (.app read (.lit false)) (T (.lit false)) :=
  Has.inst .lit (readerAt (Γ := [.bool]) (.var .here))
```

The second example substitutes $`\mathsf{false}` into $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ c:T(c)`. Applied to the shortcut's judgment $`c{:}\mathsf{Bool}\vdash\mathsf{read}\ \mathsf{true}:T(c)`, the same substitution would give $`\mathsf{read}\ \mathsf{true}:T(\mathsf{false})`, which execution refutes. The lemma is not at fault: the shortcut derived a premise that the correct rules never derive.

# 5.8 Practical Lemmas and Pitfalls
%%%
tag := "ch22-s8"
number := false
%%%

*Inversion of λ is not one step.* In Part 1 a derivation of $`\lambda x.\,b:A` had to end in the λ rule, and `cases` found it at once. Here the conversion rule can end any derivation; for instance $`\mathsf{flip}` has the type $`T(\mathsf{false})`, a conditional:

```lean
example : Has [] flipBit (T (.lit false)) :=
  .conv flipBit_typed (.symm T_false) (T_typed .lit)
```

Case analysis on `Has Γ (.lam b) C` yields the cases `lam` and `conv`, and the `conv` case holds another derivation for the same term, which may end in `conv` again. What holds is that some product converts to the type, proved by induction:

```lean
theorem Has.lam_inv (h : Has Γ (.lam b) C) :
    ∃ A B, Conv (.pi A B) C ∧ Has (A :: Γ) b B := by
  generalize ht : E.lam b = t at h
  induction h with
  | lam _ hb => cases ht; exact ⟨_, _, .refl, hb⟩
  | conv _ hc _ ih _ =>
    obtain ⟨A, B, hAB, hb⟩ := ih ht
    exact ⟨A, B, hAB.trans hc, hb⟩
  | _ => cases ht
```

`generalize ht : E.lam b = t at h` replaces `.lam b` in `h` by a fresh variable `t` and records `ht`. Induction on a derivation needs the term to be a variable; afterwards each case whose term is not a λ-abstraction carries an impossible equation such as `E.lam b = E.var i`, which `cases ht` closes. In the `conv` case the induction hypothesis gives a product converting to the old type, and `Conv.trans` extends it. Forgetting `at h` generalizes only the goal, and the induction fails.

The lemma gives $`\Pi x{:}A'.\,B'\equiv C`. For $`C=\Pi x{:}A.\,B` one would like $`A'\equiv A` and $`B'\equiv B`; that is the injectivity of Π under conversion, which Section 5.10 discusses and this book does not prove. So do not state “if $`\lambda x.\,b:\Pi x{:}A.\,B` then $`x{:}A\vdash b:B`” with `sorry` and add it to the simp set: an unproved rewrite makes every later `simp` proof as unreliable as itself. Use the true lemma `Has.lam_inv` by hand with `obtain`; its existential and conversion are of no use to `simp` anyway.

*The result type of an application is computed.* The conclusion `inst B a` of `Has.app` is a function application, and `apply Has.app` on the goal below must solve `inst ?B ?a = T (.lit true)` for unknown `?B`. Lean's unifier does not invert a recursive function:

```lean -keep +error
example :
    Has [] (.app read (.lit true)) (T (.lit true)) := by
  apply Has.app
```

`exact .app read_typed .lit` succeeds, because `read_typed` fixes `?B` before the types are compared. When the order is less favourable, the goal can be restated with `change e`, which replaces the goal by `e` if the two are definitionally equal, that is, equal after Lean unfolds definitions and computes; `show e` does the same and records the goal reached. Neither can change what is proved.

```lean
example :
    Has [] (.app read (.lit true)) (T (.lit true)) := by
  change Has [] (.app read (.lit true))
    (inst (T (.var 0)) (.lit true))
  exact .app read_typed .lit
```

Definitional equality is Lean's computation on syntax trees, not object-language conversion. `inst (T (.var 0)) (.lit true)` computes to `T (.lit true)`, so `change` accepts the block above; `T (.lit true)` and `.bool` are different trees related only by `Conv`, and `change` rejects them:

```lean -keep +error
example : Has [] (.lit true) (T (.lit true)) := by
  change Has [] (.lit true) .bool
  exact .lit
```

Convertible types are bridged by `Has.conv`. The other remedy takes the result type as an argument, with an equation:

```lean
theorem Has.app' (hf : Has Γ f (.pi A B)) (ha : Has Γ a A)
    (hC : Dep.inst B a = C) : Has Γ (.app f a) C := by
  rw [← hC]
  exact .app hf ha

example :
    Has [] (.app read (.lit true)) (T (.lit true)) := by
  apply Has.app' read_typed .lit
  rfl
```

In the namespace `Has` the short name `inst` would mean `Has.inst`, Lemma 5.4, so the statement writes `Dep.inst`. The equation becomes a separate goal, closed by `rfl` for concrete expressions or by a law such as `inst_ren_succ` when they contain variables, as in Section 5.9.

# 5.9 Limits and Edge Cases
%%%
tag := "ch22-s9"
number := false
%%%

Theorem 5.3 also shows the chapter's limit. The type $`T(q)` of an answer mentions the mode $`q`. A component that receives only answers, such as a log of many calls, has lost $`q`, and no single type $`T(\ldots)` fits all the stored answers. Chapter 6 keeps the mode and the answer together in a dependent pair, $`\mathsf{Packet}=\Sigma b{:}\mathsf{Bool}.\,T(b)`, and consumes it with a function $`\mathsf{consume}`. The remaining paragraphs test the definitions at their edges.

*A product whose variable does not occur is an arrow.* `arr A B` is the product whose codomain is `B` raised by one, and instantiating it returns `B` by the law `inst_ren_succ`, so Π-Elim specializes to the application rule of Part 1:

```lean
example (hf : Has Γ f (arr A B)) (ha : Has Γ a A) :
    Has Γ (.app f a) B :=
  Has.app' hf ha (inst_ren_succ B a)
```

`rfl` would not do here: `B` is a variable, so the instantiation cannot be computed, and the law is proved by induction on `B`.

*A constant family forces equal branch types.* With the constant family `.bool` both branches must be Booleans; the body of $`\mathsf{flip}` is such an elimination:

```lean
example (h : Has Γ c .bool) :
    Has Γ (.elim .bool c (.lit false) (.lit true)) .bool :=
  .elim .bool h .lit .lit
```

With this family the reader's branch $`\mathsf{flip}` would need $`\mathsf{Bool}\to\mathsf{Bool}\equiv\mathsf{Bool}`. No equation of conversion relates a product to $`\mathsf{Bool}`; that no chain of equations does is again a consequence of confluence (Section 5.10).

*An open condition blocks both computation rules.* Case-Cond needs the condition to step, and a variable does not; Case-True and Case-False need a literal:

```lean
theorem elim_var_no_step :
    ¬ Step (.elim P (.var i) t e) u := by
  intro h
  cases h with
  | elimCond h => cases h
```

The same holds in types: $`T(b)` matches neither equation of the conditional, so conversion offers no step from it to $`\mathsf{Bool}` or to $`\mathsf{Bool}\to\mathsf{Bool}`, and a program that wants to use $`\mathsf{read}\ b` must branch on $`b` again.

*Example 5.4.* Substitution under a binder raises the free indices of what it inserts. In $`B=\Pi z{:}\mathsf{U}_0.\,\#1`, the $`\#1` under $`z` is the variable that $`B[a/x]` replaces. For the argument $`\#2`, a free variable of the outer context, the same variable under $`z` is one binder further away, so $`B[\#2/x]=\Pi z{:}\mathsf{U}_0.\,\#3`:

```lean
example : inst (.pi (.univ 0) (.var 1)) (.var 2) =
    .pi (.univ 0) (.var 3) := rfl

example : lift (single (.var 2)) 1 = .var 3 := rfl
```

`lift (single (.var 2))` sends `1` to `ren Nat.succ (.var 2)`, which is `.var 3`. Without the raise the result would be $`\Pi z{:}\mathsf{U}_0.\,\#2`, whose $`\#2` names the variable the outer context calls $`\#1`: a different variable, captured by the miscount. This lifting is the one used in the binder cases of Lemma 5.4.

*A reversed context is not well formed, but the typing judgment does not notice.* The context $`b{:}\mathsf{Bool},\ r{:}T(b)` is `[T (.var 0), .bool]`, newest first, and its reversal is `[.bool, T (.var 0)]`, whose oldest entry `T (.var 0)` would have to be a type in the empty context. Proving the negative uses the technique of Section 5.8 twice, because a derivation of `Has [] (T (.var 0)) _` may end in conversions:

```lean
example : WF [T (.var 0), .bool] :=
  .cons (.cons .nil .bool) (T_typed (.var .here))

theorem Has.not_var_nil (h : Has [] (.var i) A) :
    False := by
  generalize hΓ : ([] : List E) = Γ at h
  generalize ht : E.var i = t at h
  induction h with
  | var hl => cases hΓ; cases hl
  | conv _ _ _ ih _ => exact ih hΓ ht
  | _ => cases ht

theorem Has.ite_cond (h : Has Γ (.ite c t e) A) :
    Has Γ c .bool := by
  generalize hx : E.ite c t e = x at h
  induction h with
  | ite hc _ _ => cases hx; exact hc
  | conv _ _ _ ih _ => exact ih hx
  | _ => cases hx

theorem reversed_not_wf : ¬ WF [.bool, T (.var 0)] := by
  intro h
  cases h with
  | cons hOld _ =>
    cases hOld with
    | cons _ hT => exact (Has.ite_cond hT).not_var_nil

example : Has [.bool, T (.var 0)] (.var 1) (T (.var 2)) :=
  .var (.there .here)

end Dep
```

In `Has.not_var_nil` both the context and the term are generalized, since the `var` case needs the empty context and the other cases need the term. In `reversed_not_wf` the two `cases` reach the oldest entry, whose premise `hT` claims that `T (.var 0)` is a type in the empty context. The last example is the warning: `Has` does not inspect the context, so in the reversed context `#1` still receives the type `T (.var 2)`, which refers to a position the context does not have. The derivation is valid and meaningless, which is why theorems are stated for every context but read for well-formed ones.

# 5.10 Beyond This Chapter
%%%
tag := "ch22-s10"
number := false
%%%

Section 5.7 showed that the shortcut lets a typed program get stuck. That no closed program typed by the correct rules gets stuck is the safety theorem of the whole dependent language. Its preservation half would follow Chapter 3, with Lemma 5.4 for the β case, but one step is missing. A derivation of $`\lambda x.\,b:\Pi x{:}A.\,B` may end in conversions, and `Has.lam_inv` returns only $`\Pi x{:}A'.\,B'\equiv\Pi x{:}A.\,B` with $`x{:}A'\vdash b:B'`. To substitute $`a:A` into $`b` and land at $`B[a/x]` we need $`A\equiv A'` and $`B'\equiv B`: the injectivity of Π under conversion. It follows from confluence (the Church–Rosser property): convertible expressions compute to a common expression, and a product computes only to products. Confluence also gives $`\mathsf{Bool}\to\mathsf{Bool}\not\equiv\mathsf{Bool}`, used informally in Section 5.9. For β, conditionals and dependent eliminators it is usually proved with parallel reduction; the proof is long and beyond the scope of this book.

Chapter 3's safety theorem holds for the simple fragment of Part 1 only. The embedding of Chapter 4 carries Part 1's derivations into this language, not the theorem to programs that only this language can type, such as $`\mathsf{read}`. For those, this book offers the executions of Section 5.6 and the counterexample of Section 5.7.

The product also quantifies over types: $`\Pi X{:}\mathsf{U}_0.\,X\to X`, the type of the polymorphic identity, lies in $`\mathsf{U}_1` because its domain does, whereas System F's $`\forall X.\,X\to X` is impredicative, a type of the same kind as those it quantifies over. For the comparison, see Pierce's _Types and Programming Languages_, Chapter 23, and Aspinall and Hofmann's chapter “Dependent Types” in _Advanced Topics in Types and Programming Languages_.

# 5.11 New Lean Constructs in This Chapter
%%%
tag := "ch22-s11"
number := false
%%%

Later chapters use these constructs without further explanation.

:::table +header
*
  * Construct
  * What it does
  * Section
*
  * `have h : A := p`
  * Proves `A` and adds it to the local context as `h`; a chain of `have` lines assembles the premises of a derivation.
  * 5.6
*
  * `f (x := e)`
  * Named argument: supplies the argument of `f` whose parameter is called `x`, explicit or implicit.
  * 5.5
*
  * `.c a₁ … aₙ`
  * Dot-constructor notation: the constructor or function `c` in the namespace of the expected type.
  * 5.5
*
  * `change e`, `show e`
  * Replace the goal by a definitionally equal one; this is Lean's computation, not object-language conversion.
  * 5.8
*
  * `generalize h : e = x at h'`
  * Replaces `e` in `h'` by a fresh variable `x` and records `h`, so that induction on a derivation can proceed.
  * 5.8
*
  * `(b : Bool) → T b`
  * Lean's dependent function type, written `Bool → …` when the result does not mention `b`.
  * 5.5
*
  * `Bool.rec (motive := …)`
  * Lean's dependent eliminator of `Bool`, with the motive given by name and the `false` case first.
  * 5.5
*
  * `noncomputable def`
  * A definition without executable code, needed when it uses a recursor such as `Bool.rec` directly.
  * 5.5
:::

The exercise sheet, the homework sheet and their solutions for this chapter are separate Lean files, offered in the panel below the chapter.
