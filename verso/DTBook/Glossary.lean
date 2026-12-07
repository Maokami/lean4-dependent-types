import VersoManual

open Verso.Genre Manual

#doc (Manual) "Glossary" =>
%%%
tag := "glossary"
file := "glossary"
number := false
%%%

Look up a term in the part where you first met it. Each row gives the English term, its Korean equivalent, its meaning in this book and a link to the chapter that first uses it. The Korean edition uses the Korean column and avoids the variants listed in the book's terminology evidence.

* [Part 1 · Specifications and Proofs in Lean](glossary/index.html#glossary-part-1) covers the vocabulary of constructing evidence and recursion on lists.
* [Part 2 · Evaluation, Binding and Types of an Object Language](glossary/index.html#glossary-part-2) covers judgments, rules and their derivations.
* [Part 3 · Dependent Types and a Small Core Checker](glossary/index.html#glossary-part-3) covers the correctness of a checker.
* [New edition pilot · Chapter 5](glossary/index.html#glossary-pilot-5) covers the vocabulary of dependent functions in the redesigned book.

*Reading the chapter notes.* Each chapter ends with *Sources and Formalization*. Look up a statement by its number. The source says where the statement or exercise comes from. *Checked in Lean* (Lean으로 검사됨) means that the book build elaborates a proof of the stated result in the chapter's Lean blocks. *Paper proof only* (종이 증명만) means the chapter argues in prose and no Lean proof is checked.

*Spelling notes.* `constructor` is also the name of a Lean tactic; where a command is typed, keep the English spelling. A judgment is a proposition and a derivation is its evidence. When you speak of soundness or completeness, say which computation and which judgment are being connected.

# Part 1 · Specifications and Proofs in Lean
%%%
tag := "glossary-part-1"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * constructor
  * 생성자
  * An operation that builds evidence or data from its arguments. In Chapter 2, `Or.inl` and `Or.inr` hold the evidence for the left or the right side of a disjunction.
  * Chapter 2 · [§2](chapter-02/index.html#ch02)
*
  * structural recursion
  * 구조적 재귀
  * Defining a function by cases on how its input was built, calling itself only on immediate parts. The counting function of Chapter 4 calls itself on the tail of a list.
  * Chapter 4 · [§4](chapter-04/index.html#ch04)
*
  * structural induction
  * 구조적 귀납법
  * A proof by constructors in which the claim may be assumed for the immediate parts. In Chapter 4, a list is either empty or a head followed by a tail, and the claim for the whole list follows from the induction hypothesis for its tail.
  * Chapter 4 · [§4](chapter-04/index.html#ch04)
:::

# Part 2 · Evaluation, Binding and Types of an Object Language
%%%
tag := "glossary-part-2"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * induction hypothesis
  * 귀납가정
  * The claim already established for a smaller derivation or a smaller part of the input in an induction step.
  * Chapter 7 · [§7](chapter-07/index.html#ch07)
*
  * judgment
  * 판단
  * A relation asserted between a context, a term and a type, such as `HasType Γ e A`; its derivability is specified by inference rules.
  * Chapter 9 · [§9](chapter-09/index.html#ch09)
*
  * inference rule
  * 추론 규칙
  * A rule licensing a conclusion once its premise judgments have been derived. In Chapter 9 a rule builds the typing derivation of an application from derivations for its parts.
  * Chapter 9 · [§9](chapter-09/index.html#ch09)
*
  * derivation
  * 유도
  * A finite tree recording the rules and premises that establish a particular judgment; in Lean, a value of the inductive judgment.
  * Chapter 9 · [§9](chapter-09/index.html#ch09)
*
  * inversion
  * 역전
  * Analysing the last rule of a given derivation to recover the premises that must have held.
  * Chapter 11 · [§11](chapter-11/index.html#ch11)
*
  * completeness (type inference)
  * 완전성
  * Relative to a set of rules, every derivable judgment is found by the algorithm. In Chapter 12, whenever a typing derivation exists the inference function succeeds.
  * Chapter 12 · [§12](chapter-12/index.html#ch12)
:::

# Part 3 · Dependent Types and a Small Core Checker
%%%
tag := "glossary-part-3"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * soundness
  * 건전성
  * Relative to a set of rules, every answer the algorithm gives is justified by a derivation. In Chapter 20, a successful checker result yields a well-formed context and a declarative typing derivation.
  * Chapter 20 · [§20](chapter-20/index.html#ch20)
:::

# New edition pilot · Chapter 5
%%%
tag := "glossary-pilot-5"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * dependent product
  * 의존 곱
  * The type $`\Pi x{:}A.\,B` of functions whose result type $`B` may mention the argument $`x`; an application $`f\,a` has type $`B[a/x]`. When $`x` does not occur in $`B` it is the arrow $`A\to B`. Also called the dependent function type.
  * Pilot of Chapter 5 · [§5.2](chapter-26/index.html#ch26-s2)
*
  * eliminator
  * 제거자
  * A term former that uses a value of a type by cases on how the value was built. The dependent eliminator of $`\mathsf{Bool}` chooses a branch for $`\mathsf{true}` and for $`\mathsf{false}` and gives the whole expression the type of its motive at the scrutinee.
  * Pilot of Chapter 5 · [§5.3](chapter-26/index.html#ch26-s3)
*
  * motive
  * 모티브
  * The type family $`z\mapsto P(z)` written in an eliminator; it says what type each branch must have and what type the result has. Lean's `Bool.rec` takes it as the argument `motive`.
  * Pilot of Chapter 5 · [§5.3](chapter-26/index.html#ch26-s3)
:::
