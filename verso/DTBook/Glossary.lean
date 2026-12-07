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
* [New edition](glossary/index.html#glossary-new-edition) covers the vocabulary of the redesigned book in nine chapters: execution and simple types, types that depend on values, and a checker.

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

# New edition
%%%
tag := "glossary-new-edition"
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
  * New Chapter 5 · [§5.2](chapter-26/index.html#ch26-s2)
*
  * eliminator
  * 제거자
  * A term former that uses a value of a type by cases on how the value was built. The dependent eliminator of $`\mathsf{Bool}` chooses a branch for $`\mathsf{true}` and for $`\mathsf{false}` and gives the whole expression the type of its motive at the scrutinee.
  * New Chapter 5 · [§5.3](chapter-26/index.html#ch26-s3)
*
  * motive
  * 모티브
  * The type family $`z\mapsto P(z)` written in an eliminator; it says what type each branch must have and what type the result has. Lean's `Bool.rec` takes it as the argument `motive`.
  * New Chapter 5 · [§5.3](chapter-26/index.html#ch26-s3)
*
  * call by value
  * 값 호출
  * The evaluation order in which a function and its argument are computed to values before the β step; a λ-abstraction is a value even when its body still contains computation.
  * New Chapter 2 · [§2](chapter-23/index.html#ch23)
*
  * stuck term
  * 막힌 항
  * A term that is neither a value nor able to take a step, such as $`\mathsf{true}\ \mathsf{false}`. Type safety says that a closed well-typed program never reaches one.
  * New Chapter 3 · [§3](chapter-24/index.html#ch24)
*
  * canonical form
  * 정준형
  * The shape that a closed value of a given type must have: a closed value of type $`\mathsf{Bool}` is a literal, and a closed value of an arrow type is a λ-abstraction.
  * New Chapter 3 · [§3](chapter-24/index.html#ch24)
*
  * progress
  * 진행
  * The property that a closed well-typed term is a value or can take a step.
  * New Chapter 3 · [§3](chapter-24/index.html#ch24)
*
  * preservation
  * 보존
  * The property that a step keeps the type of a well-typed term. Its β case uses the substitution theorem.
  * New Chapter 3 · [§3](chapter-24/index.html#ch24)
*
  * type safety
  * 타입 안전성
  * Progress and preservation together: no term reached from a closed well-typed term is stuck. It says nothing about reaching a value.
  * New Chapter 3 · [§3](chapter-24/index.html#ch24)
*
  * universe
  * 우주
  * A type whose elements are types. $`\mathsf{Bool}:\mathsf{U}_0` and $`\mathsf{U}_i:\mathsf{U}_{i+1}`; no universe is an element of itself.
  * New Chapter 4 · [§4](chapter-25/index.html#ch25)
*
  * well-formed context
  * 적형 문맥
  * A context in which every assumption is a type in the context of the older assumptions. The judgment `WF` says it; theorems are stated for well-formed contexts.
  * New Chapter 4 · [§4](chapter-25/index.html#ch25)
*
  * conversion
  * 변환
  * The least congruence and equivalence on expressions that contains the computation rules. The conversion rule lets a term of type $`A` have any convertible type $`B` that is itself a type.
  * New Chapter 4 · [§4](chapter-25/index.html#ch25)
*
  * dependent pair
  * 의존 쌍
  * An element $`\langle a,v\rangle` of $`\Sigma x{:}A.\,B`, whose first component $`a` determines the type $`B[a/x]` of the second.
  * New Chapter 6 · [§6](chapter-27/index.html#ch27)
*
  * projection
  * 사영
  * One of the two eliminators of a pair: $`\mathsf{fst}\ p:A` and $`\mathsf{snd}\ p:B[\mathsf{fst}\ p/x]`.
  * New Chapter 6 · [§6](chapter-27/index.html#ch27)
*
  * identity type
  * 동일성 타입
  * The type $`\mathrm{Id}_A(a,b)` of evidence that $`a` and $`b` are equal; $`\mathsf{refl}\ a` is its element when the two ends are the same.
  * New Chapter 7 · [§7](chapter-28/index.html#ch28)
*
  * transport
  * 수송
  * Moving a value of $`P(a)` to $`P(b)` along evidence $`h:\mathrm{Id}_A(a,b)`; along $`\mathsf{refl}` it computes to the value itself.
  * New Chapter 7 · [§7](chapter-28/index.html#ch28)
*
  * bidirectional type checking
  * 양방향 타입 검사
  * A checking algorithm that splits typing into synthesis, which returns a type, and checking against an expected type, so that no derivation has to be guessed.
  * New Chapter 8 · [§8](chapter-29/index.html#ch29)
*
  * synthesis
  * 합성
  * The direction of bidirectional checking that computes a type for a term, written $`\Gamma\vdash t\Rightarrow A`.
  * New Chapter 8 · [§8](chapter-29/index.html#ch29)
*
  * type annotation
  * 타입 주석
  * A type written on a term, $`(t:A)`, so that a checker can synthesize a type for it; computation erases it.
  * New Chapter 8 · [§8](chapter-29/index.html#ch29)
*
  * embedding
  * 매장
  * The translation $`\ulcorner\cdot\urcorner` of Part 1 into the language of Parts 2–3: it keeps terms and indices and sends each simple type to a closed type of the new grammar. Theorem 4.4 says that it carries every Part 1 derivation to a Part 2 derivation.
  * New Chapter 4 · [§4](chapter-25/index.html#ch25)
:::
