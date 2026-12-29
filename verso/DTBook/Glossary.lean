import VersoManual

open Verso.Genre Manual

#doc (Manual) "Glossary" =>
%%%
tag := "glossary"
file := "glossary"
number := false
%%%

Look up a term in the part where you first met it. Each row gives the English term, its Korean equivalent, its meaning in this book and a link to the chapter that first uses it. The Korean edition uses the Korean column and avoids the variants listed in the book's terminology evidence.

* [Part 1 · Execution and Types](glossary/index.html#glossary-part-1) covers steps, rules and derivations, substitution and the safety of a simple language.
* [Part 2 · Types That Depend on Values](glossary/index.html#glossary-part-2) covers computation in types, dependent functions and pairs, and identity.
* [Part 3 · A Type Checker](glossary/index.html#glossary-part-3) covers the bidirectional checker, head reduction, certificates and what its answers mean.
* [Part 4 · Induction and Safety](glossary/index.html#glossary-part-4) covers natural-number induction, parallel reduction, confluence and dependent runtime safety.

*Spelling notes.* `constructor` is also the name of a Lean tactic; where a command is typed, keep the English spelling. The signal reader (신호 판독기) returns a reply (응답). In query mode (질의 모드), that reply is a function. A judgment is a proposition and a derivation is its evidence. When you speak of soundness or completeness, say which computation and which judgment are being connected.

# Part 1 · Execution and Types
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
  * An operation that builds data or evidence from its arguments. Each rule of an inductive judgment is a constructor: in Chapter 1 the three step rules for the conditional are the constructors of the step relation.
  * Chapter 1 · [§1.5](chapter-01/index.html#ch01-v2-s4)
*
  * inference rule
  * 추론 규칙
  * A rule with premises above a line and a conclusion below it. Chapter 1 defines one step of a conditional by three such rules.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-v2-s2)
*
  * judgment
  * 판단
  * A statement that a rule system can derive, such as $`t\to_v u` or $`\Gamma\vdash t:A`.
  * Chapter 1 · [§1.2](chapter-01/index.html#ch01-v2-s2)
*
  * derivation
  * 유도
  * A tree of rule instances whose root is the judgment it proves. Chapter 1 draws the derivation of one step of the nested circuit.
  * Chapter 1 · [§1.3](chapter-01/index.html#ch01-v2-s3)
*
  * inversion
  * 역전
  * Reading a derivation backwards from its conclusion: only a rule whose conclusion matches can have been used last. Chapter 1 shows in this way that no step leaves a literal.
  * Chapter 1 · [§1.6](chapter-01/index.html#ch01-v2-s5)
*
  * structural induction
  * 구조적 귀납법
  * A proof by cases on the constructors in which the claim may be assumed for the immediate parts. Chapter 1 proves facts about a conditional by induction on its syntax or on the derivation of a step.
  * Chapter 1 · [§1.7](chapter-01/index.html#ch01-v2-s6)
*
  * induction hypothesis
  * 귀납가정
  * The claim assumed for the immediate parts in an inductive proof. In the determinism proof of Chapter 1 it is the claim for the step that the premise of the first derivation makes.
  * Chapter 1 · [§1.7](chapter-01/index.html#ch01-v2-s6)
*
  * de Bruijn index
  * de Bruijn 인덱스
  * A natural number $`\#i` naming the $`i`-th enclosing binder counted outward from zero, eliminating bound-variable names and α-equivalence side conditions.
  * Chapter 2 · [§2.2](chapter-02/index.html#ch02-v2-s2)
*
  * simultaneous substitution
  * 동시 치환
  * An operation $`t[\sigma]` replacing every free index $`\#i` by $`\sigma(i)` in one pass while shifting under binders via $`\operatorname{lift}(\sigma)` to avoid variable capture.
  * Chapter 2 · [§2.3](chapter-02/index.html#ch02-v2-s3)
*
  * structural recursion
  * 구조적 재귀
  * Defining a function by cases on how its input was built, calling itself only on immediate parts. In Chapter 2 renaming and substitution recurse on the children of a term.
  * Chapter 2 · [§2.6](chapter-02/index.html#ch02-v2-s6)
*
  * call by value
  * 값 호출
  * The evaluation order in which a function and its argument are computed to values before the β step; a λ-abstraction is a value even when its body still contains computation.
  * Chapter 2 · [§2.4](chapter-02/index.html#ch02-v2-s4)
*
  * weakening
  * 약화
  * Extending a typing context with an unused assumption while shifting free indices so that the typing derivation remains valid.
  * Chapter 2 · [§2.8](chapter-02/index.html#ch02-v2-s7)
*
  * stuck term
  * 막힌 항
  * A term that is neither a value nor able to take a step, such as $`\mathsf{true}\ \mathsf{false}`. Type safety says that a closed well-typed program never reaches one.
  * Chapter 3 · [§3.1](chapter-03/index.html#ch03-v2-s1)
*
  * canonical form
  * 정준형
  * The shape that a closed value of a given type must have: a closed value of type $`\mathsf{Bool}` is a literal, and a closed value of an arrow type is a λ-abstraction.
  * Chapter 3 · [§3.3](chapter-03/index.html#ch03-v2-s3)
*
  * progress
  * 진행
  * The property that a closed well-typed term is a value or can take a step.
  * Chapter 3 · [§3.4](chapter-03/index.html#ch03-v2-s4)
*
  * preservation
  * 보존
  * The property that a step keeps the type of a well-typed term. Its β case uses the substitution theorem.
  * Chapter 3 · [§3.6](chapter-03/index.html#ch03-v2-s6)
*
  * type safety
  * 타입 안전성
  * Progress and preservation together: no term reached from a closed well-typed term is stuck. It says nothing about reaching a value.
  * Chapter 3 · [§3.6](chapter-03/index.html#ch03-v2-s6)
*
  * logical relation
  * 논리 관계
  * A family of predicates $`\mathrm{Good}_A` defined by recursion on types rather than syntax, strengthening the induction hypothesis at arrow types to prove termination.
  * Chapter 3 · [§3.8](chapter-03/index.html#ch03-v2-s8)
*
  * weak normalization
  * 약한 정규화
  * The guarantee that every closed well-typed term reaches a value in finitely many steps ($`\mathrm{Halts}\ t`).
  * Chapter 3 · [§3.8](chapter-03/index.html#ch03-v2-s8)
:::

# Part 2 · Types That Depend on Values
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
  * universe
  * 우주
  * A type whose elements are types. $`\mathsf{Bool}:\mathsf{U}_0` and $`\mathsf{U}_i:\mathsf{U}_{i+1}`; no universe is an element of itself.
  * Chapter 4 · [§4.3](chapter-04/index.html#ch04-v2-s3)
*
  * well-formed context
  * 적형 문맥
  * A context in which every assumption is a type in the context of the older assumptions. The judgment `WF` says it; theorems are stated for well-formed contexts.
  * Chapter 4 · [§4.6](chapter-04/index.html#ch04-v2-s6)
*
  * conversion
  * 변환
  * The least congruence and equivalence on expressions that contains the computation rules. The conversion rule lets a term of type $`A` have any convertible type $`B` that is itself a type.
  * Chapter 4 · [§4.4](chapter-04/index.html#ch04-v2-s4)
*
  * embedding
  * 매장
  * The translation $`\ulcorner\cdot\urcorner` of Part 1 into the language of Parts 2–3: it keeps terms and indices and sends each simple type to a closed type of the new grammar. Theorem 4.4 says that it carries every Part 1 derivation to a Part 2 derivation.
  * Chapter 4 · [§4.7](chapter-04/index.html#ch04-v2-s7)
*
  * dependent product
  * 의존 곱
  * The type $`\Pi x{:}A.\,B` of functions whose result type $`B` may mention the argument $`x`; an application $`f\,a` has type $`B[a/x]`. When $`x` does not occur in $`B` it is the arrow $`A\to B`. Also called the dependent function type.
  * Chapter 5 · [§5.2](chapter-05/index.html#ch05-v2-s2)
*
  * eliminator
  * 제거자
  * A term former that uses a value of a type by cases on how the value was built. The dependent eliminator of $`\mathsf{Bool}` chooses a branch for $`\mathsf{true}` and for $`\mathsf{false}` and gives the whole expression the type of its family at the scrutinee.
  * Chapter 5 · [§5.3](chapter-05/index.html#ch05-v2-s3)
*
  * motive
  * 모티브
  * Lean’s name for the type family $`z\mapsto P(z)` of an eliminator. The family fixes the type of each branch and the result. Lean's `Bool.rec` takes it as the argument `motive`.
  * Chapter 5 · [§5.3](chapter-05/index.html#ch05-v2-s3)
*
  * dependent pair
  * 의존 쌍
  * An element $`\langle a,v\rangle` of $`\Sigma x{:}A.\,B`, whose first component $`a` determines the type $`B[a/x]` of the second.
  * Chapter 6 · [§6.2](chapter-06/index.html#ch06-v2-s2)
*
  * projection
  * 사영
  * One of the two eliminators of a pair: $`\mathsf{fst}\ p:A` and $`\mathsf{snd}\ p:B[\mathsf{fst}\ p/x]`.
  * Chapter 6 · [§6.3](chapter-06/index.html#ch06-v2-s3)
*
  * identity type
  * 동일성 타입
  * The type $`\mathrm{Id}_A(a,b)` of evidence that $`a` and $`b` are equal; $`\mathsf{refl}\ a` is its element when the two ends are the same.
  * Chapter 7 · [§7.2](chapter-07/index.html#ch07-v2-s2)
*
  * transport
  * 수송
  * Moving a value of $`P(a)` to $`P(b)` along evidence $`h:\mathrm{Id}_A(a,b)`; along $`\mathsf{refl}` it computes to the value itself.
  * Chapter 7 · [§7.3](chapter-07/index.html#ch07-v2-s3)
:::

# Part 3 · A Type Checker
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
  * bidirectional type checking
  * 양방향 타입 검사
  * A checking algorithm that splits typing into synthesis, which returns a type, and checking against an expected type, so that no derivation has to be guessed.
  * Chapter 8 · [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * synthesis
  * 합성
  * The direction of bidirectional checking that computes a type for a term, written $`\Gamma\vdash t\Rightarrow A`.
  * Chapter 8 · [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * checking
  * 검사
  * The direction of bidirectional checking that verifies a term against a known target type, written $`\Gamma\vdash t\Leftarrow B`.
  * Chapter 8 · [§8.2](chapter-08/index.html#ch08-v2-s2)
*
  * type annotation
  * 타입 주석
  * A type written on a term, $`(t:A)`, so that a checker can synthesize a type for it; computation erases it.
  * Chapter 8 · [§8.3](chapter-08/index.html#ch08-v2-s3)
*
  * head reduction
  * 머리 축약
  * Fuel-bounded reduction (`whnf`) that evaluates only as far as needed to expose the outer type constructor or stuck neutral head.
  * Chapter 8 · [§8.4](chapter-08/index.html#ch08-v2-s4)
*
  * conversion certificate
  * 변환 인증서
  * An explicit tree (`Certificate`) returned by `compare` recording the head steps and structural congruences that witness $`A\equiv B`.
  * Chapter 8 · [§8.5](chapter-08/index.html#ch08-v2-s5)
*
  * soundness
  * 건전성
  * Relative to a set of rules, every success of the algorithm is justified by a derivation; a failure claims nothing. In Chapter 9 each successful answer of the checker, at any budget, yields a well-formed context and a derivation.
  * Chapter 9 · [§9.2](chapter-09/index.html#ch09-v2-s2)
*
  * completeness (type inference)
  * 완전성
  * For a checking algorithm, the property that every derivable judgment is accepted. The book's checker is not complete: $`(\lambda x.\,x)\ \mathsf{true}` has a derivation but is rejected at the unannotated λ. Annotatability, completeness for some more annotated term, is proved in the literature for other systems; for the book's budgeted checker with conversion, Chapter 9 leaves completeness outside the book.
  * Chapter 9 · [§9.8](chapter-09/index.html#ch09-v2-s8)
:::

# Part 4 · Induction and Safety
%%%
tag := "glossary-part-4"
number := false
%%%

:::table +header
*
  * English
  * Korean
  * Meaning
  * First use
*
  * natural number eliminator
  * 자연수 제거자
  * An operation with a family of result types, a base case at zero and a step that takes the predecessor and its recursive result.
  * Chapter 10 · [§10.3](chapter-10/index.html#ch10-v2-s3)
*
  * large elimination
  * 큰 제거
  * Elimination that computes a type by computing a value in a universe. The tuple example computes its type from the number of replies.
  * Chapter 10 · [§10.4](chapter-10/index.html#ch10-v2-s4)
*
  * unit type
  * 단위 타입
  * The type with introduction rule for the unit value, which ends the tuple of replies.
  * Chapter 10 · [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * empty type
  * 빈 타입
  * The type with no introduction rule. The eliminator gives an expression of any well-formed type from evidence of Empty.
  * Chapter 10 · [§10.5](chapter-10/index.html#ch10-v2-s5)
*
  * propositions as types
  * 명제로서의 타입
  * Reading a type as a proposition and an inhabitant as evidence. In Chapter 10 an identity type expresses an equation and the natural number eliminator constructs evidence by induction.
  * Chapter 1 · [§1.4](chapter-01/index.html#ch01-v2-s10)
*
  * parallel reduction
  * 병렬 환원
  * A relation $`t\Rightarrow u` that contracts any subset of visible redexes simultaneously, closed under parallel substitution (`Par.sub`).
  * Chapter 11 · [§11.2](chapter-11/index.html#ch11-v2-s2)
*
  * complete development
  * 완전 전개
  * A recursive function $`\operatorname{cd}(t)` that contracts every visible redex of $`t` at once so that $`t\Rightarrow u` always implies $`u\Rightarrow\operatorname{cd}(t)`.
  * Chapter 11 · [§11.4](chapter-11/index.html#ch11-v2-s4)
*
  * confluence
  * 합류성
  * The Church–Rosser property that convertible expressions $`A\equiv B` always step along multi-step parallel reduction $`\Rightarrow^*` to a common reduct $`D`.
  * Chapter 11 · [§11.5](chapter-11/index.html#ch11-v2-s5)
*
  * injectivity
  * 단사성
  * The consequence of confluence that $`\Pi x{:}A_1.\,B_1\equiv\Pi x{:}A_2.\,B_2` forces $`A_1\equiv A_2` and $`B_1\equiv B_2` (and likewise for $`\Sigma` and $`\mathrm{Id}`).
  * Chapter 11 · [§11.5](chapter-11/index.html#ch11-v2-s5)
:::
