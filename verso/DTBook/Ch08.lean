import DTBook.Disclosure
open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Variables, Binders and de Bruijn Indices" =>
%%%
tag := "ch08"
file := "chapter-08"
%%%

The boolean conditionals of Chapter 7 have no variables. Every term is closed, and a term such as $`\mathsf{if}\ \mathsf{T}\ \mathsf{then}\ \mathsf{F}\ \mathsf{else}\ \mathsf{T}` computes the negation of one fixed boolean. To negate any boolean we want to write a function, $`\lambda x{:}\mathsf{bool}.\,\mathsf{if}\ x\ \mathsf{then}\ \mathsf{false}\ \mathsf{else}\ \mathsf{true}`, and apply it to an argument. This needs three new forms: a variable $`x`, an abstraction $`\lambda x{:}A.\,t` that binds $`x` in its body $`t`, and an application $`t_1\,t_2`.

Applying a function means substituting the argument for the bound variable in the body. With named variables this operation is delicate. Take the function $`\lambda x.\lambda y.\,x`, which returns its first argument, and apply it to a free variable $`y`. Replacing $`x` by $`y` literally gives $`\lambda y.\,y`, the identity function: the inserted $`y`, which referred to something outside, has been *captured* by the inner binder. A correct substitution must first rename the inner binder, and proofs about substitution must then reason about the choice of fresh names.

This chapter avoids names altogether. A variable is written as a natural number, its *de Bruijn index*, which counts the binders between the occurrence and the binder it refers to. Alpha-equivalent terms become identical, and capture is avoided by adjusting indices instead of renaming binders. The price is arithmetic: when a term moves under a binder, its free variables must be shifted by one.

By the end of the chapter we will have defined the types and terms of the simply typed lambda calculus with booleans, the renaming and the simultaneous substitution of de Bruijn terms, and the substitution of one argument used by β-reduction. We will prove that the identity renaming leaves every term unchanged, by structural induction on the term, and check by computation that substitution under a binder does not capture.

# Types and terms
%%%
tag := "ch08-s1"
%%%

*Definition 8.1 (Types).* The types are given by the grammar $`A,B ::= \mathsf{bool} \mid A\to B`. The arrow associates to the right.

Types play no role in this chapter's computations. They appear because each abstraction carries the type of its parameter, as in Church's presentation of the simply typed lambda calculus. Chapter 9 uses these annotations to assign types to terms.

*Definition 8.2 (Terms).* The terms are given by the grammar

$$`t ::= \#i \mid \mathsf{true} \mid \mathsf{false} \mid \mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3 \mid \lambda{:}A.\,t \mid t_1\,t_2,`

where $`i` ranges over the natural numbers. The abstraction $`\lambda{:}A.\,t` binds one variable, and its scope is the body $`t`. An occurrence $`\#i` inside $`k` enclosing abstractions refers to the $`(i+1)`-th abstraction outward if $`i<k`. Then it is *bound*. If $`i\geq k`, it is *free*, and it refers to entry $`i-k` of the surrounding context, counted from the most recent entry.

The index of a variable is not its name. It is a distance, measured in binders, from the occurrence to its binder. The same variable therefore receives different indices at different depths.

*Example 8.1.* The term $`\lambda x{:}\mathsf{bool}.\,\lambda y{:}\mathsf{bool}.\,x` is written $`\lambda{:}\mathsf{bool}.\,\lambda{:}\mathsf{bool}.\,\#1`: between the occurrence of $`x` and its binder lies one other binder. The identity function $`\lambda x{:}\mathsf{bool}.\,x` is $`\lambda{:}\mathsf{bool}.\,\#0`. In $`\lambda{:}\mathsf{bool}.\,\#0\,\#1` the occurrence $`\#0` is bound by the abstraction and $`\#1` is free: it refers to entry $`0` of the context outside the abstraction.

Every alpha-equivalent pair of named terms has the same de Bruijn representation, because the representation records only which binder each occurrence refers to. The Lean types below represent the object language. `Tm.var i` is the variable $`\#i`, `Tm.lit b` a boolean literal, `Tm.ite` the conditional of Chapter 7, `Tm.lam A b` the abstraction with annotation $`A` and body $`b`, and `Tm.app f a` an application.

```lean
namespace STLC

inductive Ty where
  | bool
  | arr (dom cod : Ty)
  deriving DecidableEq, Repr

inductive Tm where
  | var (i : Nat)
  | lit (b : Bool)
  | ite (c t e : Tm)
  | lam (A : Ty) (body : Tm)
  | app (f a : Tm)
  deriving DecidableEq, Repr
```

# Renaming
%%%
tag := "ch08-s2"
%%%

A *renaming* is a function $`\rho:\mathbb N\to\mathbb N` on indices. It is a function of the metalanguage. Applying it to a term should change every free variable $`\#i` into $`\#\rho(i)` and leave the bound variables alone. Inside an abstraction, however, index $`0` is the bound variable of that abstraction, and index $`i+1` refers to what index $`i` referred to outside. The renaming must therefore be adjusted each time it passes a binder.

*Definition 8.3 (Lifting a renaming).* For a renaming $`\rho`, the renaming $`{\Uparrow}\rho` is defined by

$$`({\Uparrow}\rho)(0)=0,\qquad({\Uparrow}\rho)(i+1)=\rho(i)+1.`

The new binder owns index $`0`, so it is kept. An outer variable is first moved back across the binder, then renamed, then moved forward again.

*Definition 8.4 (Renaming a term).* The term $`t\langle\rho\rangle` is defined by structural recursion on $`t`:

$$`\begin{aligned}
\#i\langle\rho\rangle&=\#\rho(i)\\
b\langle\rho\rangle&=b\quad(b\in\{\mathsf{true},\mathsf{false}\})\\
(\mathsf{if}\ t_1\ \mathsf{then}\ t_2\ \mathsf{else}\ t_3)\langle\rho\rangle&=\mathsf{if}\ t_1\langle\rho\rangle\ \mathsf{then}\ t_2\langle\rho\rangle\ \mathsf{else}\ t_3\langle\rho\rangle\\
(\lambda{:}A.\,t)\langle\rho\rangle&=\lambda{:}A.\,t\langle{\Uparrow}\rho\rangle\\
(t_1\,t_2)\langle\rho\rangle&=t_1\langle\rho\rangle\,t_2\langle\rho\rangle.
\end{aligned}`

The most important renaming is the successor function. The term $`t\langle\mathsf{succ}\rangle` is the *shift* of $`t`: it adds one to every free variable of $`t`. A term must be shifted when it is moved into a context with one more entry at the front, for instance under one more binder.

*Example 8.2.* Shift the term $`\lambda{:}\mathsf{bool}.\,\#0\,\#1`. Under the abstraction the renaming becomes $`{\Uparrow}\mathsf{succ}`, which sends $`0` to $`0` and $`1` to $`\mathsf{succ}(0)+1=2`. The result is $`\lambda{:}\mathsf{bool}.\,\#0\,\#2`. The bound occurrence keeps its index, and the free occurrence now refers to entry $`1` of the context outside the abstraction, which is the old entry $`0` after a new entry has been added in front.

*Lemma 8.1 (Identity renaming).* For every term $`t`, $`t\langle\mathrm{id}\rangle=t`.

*Proof.* First, $`{\Uparrow}\mathrm{id}=\mathrm{id}`: both sides send $`0` to $`0` and $`i+1` to $`i+1`. Now use structural induction on $`t`. A variable becomes $`\#\mathrm{id}(i)=\#i`, and a literal is unchanged. For a conditional and an application, the induction hypotheses for the immediate subterms give the result. For an abstraction, $`(\lambda{:}A.\,t)\langle\mathrm{id}\rangle=\lambda{:}A.\,t\langle{\Uparrow}\mathrm{id}\rangle=\lambda{:}A.\,t\langle\mathrm{id}\rangle`, and the induction hypothesis for the body $`t` finishes the case. $`\square`

The abstraction case is where the induction property matters. The hypothesis for the body speaks about $`\mathrm{id}`, while the definition applies $`{\Uparrow}\mathrm{id}`. The equation $`{\Uparrow}\mathrm{id}=\mathrm{id}`, an equality of functions, connects the two.

# Substitution
%%%
tag := "ch08-s3"
%%%

A *substitution* is a function $`\sigma:\mathbb N\to\mathrm{Tm}` that assigns a term to every index. Applying it to a term replaces every free variable $`\#i` by $`\sigma(i)`, all at once. This *simultaneous substitution* includes renaming as the special case $`\sigma(i)=\#\rho(i)`, and it includes the substitution of one term for one variable, as we will see. As with renamings, a substitution must be adjusted when it passes a binder.

*Definition 8.5 (Lifting a substitution).* For a substitution $`\sigma`, the substitution $`{\Uparrow}\sigma` is defined by

$$`({\Uparrow}\sigma)(0)=\#0,\qquad({\Uparrow}\sigma)(i+1)=\sigma(i)\langle\mathsf{succ}\rangle.`

The new binder's variable is kept. An outer variable $`i+1` is replaced by the term that $`\sigma` assigns to $`i`. That term was meant for the context outside the binder, so it is shifted as a whole.

*Definition 8.6 (Substitution).* The term $`t[\sigma]` is defined by structural recursion on $`t`, like Definition 8.4, with the clauses

$$`\#i[\sigma]=\sigma(i),\qquad(\lambda{:}A.\,t)[\sigma]=\lambda{:}A.\,t[{\Uparrow}\sigma],`

and with the other constructors handled componentwise.

*Definition 8.7 (Substitution of one argument).* For a term $`a`, the substitution $`\sigma_a` is defined by $`\sigma_a(0)=a` and $`\sigma_a(i+1)=\#i`. In Lean it is `plug a`.

The substitution $`\sigma_a` is the one used when a function $`\lambda{:}A.\,b` is applied to $`a`. The body $`b` lives in a context with one more entry, index $`0`, than the application. The substitution puts $`a` at index $`0`, and it moves every other free variable of $`b` down by one, because the binder that occupied index $`0` disappears. β-reduction in Chapter 11 takes $`(\lambda{:}A.\,b)\,a` to $`b[\sigma_a]`.

*Example 8.3 (No capture).* In named notation, apply $`\lambda x.\lambda y.\,x` to a free variable. In de Bruijn notation the inner function is $`\lambda{:}\mathsf{bool}.\,\#1`, and we substitute the free variable $`\#0` for its outer variable, index $`0` outside the inner abstraction:

$$`(\lambda{:}\mathsf{bool}.\,\#1)[\sigma_{\#0}]=\lambda{:}\mathsf{bool}.\,\#1[{\Uparrow}\sigma_{\#0}]=\lambda{:}\mathsf{bool}.\,\#0\langle\mathsf{succ}\rangle=\lambda{:}\mathsf{bool}.\,\#1.`

Under the binder, the inserted $`\#0` was shifted to $`\#1`, so it still refers to the outside. Had we substituted $`\#0` without shifting, the result would be $`\lambda{:}\mathsf{bool}.\,\#0`, the identity function. That is exactly the capture of the opening paragraphs, now visible as a wrong index.

*Example 8.4.* Substituting a closed term under a binder changes nothing at the bound variable: $`(\lambda{:}\mathsf{bool}.\,\#0)[\sigma_{\mathsf{true}}]=\lambda{:}\mathsf{bool}.\,\#0`, because $`({\Uparrow}\sigma_{\mathsf{true}})(0)=\#0`.

The Lean definitions of renaming, substitution and `plug` follow Definitions 8.3–8.7 clause by clause. They appear in the Solutions, after the two lifting operations, which are Exercises 8.1 and 8.2. Chapter 9 uses the indices of this chapter to look up types in a context, and Chapter 10 proves that renaming and substitution preserve types.

# Exercises
%%%
tag := "ch08-s4"
number := false
%%%

Each exercise can be done in the Lean editor below or in a local copy of the chapter's code. Replace `sorry` by a definition or a proof and keep the declaration headers as they are. Exercises 8.1–8.5 share one block, because the later statements mention the functions defined in the earlier ones. The definitions of `rename`, `subst` and `plug` in the block are fixed.

*8.1.* Define `liftRen` following Definition 8.3. Index $`0` belongs to the new binder.

*8.2.* Define `liftSub` following Definition 8.5. Apply `rename Nat.succ` to the whole term that comes from outside.

*8.3.* Prove Lemma 8.1 by structural induction on the term.

:::disclosure
Hint

First prove `liftRen id = id` by function extensionality. With this equation available, the induction hypothesis can be used in the abstraction case.
:::

*8.4.* Check Example 8.3 by computation: substituting the free variable $`\#0` into $`\lambda{:}\mathsf{bool}.\,\#1` gives $`\lambda{:}\mathsf{bool}.\,\#1`.

*8.5.* Where does the shift `rename Nat.succ` send the indices $`0` and $`1` in the body of an abstraction? State the answer as an equation, as in Example 8.2, and prove it.

```lean -keep
def liftRen (ρ : Nat → Nat) : Nat → Nat := by
  sorry

def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .lit b => .lit b
  | .ite c t e =>
    .ite (rename ρ c) (rename ρ t) (rename ρ e)
  | .lam A b => .lam A (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)

def liftSub (σ : Nat → Tm) : Nat → Tm := by
  sorry

def subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .lit b => .lit b
  | .ite c t e =>
    .ite (subst σ c) (subst σ t) (subst σ e)
  | .lam A b => .lam A (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)

def plug (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => .var i

theorem rename_id (t : Tm) : rename id t = t := by
  sorry

theorem free_stays_free :
    subst (plug (.var 0)) (.lam .bool (.var 1))
      = .lam .bool (.var 1) := by
  sorry

theorem renameAcrossBinder :
    rename Nat.succ (.lam .bool (.app (.var 0) (.var 1)))
      = .lam .bool (.app (.var 0) (.var 2)) := by
  sorry
```

*8.6.* Let $`\sigma` be a substitution with $`\sigma(0)=\#2`. What is the body of $`(\lambda{:}\mathsf{bool}.\,\#1)[\sigma]`?

# Solutions and Further Reading
%%%
tag := "ch08-s5"
number := false
%%%

*8.1.* The first clause keeps the variable of the new binder. The second moves an outer variable back across the binder, renames it, and moves it forward again.

```lean
def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1
```

The two equations of Definition 8.3 now hold by computation.

```lean
example (ρ : Nat → Nat) : liftRen ρ 0 = 0 := rfl

example (ρ : Nat → Nat) (i : Nat) :
    liftRen ρ (i+1) = ρ i + 1 := rfl
```

With `liftRen` defined, renaming is Definition 8.4.

```lean
def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .lit b => .lit b
  | .ite c t e =>
    .ite (rename ρ c) (rename ρ t) (rename ρ e)
  | .lam A b => .lam A (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)
```

*8.2.* The variable of the new binder is kept. The term assigned to an outer variable is shifted as a whole.

```lean
def liftSub (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i+1 => rename Nat.succ (σ i)
```

Substitution is Definition 8.6, and `plug a` is the substitution $`\sigma_a` of Definition 8.7.

```lean
def subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .lit b => .lit b
  | .ite c t e =>
    .ite (subst σ c) (subst σ t) (subst σ e)
  | .lam A b => .lam A (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)

def plug (a : Tm) : Nat → Tm
  | 0 => a
  | i+1 => .var i
```

*8.3.* The equation `liftRen id = id` is proved by cases on the index. The induction on `t` then closes every case by unfolding `rename` and rewriting with the induction hypotheses.

```lean
theorem rename_id (t : Tm) : rename id t = t := by
  have lift : liftRen id = id := by
    funext i; cases i <;> rfl
  induction t <;> simp_all [rename]
```

*8.4.* Both sides compute to the same term.

```lean
theorem free_stays_free :
    subst (plug (.var 0)) (.lam .bool (.var 1))
      = .lam .bool (.var 1) := rfl
```

The other computations of §8.3 can be checked the same way. Example 8.4 holds by computation. For Example 8.3, `decide` uses the decidable equality of terms to confirm that the result is not the identity function $`\lambda{:}\mathsf{bool}.\,\#0`, which substitution without shifting would have produced. The last check shows that a shift leaves a bound variable unchanged, as in Example 8.2.

```lean
example :
    subst (plug (.lit true)) (.lam .bool (.var 0))
      = .lam .bool (.var 0) := rfl

example :
    subst (plug (.var 0)) (.lam .bool (.var 1))
      ≠ .lam .bool (.var 0) := by decide

example :
    rename Nat.succ (.lam .bool (.var 0))
      = .lam .bool (.var 0) := rfl
```

*8.5.* Index $`0` is the variable bound by the abstraction, so it stays $`0`. Index $`1` refers to entry $`0` of the outer context. The shift moves it to $`1` outside, and passing the binder adds one more, so it becomes $`2`.

```lean
theorem renameAcrossBinder :
    rename Nat.succ (.lam .bool (.app (.var 0) (.var 1)))
      = .lam .bool (.app (.var 0) (.var 2)) :=
  rfl
```

*8.6.* The body is $`\#3`. Under the binder, index $`1` corresponds to index $`0` outside, which $`\sigma` sends to $`\#2`. Lifting shifts this term by one, giving $`\#3`. The new binder's own $`\#0` is kept by the first clause of `liftSub`. The substitution `plug (.var 2)` is one such $`\sigma`, and computing with it confirms the answer.

```lean
example :
    subst (plug (.var 2)) (.lam .bool (.var 1))
      = .lam .bool (.var 3) := rfl

end STLC
```

*Further reading · Names, indices and levels.* Mimram §3.6.2 introduces de Bruijn indices by drawing the syntax tree and counting the abstractions to skip on the way from an occurrence up to its binder. TAPL chapter 6 develops the same representation with a shifting function that takes a cutoff and a substitution of one variable. This chapter instead uses renamings and simultaneous substitutions, with the lifting operations doing the work of the cutoff. Nederpelt and Geuvers §§1.4–1.6 define free variables, alpha-conversion and substitution for named terms. Comparing their definitions with Definitions 8.3–8.7 shows where the side conditions on fresh names have gone: into the shift inside $`{\Uparrow}\sigma`.

*Further reading · Composition.* Renamings and substitutions compose. For instance, a renaming followed by a substitution is the substitution $`\sigma\circ\rho`, and two substitutions in sequence form one substitution. Chapter 13 proves these laws in Lean, because the proof of normalization combines a closing substitution with the substitution of β-reduction.

# Sources and Formalization
%%%
tag := "ch08-s6"
number := false
%%%

The terms are those of the simply typed lambda calculus with booleans in Church style, as in Mimram, *Program = Proof* (edition of 2026-12-03), §4.1, and TAPL chapter 9, written with de Bruijn indices as in Mimram §3.6.2 and TAPL §§6.1–6.2. [Mimram, §3.1.4, p. 120](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=120) · [Mimram, §3.6.2, p. 157](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=157) · [TAPL contents](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf) · [Nederpelt–Geuvers, contents](https://assets.cambridge.org/97811070/36505/frontmatter/9781107036505_frontmatter.pdf#page=7)

* *Definitions 8.1 and 8.2.* Mimram §3.6.2 and §4.1; TAPL §6.1. Checked in Lean.
* *Definitions 8.3–8.7.* Formulated in this book, in the style of simultaneous substitution; compare TAPL §6.2 for shifting and substitution on nameless terms, and Mimram §3.1.4 for substitution with names. Checked in Lean (Exercises 8.1 and 8.2).
* *Examples 8.2–8.4.* Formulated in this book. Checked in Lean: Example 8.2 in Exercise 8.5, Example 8.3 in Exercise 8.4, and Example 8.4 by a computation in the solution of Exercise 8.4.
* *Lemma 8.1.* Formulated in this book. Checked in Lean (Exercise 8.3).
* *Named terms.* Nederpelt–Geuvers §§1.4–1.6 for free variables, alpha-conversion and substitution.
