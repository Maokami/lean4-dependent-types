import DTBook.Demo.Ch09

/-! Feed the same pre-induction terms to both checkers. Each row includes the
fuel, context, term, optional checking target and complete response. -/
namespace Dep.OldFragment

-- All 1,150 terms over these five leaves up to depth one.
def leaves : List E := [.var 0, .univ 0, .bool, .lit true, .lit false]
def grow (xs : List E) : List E :=
  leaves ++ xs.map .lam ++ xs.map .fst ++ xs.map .snd ++ xs.map .refl ++
  (xs.flatMap fun a => xs.flatMap fun b => [.pi a b, .app a b, .sigma a b, .pair a b, .ann a b]) ++
  (xs.flatMap fun a => xs.flatMap fun b => xs.flatMap fun c => [.ite a b c, .id a b c, .transport a b c]) ++
  (xs.flatMap fun a => xs.flatMap fun b => xs.flatMap fun c => xs.flatMap fun d => [.elim a b c d])
def depth1 : List E := grow leaves

-- Fixed inputs from the reader, packet and transport examples in Chapters 8–9.
def read : E :=
  .lam (.elim (T (.var 0)) (.var 0) (.lit true) flipBit)
def consume : E :=
  .lam (.app
    (.elim (arr (T (.var 0)) .bool) (.fst (.var 0))
      (.lam (.var 0)) (.lam (.app (.var 0) (.lit true))))
    (.snd (.var 0)))
def moveReply (c h r : E) : E :=
  .pair c (.transport (T (.var 0)) h r)
def readerSignature : E := .pi .bool (T (.var 0))

def checkedReaderCall (reader : E) : E :=
  .app (.app (.ann reader readerSignature) (.lit false))
    (.lit true)

def misannotatedReaderCall (reader : E) : E :=
  let immediate := .app (.ann reader readerSignature)
    (.lit true)
  .app (.ann immediate (T (.lit false))) (.lit true)
def send (b : E) : E := .pair b (.app (.ann read readerSignature) b)
def negate (b : E) : E := .ite b (.lit false) (.lit true)

-- Include the expansions tested by the send, negate and Courier exercises.
def examples : List (Nat × List E × E × Option E) := [
  (32, [], checkedReaderCall read, none),
  (32, [], misannotatedReaderCall read, none),
  (32, [], .app (.ann read readerSignature) (.lit true), none),
  (32, [], .lit true, some .bool),
  (32, [], read, none), (32, [], read, some readerSignature),
  (0, [], checkedReaderCall read, none),
  (32, [], .univ 0, some (.univ 0)),
  (32, [], consume, some (arr Packet .bool)),
  (32, [T (.var 2), .id .bool (.var 1) (.var 0), .bool, .bool],
    moveReply (.var 2) (.var 1) (.var 0), some Packet),
  (8, [], .lit true, some (.ite (.lit true) .bool (.lit true))),
  (32, [], .app (.ann consume (arr Packet .bool)) (.pair (.lit false) flipBit), none),
  (32, [], moveReply (.lit true) (.ann (.refl (.lit true)) (.id .bool (.lit true) (.lit true)))
    (.lit true), some Packet),
  (9, [], read, some readerSignature), (10, [], read, some readerSignature),
  (32, [], .app (.ann (.lam (.pair (.var 0) (.app read (.var 0)))) (.pi .bool Packet)) flipBit, none),
  (32, [], .app (.app (.ann read readerSignature) (.lit true)) (.lit true), none),
  (32, [], .ann (.lam (.var 0)) (.pi .bool .bool), some (.pi (T (.lit true)) .bool)),
  (32, [.bool], .refl (.var 0), some (.id .bool (.var 0) (.ite (.lit false) (.lit false) (.var 0)))),
  (32, [.bool], .refl (.var 0), some (.id .bool (.var 0) (.lit false))),
  (32, [.bool], .lit true, some (T (.lit true))),
  (32, [], .ite (.lit true) (.lit true) flipBit, some .bool),
  (32, [], flipBit, some .bool),
  (32, [], .app (.lam (.var 0)) (.lit true), none),
  (32, [], .app (.ann (.lam (.var 0)) (arr .bool .bool)) (.lit true), none),
  (32, [], send (.lit false), some Packet), (32, [.bool], send (.var 0), some Packet),
  (32, [], send flipBit, some Packet), (0, [], send (.lit true), some Packet),
  (32, [], send .bool, some Packet), (32, [], send (.var 0), some Packet),
  (13, [], send (.lit false), some Packet), (14, [], send (.lit false), some Packet),
  (32, [], negate (.lit false), some .bool), (32, [.bool], negate (.var 0), some .bool),
  (32, [], negate .bool, some .bool), (32, [], negate (.var 0), some .bool),
  (0, [], negate (.lit true), some .bool)]

def observe (k : Nat) (Γ : List E) (t : E) (goal : Option E) : IO Unit := do
  let result := match goal with
    | none => reprStr (Check.infer k Γ t)
    | some A => reprStr (Check.check k Γ t A)
  IO.println ((reprStr (k, Γ, t, goal) ++ "\t" ++ result).replace "\n" " ")
end Dep.OldFragment

open Dep Dep.OldFragment

def main : IO Unit := do
  for (k, Γ, t, A) in examples do
    for n in [k, 0, 1, 2, 8, 32] do observe n Γ t A
  for Γ in [[], [E.bool]] do
    for k in [0, 1, 2, 8, 32] do
      for t in depth1 do
        for A in [none, some E.bool, some (.univ 0), some (.pi .bool .bool), some (T (.lit true))] do
          observe k Γ t A
