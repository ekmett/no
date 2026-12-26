import EventText

/- One typed definition and a final synthesis goal. The two opaque
   headers must agree with the real token stream, including the
   type of the body goal and the order of all earlier declarations. -/
namespace No.EventText
open Explicit (Raw)

structure SourceOverlay where
  prior : List String
  typeTokens : List String
  termTokens : List String
  goal : List String
  certificate : String

-- The body goal supplies the length of the declared type. In particular
-- a dot inside a pi binder does not end the declaration.
private def locateDefinition (real shadow body : List String) : Option SourceOverlay := do
  let "%synth" :: certificate :: ":" :: rest := body.dropWhile (· != "%synth") | failure
  let ";" :: ty := rest.reverse | failure
  let before := shadow.takeWhile (· != "%synth")
  let goal := shadow.drop before.length
  let "%synth" :: who :: ":" :: target := goal | failure
  guard (LFSyntax.constantName who && LFSyntax.constantName certificate)
  guard (target.length > 1 ∧ target.getLast? = some ";" ∧ ty ≠ [])
  let prior := before.take (before.length - (ty.length+3))
  guard (prior = [] ∨ prior.getLast? = some ";")
  let ";" :: rhs := (real.takeWhile (· != "%synth")).reverse | failure
  let tokens := rhs.reverse.drop before.length
  guard (tokens ≠ [] ∧ ";" ∉ tokens ∧ "=" ∉ tokens ∧ "=" ∉ ty ∧ "=" ∉ goal)
  return ⟨prior,ty.reverse,tokens,goal,certificate⟩

def SourceOverlay.declaration (o : SourceOverlay) (name : String) :=
  o.prior ++ [name,":"] ++ o.typeTokens

def sourceOverlay (real shadow body name : String) : Option SourceOverlay := do
  guard (real.utf8ByteSize ≤ 262144 ∧ shadow.utf8ByteSize ≤ 262144 ∧ body.utf8ByteSize ≤ 262144)
  guard (LFSyntax.constantName name)
  let r := LFSyntax.tokens real
  let s := LFSyntax.tokens shadow
  let b := LFSyntax.tokens body
  let o ← locateDefinition r s b
  let d := o.declaration name
  guard (r = d ++ ["="] ++ o.termTokens ++ [";"] ++ o.goal ∧
    s = d ++ [";"] ++ o.goal ∧
    b = d ++ [";","%synth",o.certificate,":"] ++ o.typeTokens ++ [";"] ∧
    "=" ∉ o.prior)
  return o

theorem sourceOverlay_exact {real shadow body name o}
    (ok : sourceOverlay real shadow body name = some o) :
    let d := o.declaration name
    LFSyntax.tokens real = d ++ ["="] ++ o.termTokens ++ [";"] ++ o.goal ∧
    LFSyntax.tokens shadow = d ++ [";"] ++ o.goal ∧
    LFSyntax.tokens body = d ++ [";","%synth",o.certificate,":"] ++ o.typeTokens ++ [";"] ∧
    "=" ∉ o.prior := by
  simp only [sourceOverlay,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,r,_,_,exact,done⟩ := ok
  obtain rfl := Option.some.inj done
  simpa [guard] using exact

namespace SourceOverlay

-- Resolve local names before globals, including the arithmetic heads.
-- The index is the position in the entire mixed lexical telescope.
private def token (names locals : List String) (x : String) : Option Raw := do
  if let some i := locals.idxOf? x then return .var i
  if x == "add" then return .add
  if x == "mul" then return .mul
  if x.front.isDigit then
    guard (x.length ≤ 78)
    let n ← x.toNat?
    guard (n < 2^256 ∧ x = toString n)
    return .num n
  return .atom (objectKey (← names.idxOf? x))

-- Parentheses group an expression in head or argument position.
-- A stack avoids recursion on the size of a malformed token stream.
private abbrev Part := Raw × Nat

private def attach (current : Option Part) (next : Part) : Option Part := do
  let some (f,d) := current | return next
  let depth := max d next.2 + 1
  guard (depth ≤ 256)
  return (.app f next.1,depth)

-- The resolver supplies globals and locals. A hidden operand is
-- delimited by braces at exactly the positions its source head hides.
def readApplication (resolve : String → Option Raw) (hidden : Raw → Bool)
    (stops tokens : List String) : Option (Raw × Nat × List String) := do
  let mut stack : List (Option Part × Bool) := []
  let mut current : Option Part := none
  let mut tail := tokens
  for x in tokens do
    if stack.isEmpty && stops.contains x then break
    tail := tail.tail
    if x == "(" || x == "{" then
      let brace := x == "{"
      guard (stack.length < 256 && (current.any fun head => hidden head.1) == brace)
      stack := (current,brace) :: stack
      current := none
    else if x == ")" || x == "}" then
      let (head,brace) :: rest := stack | failure
      let some arg := current | failure
      guard (brace = (x == "}"))
      current := some (← attach head arg)
      stack := rest
    else
      guard (current.all fun head => !hidden head.1)
      current := some (← attach current (← resolve x,1))
  guard stack.isEmpty
  let some (t,d) := current | failure
  return (t,d,tail)

-- A transparent group must preserve the term, its depth and the
-- caller's delimiter. Bound grouping and application depth separately.
#guard Id.run do
  let parse := readApplication (fun _ => some (.var 0)) (fun _ => false) [";"]
  let group := fun n => List.replicate n "(" ++ ["x"] ++ List.replicate n ")" ++ [";"]
  let flat := fun n => List.replicate n "x"
  return parse (group 256) == some (.var 0,1,[";"]) && (parse (group 257)).isNone &&
    (parse (flat 256)).isSome && (parse (flat 257)).isNone

-- This fragment takes one explicit lambda prefix, followed by an
-- applicative body. Types and linear uses are checked independently.
def readBodyIn (names tokens : List String)
    (hidden : Nat → Raw → Bool := fun _ _ => false) : Option Raw := do
  let tokens ← LFSyntax.lambdaBody tokens
  let vars := tokens.takeWhile (· != "=>")
  let (binders,spine) ← match tokens.drop vars.length with
    | [] => pure ([],tokens)
    | "=>" :: rest => do
      guard (vars ≠ [] ∧ vars.length < 256 ∧ vars.all LFSyntax.identifier)
      pure (vars,rest)
    | _ => failure
  let (e,depth,[]) ← readApplication (token names binders.reverse) (hidden binders.length) [] spine | failure
  guard (binders.length + depth ≤ 256)
  return binders.foldr (fun _ t => .lam t) e

def readBody (o : SourceOverlay) (s : Header) : Option Raw :=
  readBodyIn (s.objects.map Prod.fst) o.termTokens

def «matches» (o : SourceOverlay) (s : Header) (raw : Raw) : Bool :=
  decide (o.readBody s = some raw)

theorem matches_iff {o : SourceOverlay} {s raw} :
    o.matches s raw = true ↔ o.readBody s = some raw := decide_eq_true_iff

theorem unique {o : SourceOverlay} {s x y} (a : o.matches s x = true) (b : o.matches s y = true) :
    x = y := Option.some.inj ((matches_iff.mp a).symm.trans (matches_iff.mp b))

end SourceOverlay

-- A body can refer only to objects declared before its own slot.
def Delta.earlier (slot : Nat) (body : Raw) : Bool :=
  (Eliminators.refs 0 body).all fun
    | .global i => decide (i < objectKey slot)
    | .bound _ => false

#print axioms sourceOverlay_exact
#print axioms SourceOverlay.unique
end No.EventText

namespace No.IndexPositive
open EventText

-- Check the prefix of source objects generated by data declarations.
private def covers (d : DataBlock) (j : Nat) : Bool :=
  decide (d.first ≤ j ∧ j ≤ d.caseSlot)

def dataBefore (h : Header) (stop : Nat) : Bool :=
  (List.range stop).all fun j => h.data.any fun d => covers d j

end No.IndexPositive
