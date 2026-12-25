import Source
import FindText
import PlanText

/- Reconstruct wire annotations from the exported plan. The checker
   subsequently compares all syntax, addresses and gate coverage.
   This reader handles one transparent scalar family and one query. -/
namespace No.SourceText
open No.Scalar No.Index No.FindText

private def header : List String → Option (Nat × List String)
  | "nat" :: "->" :: rest => do
    let (n,tail) ← header rest
    return (n+1,tail)
  | "type" :: "=" :: "fn" :: rest => some (0,rest)
  | _ => none

private def inputs (words : List String) : Option (List Ix × Record.Slots) := do
  let mut args : Array Ix := #[]
  let mut slots : Array (Option Nat) := #[]
  let mut names : List (String × Nat) := []
  for word in words do
    if word == "_" then
      args := args.push (.var slots.size)
      slots := slots.push none
    else if word.startsWith "?" then
      guard (word.length > 1 && (word.toList.drop 1).all
        (fun c => c.isAlphanum || c = '_' || c = '\''))
      match names.lookup word with
      | some i => args := args.push (.var i)
      | none =>
        names := (word, slots.size) :: names
        args := args.push (.var slots.size)
        slots := slots.push none
    else
      let n ← word.toNat?
      if !slots.contains (some n) then slots := slots.push (some n)
      args := args.push (.lit n)
  return (args.toList,slots.toList)

def parse (src : String) : Option (String × Source.Query × Record.Slots) := do
  let name :: ":" :: hs := tokens src | failure
  guard (identifier name)
  let (arity, rest) ← header hs
  guard (0 < arity)
  let vars := rest.take arity
  guard (vars.all identifier && vars.length = arity && vars.Nodup)
  let "=" :: ">" :: body := rest.drop arity | failure
  let (ty,"." :: "%query" :: relation :: args) ← formula vars (body.length*3+4) body | failure
  guard (name = relation ∧ args.length = arity+1 ∧ args.getLast? = some ".")
  let (params,slots) ← inputs (args.take arity)
  return (name,⟨ty,params⟩,slots)

private def output (p : Record.Plan) (mul : Bool) (a b : Nat) : Option Nat :=
  p.gates.findSome? fun gate =>
    match gate with
    | .add x y z => if !mul && x=a && y=b then some z else none
    | .mul x y z => if mul && x=a && y=b then some z else none
    | _ => none

private def annotate (p : Record.Plan) : Ix → Option Expr
  | .var i => some (.arg i)
  | .lit k => do
    let i := p.slots.idxOf (some k)
    guard (i < p.slots.length)
    return .literal i k
  | .add x y => do
    let a ← annotate p x
    let b ← annotate p y
    return .add (← output p false (wire a) (wire b)) a b
  | .mul x y => do
    let a ← annotate p x
    let b ← annotate p y
    return .mul (← output p true (wire a) (wire b)) a b

def resolve (p : Record.Plan) : Index.Ty → Option Formula
  | .lt x y => return .atom .lt (← annotate p x) (← annotate p y)
  | .ne x y => return .atom .ne (← annotate p x) (← annotate p y)
  | .neg (.lt x y) => return .atom .notLT (← annotate p x) (← annotate p y)
  | .neg (.ne x y) => return .atom .notNE (← annotate p x) (← annotate p y)
  | .both a b => return .both (← resolve p a) (← resolve p b)
  | _ => none

structure Problem where
  name : String
  query : Source.Query
  plan : Record.Plan
  formula : Formula
  inputs : List Nat

def problem (src planText record : String) : Option Problem := do
  let (name,q,slots) ← parse src
  let plan ← TextRecord.decodePlan planText
  guard (plan.slots.take slots.length = slots)
  let p ← resolve plan (Source.target q)
  let [line] := TextRecord.lines record | failure
  let values ← TextRecord.decodeValues line
  return ⟨name,q,plan,p,values⟩

def validate (src planText record : String) : Option String := do
  let ⟨name,q,plan,p,values⟩ ← problem src planText record
  let answer ← Source.certify q plan p values
  let args := answer.val.map toString
  return "%check decide : (" ++ String.intercalate " " (name::args) ++ ")."

end No.SourceText
