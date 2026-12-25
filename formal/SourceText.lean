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
  | "type" :: "=" :: rest => some (0,rest)
  | _ => none

private def inputs (words : List String) : Option (List Ix × Record.Slots) := do
  let mut args : Array Ix := #[]
  let mut slots : Array (Option Nat) := #[]
  let mut names : List (String × Nat) := []
  for word in words do
    if word == "_" then
      args := args.push (.var slots.size)
      slots := slots.push none
    else if word.front.isUpper then
      guard (word.toList.all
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
  guard (constantName name)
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

def problemWith (src planText : String) (values : List Nat) : Option Problem := do
  let (name,q,slots) ← parse src
  let plan ← TextRecord.decodePlan planText
  guard (plan.slots.take slots.length = slots)
  let p ← resolve plan (Source.target q)
  return ⟨name,q,plan,p,values⟩

theorem problemWith_inputs {src planText values d}
    (ok : problemWith src planText values = some d) : d.inputs = values := by
  simp [problemWith,Option.bind_eq_some_iff] at ok
  grind

def problem (src planText record : String) : Option Problem := do
  let [line] := TextRecord.lines record | failure
  problemWith src planText (← TextRecord.decodeValues line)

def validate (src planText record : String) : Option String := do
  let ⟨name,q,plan,p,values⟩ ← problem src planText record
  let answer ← Source.certify q plan p values
  let args := answer.val.map toString
  return "%check decide : (" ++ String.intercalate " " (name::args) ++ ")."

-- A candidate supplies the entire answer in source order. Run the definitions
-- of the annotated formula in dependency order, even for a rescheduled plan.
-- A shared slot may be visited more than once but must have a single value.
private def assign (cells : Array (Option Nat)) (limit i n : Nat) :
    Option (Array (Option Nat)) := do
  guard (n < limit)
  if h : i < cells.size then
    if let some old := cells[i] then guard (old = n)
    return cells.set i (some n)
  else failure

private def reconstruct (d : Problem) : Option (List Nat) := do
  let limit := 2 ^ d.plan.width
  let mut cells := d.plan.slots.toArray
  for arg in d.query.args, n in d.inputs do
    if let .var i := arg then cells ← assign cells limit i n
  for g in Scalar.gates d.formula do
    match g with
    | .add x y z | .mul x y z =>
      let some a ← cells[x]? | failure
      let some b ← cells[y]? | failure
      let n := match g with | .add .. => a + b | _ => a * b
      cells ← assign cells limit z n
    | _ => pure ()
  let mut values := #[]
  for slot in d.plan.slots, cell in cells do
    if slot.isNone then values := values.push (← cell)
  return values.toList

-- Reconstruction is untrusted. Check the resulting record and compare the
-- certified answer, including public arguments, with what was supplied.
def relationValues (src planText answer : String) : Option (List Nat) := do
  let d ← problem src planText answer
  let values ← reconstruct d
  let cert ← Source.certify d.query d.plan d.formula values
  guard (cert.val = d.inputs)
  return values

theorem relationValues_ok {src planText answer values}
    (ok : relationValues src planText answer = some values) :
    ∃ d, problem src planText answer = some d ∧
      Source.certified d.query d.plan d.formula = true ∧ Record.check d.plan values = true ∧
      (∃ cells, Record.prepare d.plan values = some cells ∧
        Source.answer d.query cells = d.inputs) ∧
      ∀ v R, Index.holds v R (Record.values d.inputs) d.query.body := by
  simp [relationValues,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨d,parsed,xs,_,_,⟨truth,checked⟩,rfl,rfl⟩ := ok
  obtain ⟨well,valid⟩ := (Source.certificate_exists d.query d.plan d.formula xs).mp
    (by simp [checked])
  refine ⟨d,parsed,well,valid,?_,truth⟩
  simp [Source.certify,well,valid] at checked
  split at checked <;> simp_all

#print axioms relationValues_ok
end No.SourceText
