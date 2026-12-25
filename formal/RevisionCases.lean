import ModuleRevision

/- Differential driver for checked_revision_cases. Each line identifies
   an entry header and a set of immutable sources. A test declaration is
   an explicit natural definition, using a literal, addition, a qualified
   operand or an open name. Costs are calibrated by the Rust checker. -/
open No.Revision

private structure Item where
  owner : Id
  text : Source
  header : Header
  symbol : Id
  op : Nat
  dependency : Id
  arg : Nat
  delta : Nat
  ticks : Nat
  deriving DecidableEq

private structure Edit where
  reset : Bool
  budget : Nat
  entry : Header
  items : List Item

private def ids : List Nat → Option (List Id × List Nat)
  | [] => none
  | n::ns => if n ≤ ns.length then some (ns.take n,ns.drop n) else none

private def header (xs : List Nat) : Option (Header × List Nat) := do
  let (imports,rest) ← ids xs
  let (opens,tail) ← ids rest
  return (⟨imports,opens⟩,tail)

private def items : Nat → List Nat → Option (List Item)
  | 0, [] => some []
  | n+1, i::src::tail => do
    let (h,sym::op::dep::arg::delta::ticks::rest) ← header tail | failure
    guard (op ≤ 3)
    return ⟨i,src,h,sym,op,dep,arg,delta,ticks⟩ :: (← items n rest)
  | _, _ => none

private def edit (line : String) : Option Edit := do
  let reset::budget::args ← (line.splitOn " ").mapM String.toNat? | failure
  let (entry,n::rest) ← header args | failure
  guard (reset ≤ 1)
  return ⟨reset == 1,budget,entry,← items n rest⟩

private abbrev Contents := List ((Id × Source) × Item)
private abbrev Cell := Qualified × Nat

-- A reference must be visible before it can read the checked arena.
-- This distinguishes a private dependency from a missing definition.
private def checker (contents : Contents) : Checker Cell Unit where
  initial := fun _ => []
  initialControl := ()
  reserved := fun _ _ => []
  check := fun arena _ f scope => do
    let d ← contents.lookup (f.1,f.2.text)
    guard (d.symbol ∉ scope.opened.map Prod.snd)
    let x ← match d.op with
      | 0 => some 0
      | 1 => some d.arg
      | 2 => do
        let key := (d.dependency,d.arg)
        guard (key ∈ scope.qualified)
        (arena 0).lookup key
      | _ => do
        let key ← scope.opened.find? (fun key => key.2 == d.arg)
        (arena 0).lookup key
    let value := x + d.delta
    return ⟨fun _ => [((d.owner,d.symbol),value)],(),[d.symbol],d.ticks,0⟩

private def pairs (xs : List Qualified) :=
  let le (a b : Qualified) := decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))
  xs.length :: (xs.mergeSort le).flatMap (fun q => [q.1,q.2])

private def output (prior : Snapshot Cell Unit) (t : Checked Cell Unit) : List Nat :=
  let cells := t.imports.arenas 0
  let seen := common prior.files t.imports.files
  [1,t.imports.left,seen,cells.length] ++ cells.flatMap (fun x => [x.1.1,x.1.2,x.2]) ++
    pairs t.scope.qualified ++ pairs t.scope.opened

def main : IO Unit := do
  let mut sources : Contents := []
  let mut last : Option (Snapshot Cell Unit) := none
  let mut budget := 0
  for line in (← (← IO.getStdin).readToEnd).trim.splitOn "\n" do
    let some e := edit line | throw (IO.userError "invalid revision case")
    if e.reset then
      sources := []
      last := none
      budget := e.budget
    if budget != e.budget then throw (IO.userError "unannounced budget change")
    for f in e.items do
      let key := (f.owner,f.text)
      if let some old := sources.lookup key then
        if old != f then throw (IO.userError "inconsistent file identity")
      else
        sources := (key,f) :: sources
    let m : Manifest := ⟨e.entry,0,e.items.map (fun f => (f.owner,f.text))⟩
    let parse : Parser := fun i src => (sources.lookup (i,src)).map (·.header)
    let c := checker sources
    let prior := last.getD (fresh c budget)
    match recheck parse c .verifier budget prior m with
    | none => IO.println "0"
    | some r =>
      IO.println (String.intercalate " " ((output prior r).map toString))
      last := some r.imports
