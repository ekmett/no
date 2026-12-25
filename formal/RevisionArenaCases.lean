import RevisionFused

/- Read a plan and a sequence of actual full or compact word records.
   Reconstruct omitted outputs from the plan in gate order. -/
open No No.Record No.RecordLimbs No.TapeRevision

private def address : Option Source → String
  | some .literal => "l"
  | some (.retained j) => s!"p{j}"
  | some (.replacement j) => s!"s{j}"
  | none => "-"

private def eventLabel : No.TapeRevision.Event → String
  | .reuse => "r"
  | .generated => "g"
  | .same => "s"
  | .checked => "c"
  | .failed => "x"
  | .overflow => "o"

private def observe (p : Plan) (h : Snapshot) (line : String) : Option (Snapshot × String) := do
  let [status,text] := line.splitOn "|" | failure
  guard (status ∈ ["accept","fail","reject"])
  let n := p.width/16
  let before := packed p h
  let ids := List.range p.slots.length
  let result := attempt p h text
  let proposalOk := result.output.isSome
  guard (proposalOk = (status != "reject"))
  let next := finish p h result.output (fun _ _ => status == "accept")
  let mut locations := ""
  let mut declarations := ""
  if let some staged := result.output then
    let data := physical n before staged.index
    locations := String.intercalate " " (ids.map fun i => address (location p before staged.index i))
    declarations := String.intercalate " " ((TapeRevision.declarations p n data).map toString)
  let bank := packed p next
  let slots := ids.map fun i => if bank.slot i = 65535 then "-" else toString (bank.slot i)
  let spelling := ids.map fun i =>
    let t := ((bank.read i).map Word.token).getD ""
    if t.isEmpty then "-" else t
  let events := result.events.toList.mapIdx fun i e => eventLabel e ++ toString i
  return (next,String.intercalate "|"
    [status,locations,declarations,String.intercalate " " slots,String.intercalate " " spelling,
      String.intercalate " " events])

def main : IO Unit := do
  let blocks := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  for (block,index) in blocks.zipIdx do
    let head :: rest := block.splitOn "\n" | throw (IO.userError "expected count")
    let some count := head.toNat? | throw (IO.userError "bad count")
    let some p := TextRecord.decodePlan (String.intercalate "\n" (rest.drop count)) |
      throw (IO.userError s!"bad plan in block {index}")
    let mut h := (none : Snapshot)
    for (line,j) in (rest.take count).zipIdx do
      let some (post,trace) := observe p h line |
        throw (IO.userError s!"unexpected step {j} in block {index}")
      IO.println trace
      h := post
