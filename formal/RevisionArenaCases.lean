import RevisionArena
import PlanText

/- Read a plan and a sequence of actual full or compact word records.
   Reconstruct omitted outputs from the plan in gate order. -/
open No No.Record No.RecordLimbs No.TapeRevision

private def editsFor (p : Plan) (text : String) : Option Edits := do
  let kind::tokens := text.splitOn " " | failure
  guard (kind = "$values" ∨ kind = "$boundary")
  let n := p.width / 16
  let compact := kind == "$boundary"
  guard (!compact || tokens.all RecordLimbs.shortest)
  let defs := if compact then Boundary.definitions .opening p else []
  let given := (Boundary.mask p.slots defs).zipIdx.filterMap fun (slot,id) =>
    if slot.isNone then some id else none
  guard (tokens.length = given.length)
  let supplied ← tokens.mapM fun t => do
    return Word.mk t (← RecordLimbs.parse n t)
  let values := supplied.map fun w => RecordLimbs.value w.digits
  let full ← if compact then Boundary.reconstruct p values else some values
  let row ← prepare p full
  let generated ← defs.mapM fun d => do
    let x ← row[d.z]?
    return (d.z,Word.mk "" (← digits n x))
  return (given.zip supplied ++ generated).reverse

private def address : Option Source → String
  | some .literal => "l"
  | some (.retained j) => s!"p{j}"
  | some (.replacement j) => s!"s{j}"
  | none => "-"

private def observe (p : Plan) (h : Snapshot) (line : String) : Option (Snapshot × String) := do
  let [status,text] := line.splitOn "|" | failure
  guard (status ∈ ["accept","fail","reject"])
  let n := p.width/16
  let before := packed p h
  let ids := List.range p.slots.length
  let parsed := editsFor p text
  let proposalOk := parsed.any fun xs =>
    recheck p n (history p h) (pending before.read xs)
  guard (proposalOk = (status != "reject"))
  let mut next := h
  let mut locations := ""
  let mut declarations := ""
  if let some xs := parsed then
    let sparse := proposal p h xs
    let data := physical n before sparse
    next := advance p n h xs (fun _ _ => status == "accept")
    if proposalOk then
      locations := String.intercalate " " (ids.map fun i => address (location p before sparse i))
      declarations := String.intercalate " " ((TapeRevision.declarations p n data).map toString)
  let bank := packed p next
  let slots := ids.map fun i => if bank.slot i = 65535 then "-" else toString (bank.slot i)
  let spelling := ids.map fun i =>
    let t := ((bank.read i).map Word.token).getD ""
    if t.isEmpty then "-" else t
  return (next,String.intercalate "|"
    [status,locations,declarations,String.intercalate " " slots,String.intercalate " " spelling])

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
