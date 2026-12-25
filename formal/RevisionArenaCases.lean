import RevisionPublish
import RevisionParsed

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

private def writes (p : Plan) (h : Snapshot) (s : Overlay) : List String :=
  let n := p.width/16
  if (packed p h).slots.isEmpty then ["adopt"] else
    (actualIds p h s).zipWith (fun i e =>
      let src := s.index.slot i * n
      let dst := e.slot * n
      if e.digits.isSome then s!"m{i}:{src}..{src+n}:{dst}..{dst+n}"
      else s!"s{e.slot}") (updates p n h s)

private def observe (p : Plan) (h : Snapshot) (line : String) : Option (Snapshot × String) := do
  let status::bytes := line.splitOn " " | failure
  let raw ← bytes.mapM fun byte => do
    let b ← byte.toNat?
    guard (b < 256)
    return b.toUInt8
  let text ← String.fromUTF8? ⟨raw.toArray⟩
  guard (status ∈ ["accept","fail","reject"])
  let n := p.width/16
  let before := packed p h
  let ids := List.range p.slots.length
  let result := attempt p h text
  let proposalOk := result.output.isSome
  guard (proposalOk = (status != "reject"))
  let verify : Verify := fun _ _ => status == "accept"
  let next := finish p h result.output verify
  let (published,storage) := finishStorage p h result.output verify
  let bank := packed p next
  guard (published == bank.slots && storage.tokens == (store bank).tokens &&
    storage.limbs == (store bank).limbs)
  -- Entering a gate means all the tokens were consumed. A rejected
  -- input can stop during decoding and leave this prefix unspecified.
  let parsed ← if result.events.isEmpty then some [] else parsedIds p h text
  let mut moved := []
  if status == "accept" then
    let changed := fun i => (before.read i).map Word.token != (bank.read i).map Word.token
    guard (parsed == (inputIds p text).filter changed)
    let agree := sameReads p n h next
    guard (result.events.toList.map Event.reused == p.gates.map agree)
    guard (result.events.countP Event.reused == p.gates.countP agree)
  let mut locations := ""
  let mut declarations := ""
  if let some staged := result.output then
    if status == "accept" then moved := writes p h staged
    let data := physical n before staged.index
    locations := String.intercalate " " (ids.map fun i => address (location p before staged.index i))
    declarations := String.intercalate " " ((TapeRevision.declarations p n data).map toString)
  let slots := ids.map fun i => if bank.slot i = 65535 then "-" else toString (bank.slot i)
  let spelling := ids.map fun i =>
    let t := ((bank.read i).map Word.token).getD ""
    if t.isEmpty then "-" else t
  let events := result.events.toList.mapIdx fun i e => eventLabel e ++ toString i
  return (next,String.intercalate "|"
    [status,locations,declarations,String.intercalate " " slots,String.intercalate " " spelling,
      String.intercalate " " events,String.intercalate " " moved,
      String.intercalate " " (parsed.map toString)])

def main : IO Unit := do
  let spaces::rest := (← (← IO.getStdin).readToEnd).trim.splitOn "\n"
    | throw (IO.userError "missing whitespace table")
  unless spaces.trim = String.intercalate " " (RecordText.separators.map toString) do
    throw (IO.userError "different whitespace classifier")
  let blocks := (String.intercalate "\n" rest).splitOn "\n\n"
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
