import RevisionPrefix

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
  | .generated _ _ => "g"
  | .same => "s"
  | .checked => "c"
  | .failed => "x"
  | .overflow => "o"

private def writes (p : Plan) (m : Memory) (s : Overlay) : List String :=
  let n := p.width/16
  if m.1.isEmpty then ["adopt"] else
    (writesTo p s).zipWith (fun i e =>
      let src := s.index.slot i * n
      let dst := e.slot * n
      if e.digits.isSome then s!"m{i}:{src}..{src+n}:{dst}..{dst+n}"
      else s!"s{e.slot}") (updates p n m s)

-- Record the actual slot immediately after each supplied write.
-- Each supplied ID occurs once, so an unchanged input has no new slot
-- and cannot head the spelling queue.
private structure ProposalTrace where
  proposal : Overlay
  events : List String

private def observeWord (m : Memory) (count : Nat) (e : Nat × Word)
    (old : Option Word) (t : ProposalTrace) :=
  let after := Overlay.offer count e old t.proposal
  let i := e.1
  let slot := after.index.slot i
  let events :=
    if slot != 65535 then s!"a{i}:{slot}" :: t.events
    else if after.deferred.head?.map Prod.fst == some i then s!"d{i}:{m.slot i}" :: t.events
    else t.events
  ProposalTrace.mk after events

private def observed (m : Memory) (p : Plan) (text : String) :=
  m.scan p text (observeWord m p.slots.length) ⟨(m.base (p.width/16)).initial p [],[]⟩

private theorem observed_eq (m p text) :
    Memory.intake m p text = (observed m p text).map ProposalTrace.proposal := by
  simp only [Memory.intake,observed,Memory.scan]
  split
  · rfl
  · exact Intake.read_map (Overlay.offer p.slots.length) ProposalTrace.proposal
      (observeWord m p.slots.length) (m.read (p.width/16)) (fun _ _ => rfl) _ _ _ _
      ⟨(m.base (p.width/16)).initial p [],[]⟩

private def observe (p : Plan) (h : Snapshot) (m : Memory) (line : String) :
    Option (Snapshot × Memory × String) := do
  let status::bytes := line.splitOn " " | failure
  let raw ← bytes.mapM fun byte => do
    let b ← byte.toNat?
    guard (b < 256)
    return b.toUInt8
  let text ← String.fromUTF8? ⟨raw.toArray⟩
  guard (status ∈ ["accept","fail","reject"])
  let n := p.width/16
  let before := m.read n
  let ids := List.range p.slots.length
  let log := observed m p text
  let input := log.map ProposalTrace.proposal
  let result := input.traverse m p text
  let proposalOk := result.output.isSome
  guard (proposalOk = (status != "reject"))
  let verify : Verify := fun _ _ => status == "accept"
  -- Independently decode the full assignment and recheck its gates.
  -- Only the oracle sees the logical snapshot.
  let reference := editsFor p text
  let expected := reference.any fun xs =>
    check p (full p n (contents (fun i => xs.lookup i)))
  guard (proposalOk == expected)
  let next := TapeRevision.step p n h reference verify
  let post := finishStorage p m result.output verify
  let bank := packed p next
  guard (post.1 == bank.slots && post.2.tokens == (store bank).tokens &&
    post.2.limbs == (store bank).limbs)
  let record := m.recorded p text
  guard (record.reason == input.reason)
  let parsed := record.parsed before
  let attempts := match input.reason with
    | .invalid i => parsed.map toString ++ [s!"!{i}"]
    | _ => parsed.map toString
  let mut moved := []
  if status == "accept" then
    let changed := fun i => (before i).map Word.token != (post.read n i).map Word.token
    guard (parsed == (inputIds p text).filter changed)
    let agree := sameReads p n h next
    guard (result.events.toList.map Event.reused == p.gates.map agree)
    guard (result.events.countP Event.reused == p.gates.countP agree)
  let mut locations := ""
  let mut declarations := ""
  let mut emitted := ""
  if let some staged := result.output then
    if status == "accept" then moved := writes p m staged
    let fresh := image staged.index
    let data := m.staged fresh n
    locations := String.intercalate " " (ids.map fun i => address (sourceAt p m.slot fresh.slot i))
    declarations := String.intercalate " " ((TapeRevision.declarations p n data).map toString)
    emitted := String.intercalate " " ((body p n data).map toString)
  let slots := ids.map fun i => if post.slot i = 65535 then "-" else toString (post.slot i)
  let spelling := ids.map fun i =>
    let t := ((post.read n i).map Word.token).getD ""
    if t.isEmpty then "-" else t
  let events := result.events.toList.mapIdx fun i e => eventLabel e ++ toString i
  let generated := result.events.toList.filterMap fun event =>
    match event with
    | .generated i slot => some s!"g{i}:{slot}"
    | _ => none
  return (next,post,String.intercalate "|"
    [status,locations,declarations,String.intercalate " " slots,String.intercalate " " spelling,
      String.intercalate " " events,String.intercalate " " moved,
      String.intercalate " " attempts,emitted,
      String.intercalate " " (log.state.events.reverse ++ generated)])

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
    let mut m := image (packed p none)
    for (line,j) in (rest.take count).zipIdx do
      let some (post,after,trace) := observe p h m line |
        throw (IO.userError s!"unexpected step {j} in block {index}")
      IO.println trace
      h := post
      m := after
