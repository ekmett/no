import ProbeOpening

/- Test-only producer and consumer for tests/signed_opening.py.
   The caller supplies source and witness files, never a wire map. -/
open No SignedOpening

private def requireSome (msg : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError msg)

private def prepare (dir : String) (d : SignedText.Problem) : IO Unit := do
  let wire ← requireSome "ordered statement exceeds its format" (statement d)
  let original ← IO.FS.readFile s!"{dir}/original.air"
  unless TextRecord.decodePlan original == some d.ring && d.ring != (target d).plan do
    throw (IO.userError "test needs a nonidentity destination permutation")
  IO.FS.writeFile s!"{dir}/ordered.air" wire
  -- Another legal labeling must not be accepted by the ordering policy.
  let other := DestinationOrder.permute d.ring (Relabel.hidden d.ring).reverse
  let alternate := Compare.render other.plan
  unless other.plan != (target d).plan && TextRecord.decodePlan alternate == some other.plan &&
      Relabel.valid d.ring other.plan other.forward other.inverse do
    throw (IO.userError "bad alternative labeling")
  IO.FS.writeFile s!"{dir}/alternate.air" alternate
  for id in ["left","right"] do
    let full ← IO.FS.readFile s!"{dir}/{id}.original"
    let xs ← requireSome "invalid assignment" (TextRecord.decodeValues full.trim)
    let (chosen,ys) ← requireSome "bad transport" (produce d xs)
    unless chosen == wire do throw (IO.userError "witness-dependent statement")
    IO.FS.writeFile s!"{dir}/{id}.ordered" (Compare.words ys ++ "\n")

private def check (dir width source : String) (d : SignedText.Problem) : IO Unit := do
  let original ← IO.FS.readFile s!"{dir}/original.air"
  let wire ← IO.FS.readFile s!"{dir}/ordered.air"
  let alternate ← IO.FS.readFile s!"{dir}/alternate.air"
  let mut answers := #[]
  for (id,other) in [("left","right"),("right","left")] do
    let raw ← IO.FS.readBinFile s!"{dir}/{id}.compact"
    let graph ← IO.FS.readFile s!"{dir}/{id}.graph"
    let wrong ← IO.FS.readFile s!"{dir}/{other}.graph"
    let cert ← IO.FS.readFile s!"{dir}/{id}.claim"
    let (body,out) ← requireSome s!"ordered link {id}" (SignedOpening.link width source wire raw graph)
    unless out == cert.trim do throw (IO.userError s!"wrong signed claim for {id}")
    IO.FS.writeBinFile s!"{dir}/{id}.body" (ByteArray.mk body.toArray)
    let text ← requireSome "invalid UTF-8" (String.fromUTF8? raw)
    let (_,answer) ← requireSome "original link" (SignedText.link width source original text)
    unless ProbeOpening.write d answer == some (wire,raw) do
      throw (IO.userError "emitted compact file differs from Rust")
    answers := answers.push answer
    if (SignedOpening.link width source wire raw wrong).isSome then
      throw (IO.userError "accepted graph with another hidden input")
    for bad in [original,alternate] do
      unless (RecordLimbs.compactBytes bad raw).isSome &&
          (SignedOpening.link width source bad raw graph).isNone do
        throw (IO.userError "wrong labeling control failed")
  let #[a,b] := answers | throw (IO.userError "missing pair")
  unless d.call.shown a == d.call.shown b && d.call.hidden a != d.call.hidden b do
    throw (IO.userError "expected different completions of the same answer")

-- Suspend immediately before the first viable row and resume for
-- one more inspection. Reversing only the private order may change
-- the opening but must preserve the selected public key.
private def paused (dir : String) (d : SignedText.Problem) (p : AnswerSupport.Projection)
    (key : List Int) : IO Unit := do
  let rows ← requireSome "private rows" (AnswerSupport.privateRows
    (AnswerSupport.analysis d.call) (AnswerSupport.display d.call) (SignedText.within d))
  let draws := [p.keys.idxOf key]
  let mut opened := []
  for r in [rows.keyed,AnswerShuffle.reorder rows (fun _ i => rows.size - 1 - i)] do
    let fuel := ((List.range (r.size key)).takeWhile (fun i => (r.inspect key i).isNone)).length
    let .waiting u i [] := AnswerShuffle.first p r fuel (AnswerShuffle.start p.size) draws
      | throw (IO.userError "lost reservation")
    let .done (some row) := AnswerShuffle.advance r u.key i 1
      | throw (IO.userError "failed to resume at the saved private row")
    let .found k witness := AnswerShuffle.first p r (fuel+1) (AnswerShuffle.start p.size) draws
      | throw (IO.userError "direct private scan failed")
    let (_,raw) ← requireSome "no opening for resumed hit" (ProbeOpening.write d row.toArray)
    unless k == key && u.key == key && witness == row do
      throw (IO.userError "resumption changed the key or the witness")
    opened := raw :: opened
  let left ← IO.FS.readBinFile s!"{dir}/left.compact"
  let right ← IO.FS.readBinFile s!"{dir}/right.compact"
  unless opened.contains left && opened.contains right do
    throw (IO.userError "private scheduling lost a checked opening")

-- Reversing a two-row group changes the opened record at one public
-- rank. A failed checker retains that row. A failed width test advances
-- to the next candidate and spends no additional public choice.
private def grouped (dir : String) (d : SignedText.Problem) (rows : List (List Int))
    (key : List Int) (narrow : Option SignedText.Problem := none) : IO Unit := do
  let t := AnswerSupport.tabulate d.call rows
  let rank := t.keys.idxOf key
  let original := rows.filter fun row => (d.call.shown row.toArray).toList == key
  let start := DrawCursor.start t.keys.size [rank]
  let mut opened := []
  let mut pauses := 0
  for rev in [false,true] do
    let order := fun k i => if rev then (t.group k).size-1-i else i
    let make := fun src fail => DrawCursor.Grouped.plan t (SignedText.within src) order
      (fun _ _ => fail)
    let failed := DrawCursor.next (make d true) start 1
    let .error held := failed.status | throw (IO.userError "missing checker fault")
    let done := DrawCursor.next (make d false) failed.state 1
    let .found c := done.status | throw (IO.userError "retry failed")
    let (k,row) ← requireSome "no original row" (DrawCursor.Grouped.recover t order c)
    -- Reversing an invalid natural offset could otherwise alias zero.
    if (DrawCursor.Grouped.recover t order {c with row := original.length}).isSome then
      throw (IO.userError "accepted an exhausted cursor")
    let expected := if rev then original.reverse else original
    unless c == held && k == key && done.state.slots.isEmpty && expected.head? == some row do
      throw (IO.userError "wrong private retry")
    let (_,raw) ← requireSome "missing grouped opening" (ProbeOpening.write d row.toArray)
    let text ← requireSome "invalid grouped record" (String.fromUTF8? raw)
    let full ← requireSome "bad compact inputs" (Boundary.record d.ring text)
    let actual ← requireSome "unreadable input coordinates" (SignedText.recover d full)
    unless ProbeOpening.locate d.call t order actual == c do
      throw (IO.userError "opening did not identify the original cursor")
    opened := raw :: opened
    if let some small := narrow then
      let p := make small false
      let first := DrawCursor.next p start 1
      if first.status == .pause then pauses := pauses+1
      let .found atRow := (DrawCursor.resume p 1 first).status
        | throw (IO.userError "narrowed cursor lost the fitting row")
      let exact ← requireSome "missing narrowed witness" (DrawCursor.Grouped.recover t order atRow)
      unless exact == (key,[4,124]) && ProbeOpening.locate small.call t order exact.2.toArray == atRow do
        throw (IO.userError "wrong width-limited position")
  let left ← IO.FS.readBinFile s!"{dir}/left.compact"
  let right ← IO.FS.readBinFile s!"{dir}/right.compact"
  unless left != right && opened.contains left && opened.contains right &&
      pauses == (if narrow.isSome then 1 else 0) do
    throw (IO.userError "grouped cursor changed the opening or width charge")

private def late (dir : String) : IO Unit := do
  let source ← IO.FS.readFile s!"{dir}/source.no"
  let d ← requireSome "bad late source" (SignedText.problem "8" source)
  let rows ← requireSome "no late groups" (LateChoice.rows d.call.query)
  unless (AnswerSupport.computed d.call).isNone do throw (IO.userError "expected late rows")
  grouped dir d rows [0,0,1]

-- The shifted square has two witnesses at 16 bits. At 8 bits the
-- larger input no longer fits. The displayed answer keeps its rank.
private def square (dir source : String) (wide : SignedText.Problem) : IO Unit := do
  let narrow ← requireSome "bad narrow square" (SignedText.problem "8" source)
  let rows ← requireSome "square census" (AnswerSupport.computed wide.call)
  let p ← requireSome "wide square" (AnswerSupport.support wide.call (SignedText.within wide))
  let q ← requireSome "narrow square" (AnswerSupport.support narrow.call (SignedText.within narrow))
  let key := [4]
  let rank := p.keys.idxOf key
  paused dir wide p key
  grouped dir wide rows key (some narrow)
  let both := OpeningRanks.eligible wide rows key
  let one := OpeningRanks.eligible narrow rows key
  unless p.key? rank == some key && q.key? rank == some key && p.accepts key && q.accepts key &&
      both.length == 2 && one == [[4,124]] do
    throw (IO.userError "width changed the rank or admitted the wrong completions")
  for (id,h) in [("left",124),("right",128)] do
    let text ← IO.FS.readFile s!"{dir}/{id}.compact"
    let data ← requireSome "bad compact fields" (OpeningRanks.read text)
    unless both.filter (fun row => OpeningRanks.payload wide row.toArray == some data) == [[4,h]] do
      throw (IO.userError "opening did not identify its unique preimage")

-- All shown answers fit at 8 bits. Two of them require a square
-- outside the signed range before subtraction. The raw rank of -1
-- stays fixed, its position among surviving answers changes.
private def shifted (source : String) : IO Unit := do
  let project (width : String) := do
    let d ← requireSome "bad shift source" (SignedText.problem width source)
    requireSome "bad shift support" (AnswerSupport.support d.call (SignedText.within d))
  let p ← project "8"
  let q ← project "16"
  let shown := OpeningRanks.answers p
  let some draw := AnswerShuffle.sample p (List.range p.size).reverse
    | throw (IO.userError "bad draw")
  unless p.keys == q.keys && OpeningRanks.answers q == [[-49],[-24],[-1],[20],[39]] &&
      shown == [[-1],[20],[39]] && draw != shown &&
      draw.mergeSort (fun x y => decide (x ≤ y)) == shown do
    throw (IO.userError "confused candidate, display or traversal order")

def main (args : List String) : IO Unit := do
  let [mode,root] := args | throw (IO.userError "missing test directory")
  for name in (← IO.FS.readFile s!"{root}/cases").trim.splitOn "\n" do
    let dir := s!"{root}/{name}"
    let source ← IO.FS.readFile s!"{dir}/source.no"
    let width := (← IO.FS.readFile s!"{dir}/width").trim
    let d ← requireSome "bad source" (SignedText.problem width source)
    match mode with
    | "prepare" => prepare dir d
    | "check" =>
      check dir width source d
      if name == "square" then square dir source d
    | _ => throw (IO.userError "unknown test mode")
  if mode == "check" then
    shifted (← IO.FS.readFile s!"{root}/shift.no")
    late s!"{root}/late"
