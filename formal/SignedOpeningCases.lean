import SignedOpening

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

def main (args : List String) : IO Unit := do
  let [mode,root] := args | throw (IO.userError "missing test directory")
  for name in (← IO.FS.readFile s!"{root}/cases").trim.splitOn "\n" do
    let dir := s!"{root}/{name}"
    let source ← IO.FS.readFile s!"{dir}/source.no"
    let width := (← IO.FS.readFile s!"{dir}/width").trim
    let d ← requireSome "bad source" (SignedText.problem width source)
    match mode with
    | "prepare" => prepare dir d
    | "check" => check dir width source d
    | _ => throw (IO.userError "unknown test mode")
