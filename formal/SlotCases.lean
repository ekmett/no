import ExactSweep
import PlanText

/- Cross-check the field allocator's actual first reads and colors. The
   sweep tests use arbitrary weights and wire values. The storage theorem
   is independent of the validity of either endpoint as a record. -/
open No No.SlotSweep No.ResidualSweep

private def exercise (p : Record.Plan) (c : Colors) (first : Array Nat) : Bool := Id.run do
  let gates := p.gates.zipIdx.filter (fun (g,_) => (Wiring.layout g).isSome)
  let u := fun i : Nat => (i+2 : Rat)
  let v := fun i : Nat => (i*i+1 : Rat)
  for j in Extraction.slots do
    let es := timeline p.slots.toArray j p.gates ∅ []
    if es.length != gates.length then return false
    for (e,(g,k)) in es.zip gates do
      for i in g.reads do
        if (access e).close i != (first[i]? == some k) then return false
    let seeds := ((es.filterMap Event.seed).zipIdx.map fun (_,i) => (i % 7 : Nat) + 1)
    let some ts := attach es (seeds.map fun i => (i : Rat)) | return false
    for pass in [Pass.ordinary u, Pass.delta u v] do
      let actual := physical c pass p.slots.length ts
      if actual.bias != (logical pass p.slots.length ts).bias then return false
      if actual.data != Array.replicate c.peak 0 then return false
  return true

private def exactCase (mode : String) (p : Record.Plan) (c : Colors)
    (input words : String) : Bool := Id.run do
  if !ExactSweep.validate p c then return mode == "reuse"
  let "$boundary" :: tokens := input.splitOn " " | return false
  let some data := tokens.mapM String.toNat? | return false
  let reference := do
    let full ← Boundary.reconstruct p data
    guard (Record.check p full)
    Record.prepare p full
  let live := ExactSweep.replayExact p c data
  if live != reference then return false
  let some xs := live | return mode == "invalid"
  for n in [0,1,xs.length / 2,xs.length,xs.length + 1] do
    if ExactSweep.visit p c data n != some (xs.take n) then return false
  let [emitted, tape] := words.splitOn "|" | return false
  let some buffer := TextRecord.decodeValues tape | return false
  if buffer != Boundary.tapeInputs p data xs then return false
  let some seed := Boundary.tapeSeed p buffer | return false
  let slots := Boundary.mask p.slots (Boundary.definitions .affine p)
  if Record.fill slots (Boundary.inputs .affine p xs) != some seed then return false
  return mode == "exact" && TextRecord.decodeValues emitted == some xs

def main : IO Unit := do
  let cases := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  for (item,n) in cases.zipIdx do
    let header :: inputs :: rest := item.splitOn "\n" | throw (IO.userError "missing schedule")
    let verdict :: bound :: wires := header.splitOn " " | throw (IO.userError "missing peak")
    let some slots := wires.mapM String.toNat? | throw (IO.userError "bad slots")
    let some peak := bound.toNat? | throw (IO.userError "bad peak")
    let c := Colors.mk peak slots.toArray
    let field := verdict == "accept" || verdict == "reject"
    let body := if field then rest else rest.drop 1
    let some p := TextRecord.decodePlan (String.intercalate "\n" body) |
      throw (IO.userError s!"bad plan in case {n}")
    if field then
      let some first := (inputs.splitOn " ").mapM String.toNat? | throw (IO.userError "bad first uses")
      let ok := SlotSweep.check p c
      unless verdict == (if ok then "accept" else "reject") do
        throw (IO.userError s!"unexpected schedule verdict in case {n}")
      if ok && !exercise p c first.toArray then
        throw (IO.userError s!"physical sweep mismatch in case {n}")
    else
      let words :: _ := rest | throw (IO.userError "missing output words")
      unless exactCase verdict p c inputs words do
        throw (IO.userError s!"integer replay mismatch in case {n}")
  IO.println s!"Checked {cases.length} field and integer schedules and mutations"
