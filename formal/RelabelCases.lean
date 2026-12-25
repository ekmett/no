import DestinationOrder
import DestinationPeak
import SparseRelabel

/- Cross-check the experimental Rust producer against the total order
   construction. The ordinary signed linker still sees its own plan. -/
open No No.Record

private def numbers (s : String) := (s.splitOn " ").mapM String.toNat?

private def allocation (colors witness : String) : Option (SlotSweep.Colors × Option SlotPeak.Witness) := do
  let peak :: slots ← numbers colors | failure
  let c := SlotSweep.Colors.mk peak slots.toArray
  if witness == "none" then return (c,none)
  let gate :: ids ← numbers witness | failure
  return (c,some ⟨gate,ids⟩)

private def verify (d : SignedText.Problem) (plan rewritten maps payload : String) :
    Option (List Nat) := do
  let p ← TextRecord.decodePlan plan
  let q ← TextRecord.decodePlan rewritten
  guard (p = d.ring)
  let [f,g,slots,peak,next,bound,oldAll,newAll,oldRest,newRest] :=
    maps.trim.splitOn "\n" | failure
  let t := DestinationOrder.order p
  guard (q = t.plan ∧ numbers f = some t.forward.toList ∧ numbers g = some t.inverse.toList)
  guard (Relabel.valid p q t.forward t.inverse && Relabel.valid q p t.inverse t.forward)
  -- The model stores fresh addresses newest first. Rust appends them.
  let log (m : ResidualSweep.Mode) (plan : Plan) :=
    String.intercalate " " ("misses" :: (ForwardSweep.missOrder m plan).reverse.map toString)
  guard (oldAll = log .expanded p ∧ newAll = log .expanded q ∧
    oldRest = log .residual p ∧ newRest = log .residual q)
  let (before,saved) ← allocation slots peak
  let (after,w) ← allocation next bound
  let allocated (r : Plan) (c : SlotSweep.Colors) :=
    let actual := ExactAllocation.allocate r
    c.peak == actual.peak && c.slots == actual.slots
  guard (allocated p before && allocated q after && after.peak ≤ before.peak)
  guard (ExactPeak.optimal p before saved && DestinationPeak.best q after w)
  let tokens ← Boundary.compactFields payload
  let data ← tokens.mapM TextRecord.number
  let xs ← ExactSweep.replayExact p before data
  let ys ← ExactSweep.replayExact q after data
  guard (DestinationOrder.restoreCells p t.forward ys = xs)
  guard (RecordLimbs.compactBytes plan payload.toUTF8 = some (Encoding.cells (p.width/16) xs))
  guard (RecordLimbs.compactBytes rewritten payload.toUTF8 = some (Encoding.cells (q.width/16) ys))
  let full := DestinationOrder.unorder p t.forward ys
  guard (prepare p full = some xs ∧ check p full)
  let answer ← SignedText.recover d full
  guard (SignedText.build d answer = some full)
  return full

private def buffer (p : Plan) (text : String) := do
  let tokens ← Boundary.compactFields text
  let data ← tokens.mapM TextRecord.number
  let xs ← ExactSweep.replayExact p (ExactAllocation.allocate p) data
  return Boundary.tapeInputs p data xs

private def edited (plan candidate old new mixed modulus : String) : Bool := Id.run do
  let some p := TextRecord.decodePlan plan | return false
  let some q := TextRecord.decodePlan candidate | return false
  let t := DestinationOrder.permute p (Relabel.hidden p).reverse
  if q != t.plan || !Relabel.valid p q t.forward t.inverse then return false
  let some (.succ n) := modulus.trim.toNat? | return false
  let check := fun r => do
    let prev ← buffer r old
    let now ← buffer r new
    SparseSweep.replay r (FieldAllocation.allocate r) (Fin.ofNat (n+1)) prev now .x
  let some a := check p | return false
  let some b := check q | return false
  if (buffer p mixed).isSome || (buffer q mixed).isSome then return false
  let note := fun z : SparseSweep.Note (Fin (n+1)) => (z.1,z.2.x,z.2.y,z.2.bias)
  return !a.notes.isEmpty && a.spent == b.spent && a.writes == b.writes &&
    a.notes.map note == b.notes.map note

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing experiment directory")
  let part := fun name : String => IO.FS.readFile s!"{dir}/edit.{name}"
  unless edited (← part "air") (← part "candidate") (← part "old") (← part "new")
      (← part "mixed") (← part "field") do
    throw (IO.userError "invalid sparse edit or renamed corrections")
  let names := (← IO.FS.readFile s!"{dir}/names.txt").trim.splitOn "\n"
  for name in names do
    let read := fun ext => IO.FS.readFile s!"{dir}/{name}.{ext}"
    let some d := SignedText.problem (← read "bits").trim (← read "no") |
      throw (IO.userError s!"bad source {name}")
    let some original := verify d (← read "air") (← read "candidate")
        (← read "map") (← read "boundary") |
      throw (IO.userError s!"invalid destination order, peak or source record for {name}")
    IO.FS.writeFile s!"{dir}/{name}.restored" (Compare.words original ++ "\n")
  IO.println s!"Checked {names.length} source links, inverse maps and minimum exact schedules"
