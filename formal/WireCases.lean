import WireBlocks

/- The Rust test supplies the actual field, ordered roots, outside point,
   emitted message and observations. Evaluate the public requests on their
   integer lifts in Rat. Compare by cross-multiplication modulo q, checking
   each denominator is nonzero there. This test neither chooses the field
   nor authenticates an answer. -/
open No No.WireOpening

private def numbers (s : String) := (s.trim.splitOn " ").mapM String.toNat?

private def octets (s : String) : Option Encoding.Bytes := do
  let xs ← numbers s
  guard (xs.all (· < 256))
  return xs.map UInt8.ofNat

private def compareValues (q : Nat) (expected : List Rat) (actual : List Nat) : Option Unit := do
  guard (actual.length = expected.length)
  for (a,b) in expected.zip actual do
    guard (b < q ∧ a.den % q ≠ 0 ∧ (a.num % (q : Int)).toNat = b * a.den % q)

private def agree (q : Nat) (expected : List Rat) (line : String) : Option Unit := do
  compareValues q expected (← numbers line)

private def triples : List Nat → Option (List (Nat × Nat × Nat × Nat))
  | [] => some []
  | i::x::y::z::xs => ((i,x,y,z)::·) <$> triples xs
  | _ => none

private def domain (q n used : Nat) (roots : List Nat) : Option Unit := do
  guard (n = max 2 used.nextPowerOfTwo ∧ roots.length = n ∧ roots.Nodup ∧ n < q)
  guard (roots.all fun r => r < q && r^n % q == 1)

private def resident (m : ResidualSweep.Mode) (p : Record.Plan) (header bytes : Encoding.Bytes)
    (full compact : List Nat) (q : Nat) (observed : String) : Option Unit := do
  let grid :: rows :: offsets :: cells :: queries := observed.splitOn "|" | failure
  let n :: roots ← numbers grid | failure
  let cast := fun x : Nat => (x : Rat)
  let prepare := PreparedProjection.prepare m p (header.take 32) (header.drop 32) (· == bytes) cast
  let fromFull ← prepare (.full full)
  let stored ← prepare (.compact compact)
  let fields := fun (r : Air.Row Nat) => [r.x,r.y,r.z,r.add,r.mul]
  guard (fromFull.rows.flatMap fields = stored.rows.flatMap fields ∧
    fromFull.projected = stored.projected)
  guard ((← numbers rows) = stored.rows.length :: stored.rows.flatMap fields)
  let ids := PreparedProjection.ids m p
  let pin := collect (p.width / 16) (header.take 32) (header.drop 32) (· == bytes)
  let observe := fun (log : List (List Rat)) (r : Air.Row Rat) => [r.x,r.y,r.z,r.add,r.mul]::log
  let (visits,seen) ← ForwardSweep.checkedFold m p (ExactAllocation.allocate p)
    (FieldAllocation.allocate p) compact cast observe [] pin
  guard (visits.mergeSort = ids ∧ seen = stored.read.foldl observe [])
  guard ((← numbers offsets) = ids.length :: ids.map (WireStream.offset p))
  let count :: observedValues ← numbers cells | failure
  guard (count = ids.length + 2)
  compareValues q stored.projected observedValues
  domain q n stored.rows.length roots
  let active := (roots.take stored.rows.length).map cast
  guard (queries.length ≥ 2)
  for query in queries do
    let z :: values ← numbers query | failure
    guard (z < q ∧ z^n % q ≠ 1)
    let result ← ForwardSweep.evaluate stored.read n (cast z) active
    compareValues q (Extraction.slots.map result) values

private def checkCase (lines : List String) : Option Unit := do
  let field :: input :: metadata :: message :: bias :: reply :: claimsLine ::
      x :: y :: z :: colors :: wordsLine :: report :: scratch :: packed :: expanded :: residual :: src := lines | failure
  let "observed" :: counts := report.splitOn " " | failure
  let sent :: hashed :: total :: exactLoads :: touched :: misses ← counts.mapM String.toNat? | failure
  let "exact" :: locations := scratch.splitOn " " | failure
  let bound :: ids ← locations.mapM String.toNat? | failure
  let exactSlots := SlotSweep.Colors.mk bound ids.toArray
  let "slots"::sizes := colors.splitOn " " | failure
  let peak :: slots ← sizes.mapM String.toNat? | failure
  let c := SlotSweep.Colors.mk peak slots.toArray
  let "words"::tokens := wordsLine.splitOn " " | failure
  let visits ← triples (← tokens.mapM String.toNat?)
  let source := String.intercalate "\n" src
  let p ← TextRecord.decodePlan source
  guard (SlotSweep.check p c && ExactSweep.validate p exactSlots)
  let "$boundary" :: wordsIn := input.splitOn " " | failure
  let compact ← wordsIn.mapM String.toNat?
  guard (compact.length = sent ∧ (WireReads.wires p) = visits.map Prod.fst)
  guard (((ExactSweep.events p).flatMap WireReads.operands).length = exactLoads)
  let full ← Boundary.record p input
  guard (Record.check p full)
  let words ← Record.prepare p full
  let header ← octets metadata
  let bytes ← octets message
  guard (header.length = 64)
  let emitted ← RecordLimbs.compactBytes source input.toUTF8
  guard (bytes = Encoding.message (p.width / 16) (header.take 32) (header.drop 32) [] ++ emitted)
  guard (bytes = Encoding.message (p.width / 16) (header.take 32) (header.drop 32) words)

  guard (words.length = hashed ∧ bytes.length = total)
  let seen := WireReads.addresses p
  guard (seen.length = touched ∧ seen.Nodup)
  let raw := bytes.toArray
  let [indices,payload] := packed.splitOn "|" | failure
  let "packed" :: tags := indices.splitOn " " | failure
  let "bytes" :: transmitted := payload.splitOn " " | failure
  let stored := WireBlocks.pack p bytes
  guard ((← tags.mapM String.toNat?) = stored.slots)
  guard ((← transmitted.mapM String.toNat?) = stored.data.map UInt8.toNat)
  let sampled := WireReads.sample p (stored.read p)
  guard (stored.data.length = touched ∧ sampled.flatten.length = touched)
  guard (sampled = WireReads.sample p fun i => raw[i]?.getD 0)

  let q :: n :: point :: roots ← numbers field | failure
  let used := (Residual.active (Boundary.residuals p)).length
  domain q n used roots
  guard (point < q ∧ point^n % q ≠ 1)
  resident .expanded p header bytes full compact q expanded
  resident .residual p header bytes full compact q residual

  let cast := fun x : Nat => (x : Rat)
  let rs := (roots.take used).map cast
  let u := cast point
  -- Replay the actual pinned verifier schedule on the same compact
  -- input, using equality with the observed preimage as a test pin.
  let pin := collect (p.width / 16) (header.take 32) (header.drop 32) (· == bytes)
  let (log,result) ← ForwardSweep.openings .residual p exactSlots c compact cast pin n u rs
  guard (log.reverse = misses)
  agree q (Extraction.slots.map result) claimsLine
  let [a,b,d,add,mul] ← Extraction.slots.mapM (WireStream.run p c cast n rs u) | failure
  let outputs : Extraction.Slot → WireStream.Output Rat := fun
    | .x => a | .y => b | .z => d | .add => add | .mul => mul
  let replyValues := WireReads.assemble p cast (stored.read p) outputs
  guard (Extraction.slots.map replyValues = Extraction.slots.map result)
  let data := [Extraction.Slot.x, .y, .z]
  for (j,line) in data.zip [x,y,z] do
    let out := outputs j
    let stream := out.reversed.reverse
    guard (stream.map Prod.fst = visits.map Prod.fst)
    guard ((stream.map Prod.fst).Nodup)
    let observed := visits.map fun (_,a,b,c) =>
      match j with | .x => a | .y => b | _ => c
    compareValues q (stream.map Prod.snd) observed
    let dense := query cast p n rs u j
    guard (out.state.bias = dense.bias ∧ out.state.data = Array.replicate c.peak 0)
    guard (coefficients cast p (WireStream.form out) = coefficients cast p dense)
    let cs := request cast p n rs u j
    guard (cs.length = bytes.length)
    guard (WireStream.respond cast p bytes out.reversed = linear cast cs bytes)
    guard (WireReads.component p cast sampled out = linear cast cs bytes)
    agree q cs line
  let a := direct cast p n rs u bytes
  agree q (data.map a.get) reply
  agree q (Extraction.slots.map fun j => (query cast p n rs u j).bias) bias
  agree q (Extraction.slots.map (claims cast p n rs u a)) claimsLine

def main : IO Unit := do
  let cases := (← (← IO.getStdin).readToEnd).trim.splitOn "\n\n"
  for (item,i) in cases.zipIdx do
    unless (checkCase (item.splitOn "\n")).isSome do
      throw (IO.userError s!"wire opening mismatch in case {i}")
  IO.println s!"Checked {3 * cases.length} byte replies and both prepared layouts for {cases.length} records"
