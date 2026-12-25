import WireStream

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

private def checkCase (lines : List String) : Option Unit := do
  let field :: input :: metadata :: message :: bias :: reply :: claimsLine ::
      x :: y :: z :: colors :: wordsLine :: src := lines | failure
  let "slots"::sizes := colors.splitOn " " | failure
  let peak :: slots ← sizes.mapM String.toNat? | failure
  let c := SlotSweep.Colors.mk peak slots.toArray
  let "words"::tokens := wordsLine.splitOn " " | failure
  let visits ← triples (← tokens.mapM String.toNat?)
  let p ← TextRecord.decodePlan (String.intercalate "\n" src)
  guard (SlotSweep.check p c)
  let full ← Boundary.record p input
  guard (Record.check p full)
  let words ← Record.prepare p full
  let header ← octets metadata
  let bytes ← octets message
  guard (header.length = 64)
  guard (bytes = Encoding.message (p.width / 16) (header.take 32) (header.drop 32) words)

  let q :: n :: point :: roots ← numbers field | failure
  let used := (Residual.active (Boundary.residuals p)).length
  guard (n = max 2 used.nextPowerOfTwo ∧ roots.length = n ∧ roots.Nodup)
  guard (n < q ∧ point < q ∧ point^n % q ≠ 1)
  guard (roots.all fun r => r < q && r^n % q == 1)

  let cast := fun x : Nat => (x : Rat)
  let rs := (roots.take used).map cast
  let u := cast point
  let data := [Extraction.Slot.x, .y, .z]
  for (j,line) in data.zip [x,y,z] do
    let out ← WireStream.run p c cast n rs u j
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
  IO.println s!"Checked {3 * cases.length} byte requests and replies for {cases.length} residual proofs"
