import CombinedPacketBytes
import PayloadBits
import SupportOpening
import CompareWidths
import CompareText
import PublicMatrix
import RuntimeHash

/- Internal Rust parity fixture for the small disclosed triangle.
   The trace table digest is public input. The pin, field, point and
   challenges are recomputed here. No hidden opening is authenticated. -/
open No No.PrimeField No.Encoding No.RetainedRecord
open No.WireSumcheck (Vector evaluate combine vector)

private def natural (s : String) : Option Nat := do
  guard (s.length ≤ 77)
  let n ← s.toNat?
  guard (toString n = s)
  return n

private def number (label line : String) : Option Nat := do
  let [tag,value] := line.splitOn " " | failure
  guard (label = tag)
  natural value

private def bytes (label line : String) (size : Nat) : Option Bytes := do
  let [tag,value] := line.splitOn " " | failure
  guard (label = tag ∧ value.length = 2*size)
  let chars := value.toList ++ List.replicate 63 '0'
  let blocks ← (List.range ((size+31)/32)).mapM fun i =>
    NativeFri.parseDigest (String.mk ((chars.drop (64*i)).take 64))
  return blocks.flatten.take size

private def fields (p : Modulus) (label line : String) (count : Nat) :
    Option (List (Residue p)) := do
  let tag :: parts := line.splitOn " " | failure
  guard (label = tag ∧ parts.length = count)
  parts.mapM fun s => do
    let n ← natural s
    guard (n < p.q)
    return (encoding p).cast n

private def triangle := Lowering.compile (Triangle.program 256)
private def ring := Compare.compile triangle
private def profile := CompareWidths.profile triangle

-- Rebuild each public byte weight in declaration order. Each reserve
-- coin occupies one field cell, followed by zero-weight lanes and padding.
private def requests (p : Modulus) (n : Nat) (roots : List (Residue p)) (u : Residue p) :
    WireSumcheck.Requests (Residue p) :=
  let active := (Residual.active (AffinePartition.residuals ring profile.allow)).length
  let column := RetainedOpening.request ring profile.allow profile.bytes
    (encoding p).cast n (roots.take active) u
  let rw := ((roots.drop active).take 2).map (Wiring.weight n u)
  let m := (widths ring profile).sum
  let entries := (column .x).zip ((column .y).zip (column .z))
  fun x y =>
    let row := entries.map fun (a,b,c) =>
      a + x*b + y*c
    PayloadBits.lift m (SupportOpening.draws (.retained ring profile) 2)
      (vector (row ++ rw ++ rw.map (x * ·) ++ rw.map (y * ·)))

private def matrix (p : Modulus) (body : Bytes) (m count : Nat) : Vector (Residue p) :=
  let coins := (List.range count).map fun j =>
    (encoding p).cast (decode ((body.drop (m+64*j)).take 64))
  PayloadBits.encode (encoding p).cast (body.take m) count (vector coins)

private def hashes : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩

private def utf8 (s : String) := s.toUTF8.data.toList

-- The exact exported plan interleaves declarations and gates. Its
-- compiled ring, in contrast, uses the canonical slots-first spelling.
private def source :=
  "NO-NAT-1 256\nv\nv\nk 25\nk 1\nk 24\nle 3 0\nle 0 4\nle 3 1\nle 1 4\nlt 0 1\n" ++
  "v\nmul 2 2 5\nv\nmul 0 0 6\nv\nmul 1 1 7\nv\nadd 6 7 8\neq 8 5\n"

private def pinOf (h : Nat) (nonce : UInt8) (data : Bytes) : Bytes :=
  let ids := idsFor ring profile.allow
  let keep := Boundary.collectGates .affine ring.slots.toArray
    (fun _ d => some (!(d.any fun a => profile.allow a.z))) ring.gates ∅
  let gates := keep.zipIdx.filterMap fun (live,i) => if live then some i else none
  let header := utf8 "No/audit/retained-support/v1" ++ hashes.b3 (utf8 source) 32 ++
    hashes.b3 (utf8 (Compare.render ring)) 32 ++ List.replicate 32 nonce ++
    little 4 h ++ little 4 (PublicMatrix.span ring h) ++ little 4 ids.length ++
    ids.flatMap (fun i => little 4 i ++ little 4 (profile.bytes i)) ++
    little 4 gates.length ++ gates.flatMap (little 4)
  hashes.b3 (header ++ data) 32

private def selectFirst (pin : Bytes) :
    Option {s : NativeProjection.Selection // NativeProjection.First hashes pin s} :=
  match hit : NativeProjection.select hashes pin with
  | none => none
  | some s => some ⟨s, NativeProjection.first hit⟩

-- Append one zero before each initial draw, then one complete
-- quartic coefficient chunk before each round draw. Neither sampler
-- output nor the terminal evaluation is fed back into the transcript.
private def draws (p : Modulus) (start : Bytes) (chunks : List Bytes) :
    Option (Bytes × List (Residue p)) := do
  let mut state := start
  let mut values := #[]
  for chunk in chunks do
    state := state ++ chunk
    values := values.push (← (NativeFri.challenge hashes 256 p state).toOption)
  return (state,values.toList)

private def checkCase (s : String) (nonce : UInt8) (changeTable : Bool) : Option Unit := do
  let [modulus,base,bits,coins,body,pinRow,tableRow,ab,reply,target,point,nRow,
    weights,rRow,scale,zRow,proof,badRow,badproof] := s.trim.splitOn "\n" | failure
  guard (TextRecord.decodePlan source = some triangle)
  let m := (widths ring profile).sum
  let h := 2
  let count := SupportOpening.draws (.retained ring profile) h
  let d := PayloadBits.depth m count
  guard (m = 10 ∧ count = 20 ∧ d = 7)
  guard ((← number "bits" bits) = 8*m)
  guard ((← number "coins" coins) = count)
  let data ← bytes "body" body (m+64*count)
  let some (inputs,_) := reconstructWith ring profile (data.take m) | failure
  guard (Record.check ring inputs)
  let pin := pinOf h nonce data
  guard ((← bytes "pin" pinRow 32) = pin)
  let sel := (← selectFirst pin).val
  let p := sel.field
  guard ((← number "q" modulus) = p.q ∧ (← number "base" base) = sel.a)
  let active := (Residual.active (AffinePartition.residuals ring profile.allow)).length
  let n := NativeProjection.size (active+h)
  guard ((← number "n" nRow) = n)
  let raw ← bytes "table" tableRow 32
  let table := if changeTable then raw.modify 0 (· + 1) else raw
  let shift ← NativeFri.cosetShift p (4*n)
  -- Only size and table enter this draw. No FRI root is needed here.
  let hdr : NativeFri.Public := ⟨some active,4*n,table,[]⟩
  let u ← (NativeFri.outsidePoint hashes 256 p pin hdr shift).toOption
  guard ((← fields p "point" point 1) = [u])
  let roots := Coset.points n (radix sel.passed (NativeProjection.depth (active+h))) 1
  let req := requests p n roots u
  let v := matrix p data m count
  let dot := fun s t => Wiring.dot v (req s t) (2^d)
  let cx := dot 0 0
  let cy := dot 1 0 - cx
  let cz := dot 0 1 - cx
  let ans : WireOpening.Reply (Residue p) := ⟨cx,cy,cz⟩
  guard ((← fields p "reply" reply 3) = [cx,cy,cz])
  let start := utf8 "No/audit/prefix-bit-coins/v1" ++ pin ++ table ++
    [u,cx,cy,cz].flatMap (CombinedPacketBytes.cell p)
  let (state,x::y::rest) ← draws p start (List.replicate (d+3) [0]) | failure
  let r := rest.take d
  let [mix] := rest.drop d | failure
  guard ((← fields p "ab" ab 2) = [x,y] ∧ (← fields p "r" rRow d) = r ∧
    (← fields p "scale" scale 1) = [mix])
  let t := combine x y ans
  let ws := (List.range (2^d)).map (req x y)
  guard ((← fields p "target" target 1) = [t] ∧ (← fields p "weights" weights (2^d)) = ws)
  let stream ← bytes "proof" proof (32*(4*d+1))
  let badStream ← bytes "badproof" badproof (32*(4*d+1))
  let path := fun (packet : Bytes) => draws p state <|
    (List.range d).map fun j => (packet.drop (128*j)).take 128
  let (_,z) ← path stream
  let (_,badz) ← path badStream
  guard ((← fields p "z" zRow d) = z ∧ (← fields p "badz" badRow d) = badz)
  guard (v 0 = 1 ∧ v 1 = 0)
  let other := fun i => if i = 0 then -1 else if i = 1 then 1 else v i
  let read := CombinedPacketBytes.parse p 4 d (some ())
  let pkt ← read stream
  let bad ← read badStream
  let verify := fun (v : Vector (Residue p)) tail =>
    let auth : PublicCheck.Authenticator (Residue p) Unit Unit :=
      fun _ zs y _ => decide (evaluate v zs = y)
    fun packet => CombinedPacket.verify (ByteRound.prefixFor 2 (encoding p).cast)
      d auth () (PayloadBits.support _ m) req ans packet (x::y::(r ++ mix::tail))
  guard (Wiring.dot v (req x y) (2^d) = t ∧ evaluate v z = pkt.terminal)
  guard (verify v z pkt)
  guard (CombinedPacketBytes.emit p pkt = stream)
  -- Five distinct samples determine each quartic. The independent
  -- oracle sums the actual folded values, support and public weights.
  let oracle := CombinedCheck.honest (ByteRound.prefixFor 2 (encoding p).cast) d
    v (PayloadBits.support _ m) (vector ws) r mix
  let actual := CombinedPacket.rounds t (CombinedPacket.chunks 4 pkt.coefficients)
  for j in [:d] do
    let honest := oracle (z.take j)
    let received := actual (z.take j)
    for i in [:5] do
      let x := (encoding p).cast i
      guard (honest x = received x)
  -- The altered first byte has the same packed value, but its first
  -- digit is outside the bit domain. Both terminal values are genuine.
  guard (Wiring.dot other (req x y) (2^d) = t ∧ evaluate other badz = bad.terminal)
  guard (!verify other badz bad)
  guard ((read stream.dropLast).isNone && (read (stream ++ [0])).isNone)
  guard ((read (little 32 p.q ++ stream.drop 32)).isNone)
  guard (!verify v z {pkt with opening := none})
  let rejected := fun changed => !(read changed).any fun packet =>
    verify v z packet || (path changed).any fun (_,tail) => verify v tail packet
  let c0 := stream.take 32
  let c2 := (stream.drop 32).take 32
  guard (rejected (c2 ++ c0 ++ stream.drop 64))
  guard (rejected (c0.reverse ++ stream.drop 32))

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a quartic fixture path")
  let fixture ← IO.FS.readFile file
  unless (checkCase fixture 55 false).isSome do throw (IO.userError "invalid retained quartic fixture")
  unless (checkCase fixture 54 false).isNone do throw (IO.userError "changed nonce accepted")
  unless (checkCase fixture 55 true).isNone do throw (IO.userError "changed table accepted")
  IO.println "Retained quartic scalar replay and mutation checks passed"
