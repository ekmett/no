import CombinedPacketBytes
import PayloadBits
import SupportOpening
import CompareWidths

/- Internal Rust parity fixture for the small triangle. Check the supplied
   Proth candidate and replay the emitted field cells. The draws are inputs.
   This does not rerun hash selection or authenticate an undisclosed matrix. -/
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

private def runCase {k a w} (passed : PrimeCheck.test k a = some w)
    (lines : List String) : Option Unit := do
  let [bits,coins,body,ab,reply,target,point,n,weights,r,scale,z,proof,badz,badproof] :=
    lines | failure
  let p := checked passed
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
  let [x,y] ← fields p "ab" ab 2 | failure
  let [cx,cy,cz] ← fields p "reply" reply 3 | failure
  let ans : WireOpening.Reply (Residue p) := ⟨cx,cy,cz⟩
  let [t] ← fields p "target" target 1 | failure
  let [u] ← fields p "point" point 1 | failure
  let n ← number "n" n
  let active := (Residual.active (AffinePartition.residuals ring profile.allow)).length
  guard (n = NativeProjection.size (active+h) ∧ u^n ≠ 1)
  let roots := Coset.points n (radix passed (NativeProjection.depth (active+h))) 1
  let req := requests p n roots u
  let ws ← fields p "weights" weights (2^d)
  guard (ws = (List.range (2^d)).map (req x y) ∧ combine x y ans = t)
  let r ← fields p "r" r d
  let [mix] ← fields p "scale" scale 1 | failure
  let z ← fields p "z" z d
  let badz ← fields p "badz" badz d
  let stream ← bytes "proof" proof (32*(4*d+1))
  let badStream ← bytes "badproof" badproof (32*(4*d+1))
  let v := matrix p data m count
  guard (v 0 = 1 ∧ v 1 = 0)
  let other := fun i => if i = 0 then -1 else if i = 1 then 1 else v i
  let read := CombinedPacketBytes.parse p 4 d (some ())
  -- Recover the three linear replies separately from the same matrix.
  let dot := fun s t => Wiring.dot v (req s t) (2^d)
  guard (dot 0 0 = cx ∧ dot 1 0 = cx + cy ∧ dot 0 1 = cx + cz)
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
  let rejected := fun changed => !(read changed).any (verify v z)
  let c0 := stream.take 32
  let c2 := (stream.drop 32).take 32
  guard (rejected (c2 ++ c0 ++ stream.drop 64))
  guard (rejected (c0.reverse ++ stream.drop 32))

private def checkCase (s : String) : Option Unit := do
  let modulus :: base :: rows := s.trim.splitOn "\n" | failure
  let q ← number "q" modulus
  let a ← number "base" base
  let k := q / 2^128
  guard (q = PrimeCheck.modulus k)
  match passed : PrimeCheck.test k a with
  | none => failure
  | some _ => runCase passed rows

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a quartic fixture path")
  let source ← IO.FS.readFile file
  unless (checkCase source).isSome do throw (IO.userError "invalid retained quartic fixture")
  IO.println "Retained quartic scalar replay and mutation checks passed"
