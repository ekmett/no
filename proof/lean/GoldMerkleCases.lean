import GoldVerifier
import RuntimeHash

open No No.Encoding No.MerklePrefix No.GoldMerkle

private def nibble (x : UInt8) : Option UInt8 :=
  if 48 ≤ x && x ≤ 57 then some (x-48)
  else if 97 ≤ x && x ≤ 102 then some (x-87)
  else none

private def bytes (s : String) : Option Bytes := do
  let raw := s.toUTF8
  guard (raw.size % 2 = 0)
  let mut out := ByteArray.emptyWithCapacity (raw.size / 2)
  for i in [:raw.size / 2] do
    let a ← nibble raw[2*i]!
    let b ← nibble raw[2*i+1]!
    out := out.push (16*a+b)
  return out.data.toList

private def digest (text : String) : Option Pin := do
  let b ← NativeFri.parseDigest text
  if h : b.length = 32 then return ⟨b,h⟩ else failure

-- A small internal profile covers the optional mask and rotated row
-- queries without allocating the full padded domain on every CI run.
private def sampled (fields : List String) : Option Unit := do
  let [size,context,first,last,mask,draws,mixed,proof] := fields | failure
  let n ← size.toNat?
  let m := some (← digest mask)
  let roots : GoldTables.Roots := ⟨← digest first, ← digest last, m⟩
  let pkt ← GoldTables.readChecked RuntimeHash.blake3 n (← NativeFri.parseDigest context)
    roots (← bytes proof)
  guard (pkt.fri.draws = (← (draws.splitOn ",").mapM String.toNat?))
  let cells := pkt.fri.mixed.flatMap fun (i,x) => little 4 i ++ cubic.emit x
  guard (RuntimeHash.blake3 cells 32 = (← NativeFri.parseDigest mixed))

-- The production case takes only the plan, public mode and proof.
private def check (line : String) : Option Unit := do
  match line.splitOn " " with
  | "mask" :: fields => sampled fields
  | [source,mode,proof] =>
    let plan ← String.fromUTF8? ⟨(← bytes source).toArray⟩
    let profile ← match mode with
      | "0" => some GoldProtocol.Mode.plain
      | "1" => some GoldProtocol.Mode.padded
      | _ => none
    let hash : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩
    guard (GoldVerifier.verify hash 256 profile plan (← bytes proof))
  | _ => failure

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if (check line.trim).isNone then
      IO.eprintln "rejected Goldilocks batch"
      return 1
    count := count + 1
  IO.println s!"verified {count} batches"
  return 0
