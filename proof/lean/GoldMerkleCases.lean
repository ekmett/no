import GoldPlainReceipt
import RuntimeHash

open No No.Encoding

private def nibble (x : UInt8) : Option UInt8 :=
  if 48 ≤ x && x ≤ 57 then some (x-48)
  else if 97 ≤ x && x ≤ 102 then some (x-87)
  else none

private def bytes (s : String) : Option ByteArray := do
  let raw := s.toUTF8
  guard (raw.size % 2 = 0)
  let mut out := ByteArray.emptyWithCapacity (raw.size / 2)
  for i in [:raw.size / 2] do
    let a ← nibble raw[2*i]!
    let b ← nibble raw[2*i+1]!
    out := out.push (16*a+b)
  return out

private def check (line : String) : Option Unit := do
  let hash : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩
  match line.splitOn " " with
  -- Only the test harness supplies the nonce tape.
  | ["issue",source,values,tape,expected] =>
    let proof ← GoldPlainReceipt.raw hash 256 (← bytes source) (← bytes values)
      (← bytes tape).data.toList
    guard (proof.toArray == (← bytes expected).data)
  | [source,mode,proof] =>
    let plan ← String.fromUTF8? (← bytes source)
    let profile ← match mode with
      | "0" => some GoldProtocol.Mode.plain
      | "1" => some GoldProtocol.Mode.padded
      | _ => none
    guard (GoldCRTReader.verify hash 256 profile plan (← bytes proof).data.toList)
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
