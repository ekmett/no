import GoldVerifier
import NativeExact
import NativeRelation
import RuntimeHash

open No

private def usage :=
  "no-lean-projection --verify-exact ROOT PLAN RECORD NONCE\n" ++
  "no-lean-projection --verify-projection ROOT PLAN RECORD NONCE STATEMENT PROOF\n" ++
  "no-lean-projection --verify-relation ROOT SOURCE PLAN RECORD NONCE STATEMENT PROOF\n" ++
  "no-lean-projection --verify-gold (plain|padded) PLAN PROOF"

private def reject (reason : String) : IO UInt32 := do
  IO.eprintln s!"rejected: {reason}"
  return 1

-- Read through EOF, including for streams and short reads. Bound allocation
-- before converting the proof into the formal verifier's byte list.
private def readBytes (path : String) (limit : Nat) : IO Encoding.Bytes := do
  IO.FS.withFile path .read fun h => do
    let mut bytes := ByteArray.empty
    repeat
      let chunk ← h.read (min 65536 (limit + 1 - bytes.size)).toUSize
      if chunk.isEmpty then break
      bytes := bytes ++ chunk
      if bytes.size > limit then throw (IO.userError s!"input exceeds {limit} bytes")
    return bytes.data.toList

private def checkExact (root plan record nonce : String) : IO UInt32 := do
  let some pin := NativeFri.parseDigest root | reject "invalid integer commitment"
  let salt ← readBytes nonce 32
  unless salt.length == 32 do return ← reject "expected 32 nonce bytes"
  let source ← IO.FS.readFile plan
  let opening ← IO.FS.readFile record
  unless NativeExact.verify (fun bs => RuntimeHash.blake3 bs 32) source opening salt pin do
    return ← reject "exact integer opening check failed"
  IO.println "verified pinned integer opening, all integer gates checked exactly"
  return 0

private def check (relation : Option String) (root plan record nonce statement proof : String) :
    IO UInt32 := do
  let some pin := NativeFri.parseDigest root | reject "invalid integer commitment"
  let some header := NativeFri.parse statement | reject "invalid FRI statement"
  let mode : ResidualSweep.Mode := if header.active.isSome then .residual else .expanded
  let salt ← readBytes nonce 32
  unless salt.length == 32 do return ← reject "expected 32 nonce bytes"
  let bytes ← readBytes proof (2 * 1024 * 1024)
  let planText ← IO.FS.readFile plan
  let opening ← IO.FS.readFile record
  let hashes : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩
  -- Bound each field rejection sampler locally. Exhaustion rejects.
  let fuel := 256
  let layout := if header.active.isSome then "residual" else "expanded"
  let scope := if (Boundary.compactFields opening).isSome then
      "reconstructed integer opening, all integer gates checked exactly, sampled FRI checks"
    else
      "full integer opening, exact side comparisons and omitted definitions, sampled FRI checks for retained ring gates"
  let status := s!"checked linked projection with {scope}, layout={layout}"
  match relation with
  | none =>
    unless NativeProjection.verify hashes fuel planText opening salt pin mode statement bytes do
      return ← reject "linked projection check failed"
    IO.println status
  | some path =>
    let source ← IO.FS.readFile path
    let some answer := NativeRelation.verify hashes fuel source planText opening salt pin mode
        statement bytes | return ← reject "relation or linked projection check failed"
    IO.println status
    IO.println "Public grounded query"
    IO.println answer
  return 0

-- The plan and mode come from the caller. There is no assignment,
-- expected root, transmitted lookup table or supplied challenge stream.
private def checkGold (profile plan proof : String) : IO UInt32 := do
  let mode ← match profile with
    | "plain" => pure GoldProtocol.Mode.plain
    | "padded" => pure GoldProtocol.Mode.padded
    | _ => return ← reject "expected plain or padded"
  let raw ← readBytes plan (256*1024)
  let some source := String.fromUTF8? ⟨raw.toArray⟩ | reject "invalid UTF-8 plan"
  let bytes ← readBytes proof (8*2^20)
  let hashes : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩
  unless GoldVerifier.verify hashes 256 mode source bytes do
    return ← reject "experimental Goldilocks proof failed"
  IO.println s!"accepted experimental {profile} assignment existence proof under hash binding and sampling assumptions"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--verify-gold", profile, plan, proof] =>
    try checkGold profile plan proof
    catch e => reject e.toString
  | ["--verify-exact", root, plan, record, nonce] =>
    try checkExact root plan record nonce
    catch e => reject e.toString
  | ["--verify-projection", root, plan, record, nonce, statement, proof] =>
    try check none root plan record nonce statement proof
    catch e => reject e.toString
  | ["--verify-relation", root, source, plan, record, nonce, statement, proof] =>
    try check (some source) root plan record nonce statement proof
    catch e => reject e.toString
  | ["--help"] => IO.println usage; return 0
  | _ => IO.eprintln usage; return 2
