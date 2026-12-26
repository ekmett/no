import GoldPlainReceipt
import GoldPaddedStream
import GoldRelation
import GoldSigned
import NativeExact
import NativeRelation
import RuntimeHash

open No

private def usage :=
  "no-lean-projection --verify-exact ROOT PLAN RECORD NONCE\n" ++
  "no-lean-projection --verify-exact-relation ROOT SOURCE PLAN RECORD NONCE\n" ++
  "no-lean-projection --verify-exact-signed ROOT BITS SOURCE PLAN RECORD NONCE\n" ++
  "no-lean-projection --verify-projection ROOT PLAN RECORD NONCE STATEMENT PROOF\n" ++
  "no-lean-projection --verify-relation ROOT SOURCE PLAN RECORD NONCE STATEMENT PROOF\n" ++
  "no-lean-projection --prove-gold (plain|padded) PLAN VALUES NEW_PROOF\n" ++
  "  Experimental proofs can disclose witness data.\n" ++
  "no-lean-projection --verify-gold (plain|padded) PLAN PROOF\n" ++
  "no-lean-projection --verify-gold-relation (plain|padded) SOURCE PLAN PROOF\n" ++
  "no-lean-projection --verify-gold-signed (plain|padded) BITS SOURCE PLAN PROOF"

private def reject (reason : String) : IO UInt32 := do
  IO.eprintln s!"rejected: {reason}"
  return 1

-- Read a bounded chunk even from a pipe with short reads.
private def readUpTo (h : IO.FS.Handle) (limit : Nat) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < limit do
    let chunk ← h.read (min 65536 (limit - bytes.size)).toUSize
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

private def readLimited (path : String) (limit : Nat) : IO ByteArray := do
  IO.FS.withFile path .read fun h => do
    let bytes ← readUpTo h (limit + 1)
    if bytes.size > limit then throw (IO.userError s!"input exceeds {limit} bytes")
    return bytes

private def readBytes (path : String) (limit : Nat) : IO Encoding.Bytes := do
  return (← readLimited path limit).data.toList

private def hashes : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩

-- Interpret the verified transport program one packet at a time.
-- A length prefix never controls an allocation before its bounds check.
private def stream (h : IO.FS.Handle) : GoldCRTReader.Reader → IO Bool
  | .stop none => pure false
  | .stop (some _) => do return (← h.read 1).isEmpty
  | .packet next => do
    let head ← readUpTo h 4
    let some n := GoldCRTReader.extent head.data.toList | return false
    let raw ← readUpTo h n
    unless raw.size == n do return false
    stream h (next raw.data.toList)

private inductive Relation where
  | natural (source : String)
  | signed (width source : String)

private def checkExact (relation : Option Relation) (root plan record nonce : String) : IO UInt32 := do
  let some pin := NativeFri.parseDigest root | reject "invalid integer commitment"
  let salt ← readBytes nonce 32
  unless salt.length == 32 do return ← reject "expected 32 nonce bytes"
  let planText ← IO.FS.readFile plan
  let opening ← IO.FS.readFile record
  let hash := fun bs => RuntimeHash.blake3 bs 32
  match relation with
  | none =>
    unless NativeExact.verify hash planText opening salt pin do
      return ← reject "exact integer opening check failed"
    IO.println "verified pinned integer opening, all integer gates checked exactly"
  | some query =>
    let (verify,path) := match query with
      | .natural src => (NativeExact.verifyRelation hash,src)
      | .signed width src => (NativeExact.verifySigned hash width,src)
    let some answer := verify (← IO.FS.readFile path) planText opening salt pin
      | return ← reject "relation or exact integer opening check failed"
    IO.println answer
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

private def goldText (path kind : String) : IO String := do
  let raw ← readLimited path (256*1024)
  let some text := String.fromUTF8? raw
    | throw (IO.userError s!"invalid UTF-8 {kind}")
  return text

-- Lean's writeNew does not let us set owner-only permissions on creation.
@[extern "no_lean_write_fresh"]
private opaque writeFresh (path : @& String) (bytes : @& ByteArray) : IO Unit

-- Consume a single prefix of the OS byte stream. A request larger than
-- the remaining allowance cannot complete on any unused suffix.
private def issuePadded (h : IO.FS.Handle) (program : GoldPaddedStream.Program)
    (limit : Nat) : IO (Option Encoding.Bytes) := do
  let mut remaining := limit
  let mut current := program
  repeat
    match current.step with
    | .done result => return result
    | .read n _ next =>
      if n > remaining then return none
      let chunk ← readUpTo h n
      if chunk.size != n then return none
      remaining := remaining - n
      current := next chunk.data.toList
  return none

private def proveGold (mode : GoldProtocol.Mode) (plan values output : String) : IO UInt32 := do
  -- The check avoids an expensive issuance for an existing path. The
  -- exclusive open in writeFresh remains authoritative in case of races.
  if (← (System.FilePath.mk output).symlinkMetadata.toBaseIO).isOk then
    return ← reject "output already exists"
  let publicPlan ← readLimited plan (256*1024)
  let some text := String.fromUTF8? publicPlan | reject "invalid UTF-8 plan"
  let record ← readLimited values (1024*1024)
  let (profile,result) ← match mode with
    | .plain => do
      let some ⟨p,_⟩ := GoldPlainPrior.source text | return ← reject "unsupported Goldilocks plan"
      let count := 32 * (GoldTrial.cap p + 1)
      let tape ← IO.FS.withFile "/dev/urandom" .read fun h => readUpTo h count
      unless tape.size == count do return ← reject "short nonce read"
      pure ("plain",GoldPlainReceipt.raw hashes 256 publicPlan record tape.data.toList)
    | .padded => do
      let some ⟨p,src⟩ := GoldPaddedWriter.source 256 text
        | return ← reject "unsupported padded Goldilocks plan"
      let some xs := (String.fromUTF8? record).bind GoldPlainReceipt.assignment
        | return ← reject "invalid assignment"
      let program := GoldPaddedStream.program hashes src xs
      let bytes ← IO.FS.withFile "/dev/urandom" .read fun h =>
        issuePadded h program (GoldPaddedStream.limit p)
      pure ("padded",bytes)
  let some bytes := result | reject s!"invalid assignment or {profile} proof generation failed"
  let proof : ByteArray := ⟨bytes.toArray⟩
  writeFresh output proof
  IO.println s!"wrote experimental {profile} proof, {proof.size} bytes. Proofs can disclose witness data."
  return 0

-- The plan and mode come from the caller. There is no assignment,
-- expected root, transmitted lookup table or supplied challenge stream.
private def checkGold (relation : Option Relation) (profile plan proof : String) : IO UInt32 := do
  let mode ← match profile with
    | "plain" => pure GoldProtocol.Mode.plain
    | "padded" => pure GoldProtocol.Mode.padded
    | _ => return ← reject "expected plain or padded"
  let planText ← goldText plan "plan"
  if let some query := relation then
    let (checkSource,path) := match query with
      | .natural src => (GoldRelation.check,src)
      | .signed width src => (GoldSigned.check width,src)
    unless checkSource (← goldText path "source") planText do
      return ← reject "unsupported source query or mismatched plan"
  let some (p,cap) := GoldCRTReader.prepare mode planText
    | reject "unsupported Goldilocks plan or mode"
  let passed ← if cap = 0 then do
      let bytes ← readBytes proof GoldCRTReader.limit
      pure (GoldVerifier.verify hashes 256 mode planText bytes)
    else
      IO.FS.withFile proof .read fun h =>
        stream h (GoldCRTReader.scan hashes 256 p planText (cap+1) none [])
  unless passed do return ← reject "experimental Goldilocks proof failed"
  let claim := if relation.isSome then "proof that some assignment satisfies the bounded source query"
    else "assignment existence proof"
  IO.println s!"accepted experimental {profile} {claim} under hash binding and sampling assumptions"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--prove-gold", "plain", plan, values, output] =>
    try proveGold .plain plan values output
    catch e => reject e.toString
  | ["--prove-gold", "padded", plan, values, output] =>
    try proveGold .padded plan values output
    catch e => reject e.toString
  | ["--verify-gold", profile, plan, proof] =>
    try checkGold none profile plan proof
    catch e => reject e.toString
  | ["--verify-gold-relation", profile, source, plan, proof] =>
    try checkGold (some (.natural source)) profile plan proof
    catch e => reject e.toString
  | ["--verify-gold-signed", profile, width, source, plan, proof] =>
    try checkGold (some (.signed width source)) profile plan proof
    catch e => reject e.toString
  | ["--verify-exact", root, plan, record, nonce] =>
    try checkExact none root plan record nonce
    catch e => reject e.toString
  | ["--verify-exact-relation", root, source, plan, record, nonce] =>
    try checkExact (some (.natural source)) root plan record nonce
    catch e => reject e.toString
  | ["--verify-exact-signed", root, width, source, plan, record, nonce] =>
    try checkExact (some (.signed width source)) root plan record nonce
    catch e => reject e.toString
  | ["--verify-projection", root, plan, record, nonce, statement, proof] =>
    try check none root plan record nonce statement proof
    catch e => reject e.toString
  | ["--verify-relation", root, source, plan, record, nonce, statement, proof] =>
    try check (some source) root plan record nonce statement proof
    catch e => reject e.toString
  | ["--help"] => IO.println usage; return 0
  | _ => IO.eprintln usage; return 2
