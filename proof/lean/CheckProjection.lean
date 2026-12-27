import GoldAdmission
import GoldEvents
import PublicAdmission
import GoldSpineDispatch
import ModuleFiles
import NativeExact
import NativeRelation
import RuntimeHash
import BoundedRead

open No

private def usage :=
  "no-lean-projection --verify-exact ROOT PLAN RECORD NONCE\n" ++
  "no-lean-projection --verify-exact-relation ROOT SOURCE PLAN RECORD NONCE\n" ++
  "no-lean-projection --verify-exact-signed ROOT BITS SOURCE PLAN RECORD NONCE\n" ++
  "no-lean-projection --verify-projection ROOT PLAN RECORD NONCE STATEMENT PROOF\n" ++
  "no-lean-projection --verify-relation ROOT SOURCE PLAN RECORD NONCE STATEMENT PROOF\n" ++
  "no-lean-projection --publish natural SOURCE PLAN VALUES\n" ++
  "no-lean-projection --publish signed BITS SOURCE PLAN VALUES\n" ++
  "  Print the marked arguments and natural local values from a checked full assignment.\n" ++
  "no-lean-projection --specialize natural SOURCE PLAN CASE [NEW_PLAN [VALUES NEW_VALUES]]\n" ++
  "no-lean-projection --specialize signed BITS SOURCE PLAN CASE [NEW_PLAN [VALUES NEW_VALUES]]\n" ++
  "  CASE uses one-based ARG=VALUE or natural NAME=VALUE. Omit outputs when no equations remain.\n" ++
  "no-lean-projection --prove-gold (plain|padded) PLAN VALUES NEW_PROOF\n" ++
  "no-lean-projection --prove-gold-events (plain|padded) DAG SOURCE ROWS NEW_PROOF\n" ++
  "no-lean-projection --prove-gold-spine (plain|padded) SOURCE [DAG] NEW_PROOF\n" ++
  "  Omit DAG for supported LF search, dispatch, refinement or open equations.\n" ++
  "no-lean-projection --prove-gold-public (plain|padded) natural SOURCE PLAN VALUES NEW_PROOF\n" ++
  "no-lean-projection --prove-gold-public (plain|padded) signed BITS SOURCE PLAN VALUES NEW_PROOF\n" ++
  "  Print the --publish line only after storing the proof for the marked case.\n" ++
  "  Experimental proofs can disclose witness data.\n" ++
  "no-lean-projection --verify-gold (plain|padded) PLAN PROOF\n" ++
  "no-lean-projection --verify-gold-events (plain|padded) DAG SOURCE PROOF\n" ++
  "no-lean-projection --verify-gold-spine (plain|padded) SOURCE PROOF\n" ++
  "no-lean-projection --verify-gold-relation (plain|padded) SOURCE PLAN [--public CASE] PROOF\n" ++
  "no-lean-projection --verify-gold-signed (plain|padded) BITS SOURCE PLAN [--public CASE] PROOF"

private def reject (reason : String) : IO UInt32 := do
  IO.eprintln s!"rejected: {reason}"
  return 1

private def readLimited (path : String) (limit : Nat) : IO ByteArray := do
  IO.FS.withFile path .read fun h => do
    let bytes ← BoundedRead.readUpTo h.read (limit + 1)
    if bytes.size > limit then throw (IO.userError s!"input exceeds {limit} bytes")
    return bytes

private def readBytes (path : String) (limit : Nat) : IO Encoding.Bytes := do
  return (← readLimited path limit).data.toList

private def hashes : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩

private abbrev Relation := GoldVerifierInput.Relation String

-- Only SOURCE operands choose syntax by extension. Size and UTF-8
-- checks apply to the incoming file before any prose is masked.
private def readCode (path : String) : IO String := do
  let bytes ← readLimited path GoldWriterInput.planLimit
  let some raw := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8 source")
  unless raw.toUTF8 == bytes do throw (IO.userError "invalid UTF-8 source")
  match Literate.source path raw with
  | .ok code => return code
  | .error msg => throw (IO.userError msg)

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
    let some answer := verify (← readCode path) planText opening salt pin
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
    let source ← readCode path
    let some answer := NativeRelation.verify hashes fuel source planText opening salt pin mode
        statement bytes | return ← reject "relation or linked projection check failed"
    IO.println status
    IO.println "Public grounded query"
    IO.println answer
  return 0

private def readSource : Relation → IO (GoldVerifierInput.Relation ByteArray)
  | .natural path => return .natural (← readCode path).toUTF8
  | .signed width path => return .signed width (← readCode path).toUTF8

-- Lean's writeNew does not let us set owner-only permissions on creation.
@[extern "no_lean_write_fresh"]
private opaque writeFresh (path : @& String) (bytes : @& ByteArray) : IO Unit

-- Resolve only parent directories so a dangling final symlink
-- counts as occupied. writeFresh still checks atomically at creation.
private def freshPath (path : String) : IO System.FilePath := do
  let dest := System.FilePath.mk path
  let some name := dest.fileName | throw (IO.userError "expected a new file path")
  let parent ← IO.FS.realPath (dest.parent.getD ".")
  match ← dest.symlinkMetadata.toBaseIO with
  | .ok _ => throw (IO.userError "output already exists")
  | .error (.noFileOrDirectory ..) => return parent / name
  | .error e => throw e

private def readPublication (query : Relation) (plan values : String) :
    IO (ByteArray × GoldVerifierInput.Relation ByteArray × ByteArray) := do
  let original ← readLimited plan GoldWriterInput.planLimit
  let source ← readSource query
  let record ← readLimited values GoldWriterInput.recordLimit
  return (original, source, record)

private def publish (query : Relation) (plan values : String) : IO UInt32 := do
  let (original, source, record) ← readPublication query plan values
  let some line := PublicPublish.publish original source record
    | reject "check the source, plan, full assignment and public marks. Named results require bounded natural expressions"
  IO.print line
  return 0

private def specializeCase (query : Relation) (plan claims : String) (outputs : List String) :
    IO UInt32 := do
  let (target,projection) ← match outputs with
    | [] => pure (none,none)
    | [out] => pure (some out,none)
    | [out,values,record] => pure (some out,some (values,record))
    | _ => return ← reject "expected NEW_PLAN optionally followed by VALUES NEW_VALUES"
  let original ← readLimited plan GoldWriterInput.planLimit
  let source ← readSource query
  let given ← readLimited claims GoldWriterInput.planLimit
  let values ← projection.mapM fun pair => readLimited pair.1 GoldWriterInput.recordLimit
  let result ← match PublicStatement.compile original source given values with
    | .error message => return ← reject message
    | .ok result => pure result
  match result, target, projection with
  | .direct, none, none =>
    IO.println "verified exactly that the supplied public values satisfy the bounded query"
  | .direct, _, _ => return ← reject "no equations remain, omit the output files"
  | .files .., none, _ => return ← reject "remaining equations require NEW_PLAN"
  | .files publicPlan none, some out, none =>
    let _ ← freshPath out
    writeFresh out publicPlan
    IO.println "wrote specialized plan"
  | .files publicPlan (some record), some out, some (_,newValues) =>
    let first ← freshPath out
    let second ← freshPath newValues
    if first == second then return ← reject "output paths must be distinct"
    writeFresh out publicPlan
    writeFresh newValues record
    IO.println "wrote specialized plan and projected assignment"
  | _, _, _ => return ← reject "inconsistent assignment projection"
  return 0

private def writeGold (mode : GoldProtocol.Mode) (output : String)
    (prepare : IO (Except String (Option String × GoldWriterInput.Job)))
    (failure : Option String := none) : IO UInt32 := do
  -- The check avoids an expensive issuance for an existing path. The
  -- exclusive open in writeFresh remains authoritative in case of races.
  if (← (System.FilePath.mk output).symlinkMetadata.toBaseIO).isOk then
    return ← reject "output already exists"
  let (publication, job) ← match ← prepare with
    | .ok j => pure j
    | .error msg => return ← reject msg
  let result ← IO.FS.withFile "/dev/urandom" .read fun h => do
    match ← BoundedRead.issue h.read job with
    | .error () => throw (IO.userError "short entropy read")
    | .ok result => pure result
  let profile := match mode with | .plain => "plain" | .padded => "padded"
  let some bytes := result
    | reject (failure.getD s!"invalid assignment or {profile} proof generation failed")
  let proof : ByteArray := ⟨bytes.toArray⟩
  writeFresh output proof
  match publication with
  | some line => IO.print line
  | none =>
    IO.println s!"wrote experimental {profile} proof, {proof.size} bytes. Proofs can disclose witness data."
  return 0

private def proveGold (mode : GoldProtocol.Mode) (plan values output : String) : IO UInt32 :=
  writeGold mode output do
    let publicPlan ← readLimited plan GoldWriterInput.planLimit
    let record ← readLimited values GoldWriterInput.recordLimit
    pure ((GoldAdmission.prepareWriter hashes 256 mode publicPlan record).map (none, ·))

private def spineSource (source : String) : IO GoldSpineDispatch.Route := do
  match ← EventText.ModuleFiles.readSpine source with
  | .inl raw => return GoldSpineDispatch.choose (.file source raw.toUTF8)
  | .inr snap => return GoldSpineDispatch.choose (.modules snap)

private def proveSpine (mode : GoldProtocol.Mode) (source graph output : String) : IO UInt32 :=
  writeGold mode output do
    let input ← spineSource source
    if let some reason := input.stop then return .error reason
    let dag ← readLimited graph GoldWriterInput.planLimit
    return (input.writer hashes mode (some dag)).map (input.notice mode, ·)

private def goldMode : String → Option GoldProtocol.Mode
  | "plain" => some .plain
  | "padded" => some .padded
  | _ => none

private def solveSpine (profile source output : String) : IO UInt32 := do
  let some mode := goldMode profile | reject "expected plain or padded"
  writeGold mode output (failure := some s!"experimental {profile} proof generation failed") do
    let input ← spineSource source
    return (input.writer hashes mode none).map (input.notice mode, ·)

private def provePublic (profile : String) (query : Relation) (plan values output : String) :
    IO UInt32 := do
  let some mode := goldMode profile | reject "expected plain or padded"
  writeGold mode output do
    let (original, source, record) ← readPublication query plan values
    pure ((PublicAdmission.writer hashes 256 mode original source record).map fun (line, job) =>
      (some line, job))

-- Share the bounded proof stream and rejection policy across all public statements.
private def verifyGold (profile proof : String)
    (prepare : GoldProtocol.Mode → IO (Except String (String × GoldVerifierInput.Read))) : IO UInt32 := do
  let some mode := goldMode profile | reject "expected plain or padded"
  let (claim,reader) ← match ← prepare mode with
    | .error message => return ← reject message
    | .ok pair => pure pair
  let passed ← match reader with
    | .done result => pure result
    | _ => IO.FS.withFile proof .read fun h => BoundedRead.stream h.read reader
  unless passed do return ← reject "experimental Goldilocks proof failed"
  IO.println s!"accepted experimental {profile} {claim} under hash binding and sampling assumptions"
  return 0

private def eventFiles (dag source : String) : IO GoldEvents.Files := do
  let graph ← readLimited dag GoldWriterInput.planLimit
  let text ← readLimited source GoldWriterInput.planLimit
  return ⟨graph,text,source⟩

private def proveEvents (profile dag source rows output : String) : IO UInt32 := do
  let some mode := goldMode profile | reject "expected plain or padded"
  writeGold mode output do
    let files ← eventFiles dag source
    let trace ← readLimited rows GoldEvents.rowsLimit
    return (GoldEvents.writer files trace hashes mode).map (none, ·)

private def checkEvents (profile dag source proof : String) : IO UInt32 :=
  verifyGold profile proof fun mode => do
    let files ← eventFiles dag source
    let claim := "proof of typing and linear usage of the supplied LF graph relative to the declared globals"
    return (GoldEvents.prepare files hashes mode).map (claim, ·)

private def checkGold (relation : Option Relation) (profile plan proof : String)
    (publicCase : Option String := none) : IO UInt32 :=
  let claim := if publicCase.isSome then
      "proof that some assignment satisfies the bounded source query with the supplied public inputs"
    else if relation.isSome then "proof that some assignment satisfies the bounded source query"
    else "assignment existence proof"
  verifyGold profile proof fun mode => do
    let publicPlan ← readLimited plan GoldWriterInput.planLimit
    let source ← relation.mapM readSource
    let prepared ← match publicCase with
      | none => pure (GoldAdmission.prepareVerifier hashes 256 mode publicPlan source)
      | some path => do
        let some query := source | pure (.error "public inputs require a source query")
        let claims ← readLimited path GoldWriterInput.planLimit
        pure (PublicAdmission.prepare hashes 256 mode publicPlan query claims)
    return prepared.map (claim, ·)

private def moduleClaim : GoldModules.Claim → String
  | .relative => "proof of inhabitation relative to the declared globals"
  | .derived => "proof of inhabitation from checked data and definitions"
  | .classes => "proof of inhabitation from checked class instances with coherent dispatch"
  | .grouped => "proof of inhabitation from checked class instances with ordered dictionary dispatch"
  | .refined => "proof of an LF function satisfying the checked input/output constraint"
  | .mixed => "proof that one linear LF function satisfies every listed observation"

private def spineClaim (route : GoldSpineDispatch.Route) : GoldSpineDispatch.Claim → String
  | .existing c => moduleClaim c
  | .openLaws => GoldOpenLaw.claim
  | .sequence => route.sequenceReport

private def checkSpine (profile source proof : String) : IO UInt32 :=
  verifyGold profile proof fun mode => do
    let input ← spineSource source
    return (input.prepare hashes mode).map fun (claim,reader) =>
      (spineClaim input claim,reader)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--publish", "natural", source, plan, values] =>
    try publish (.natural source) plan values
    catch e => reject e.toString
  | ["--publish", "signed", width, source, plan, values] =>
    try publish (.signed width source) plan values
    catch e => reject e.toString
  | "--specialize" :: "natural" :: source :: plan :: claims :: outputs =>
    try specializeCase (.natural source) plan claims outputs
    catch e => reject e.toString
  | "--specialize" :: "signed" :: width :: source :: plan :: claims :: outputs =>
    try specializeCase (.signed width source) plan claims outputs
    catch e => reject e.toString
  | ["--prove-gold", "plain", plan, values, output] =>
    try proveGold .plain plan values output
    catch e => reject e.toString
  | ["--prove-gold", "padded", plan, values, output] =>
    try proveGold .padded plan values output
    catch e => reject e.toString
  | ["--prove-gold-events", profile, graph, source, rows, output] =>
    try proveEvents profile graph source rows output
    catch e => reject e.toString
  | ["--prove-gold-spine", "plain", source, graph, output] =>
    try proveSpine .plain source graph output
    catch e => reject e.toString
  | ["--prove-gold-spine", "padded", source, graph, output] =>
    try proveSpine .padded source graph output
    catch e => reject e.toString
  | ["--prove-gold-spine", profile, source, output] =>
    try solveSpine profile source output
    catch e => reject e.toString
  | ["--prove-gold-public", profile, "natural", source, plan, values, output] =>
    try provePublic profile (.natural source) plan values output
    catch e => reject e.toString
  | ["--prove-gold-public", profile, "signed", width, source, plan, values, output] =>
    try provePublic profile (.signed width source) plan values output
    catch e => reject e.toString
  | ["--verify-gold", profile, plan, proof] =>
    try checkGold none profile plan proof
    catch e => reject e.toString
  | ["--verify-gold-events", profile, graph, source, proof] =>
    try checkEvents profile graph source proof
    catch e => reject e.toString
  | ["--verify-gold-spine", profile, source, proof] =>
    try checkSpine profile source proof
    catch e => reject e.toString
  | ["--verify-gold-relation", profile, source, plan, proof] =>
    try checkGold (some (.natural source)) profile plan proof
    catch e => reject e.toString
  | ["--verify-gold-signed", profile, width, source, plan, proof] =>
    try checkGold (some (.signed width source)) profile plan proof
    catch e => reject e.toString
  | ["--verify-gold-relation", profile, source, plan, "--public", claims, proof] =>
    try checkGold (some (.natural source)) profile plan proof (some claims)
    catch e => reject e.toString
  | ["--verify-gold-signed", profile, width, source, plan, "--public", claims, proof] =>
    try checkGold (some (.signed width source)) profile plan proof (some claims)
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
