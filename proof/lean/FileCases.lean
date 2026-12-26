import NativeFile
import RuntimeHash

/- Test only. Keep all calls in memory, including on failure. -/
open No

-- No hash suite is available to the replay.
private def replay (program : NativeCalls.Program Bool) (calls : List NativeCalls.Entry)
    (expected : Bool) : IO Unit := do
  unless program.play calls == some expected do
    throw (IO.userError "ordered replay disagreed with the verifier")
  let first :: second :: rest := calls | throw (IO.userError "missing opening calls")
  for invalid in [calls.dropLast, second :: first :: rest, calls ++ [first]] do
    unless (program.play invalid).isNone do
      throw (IO.userError "replay accepted an incomplete, reordered or extended history")

private def check (plan : String) (mode : ResidualSweep.Mode) (file : NativeRetry.Attempt)
    (expected : Bool) : IO Unit := do
  let hashes : NativeFri.Suite := ⟨RuntimeHash.blake3, RuntimeHash.shake256⟩
  let direct := NativeProjection.verify hashes file.fuel plan file.opening file.nonce
    file.pin mode file.statement file.proof
  let (calls, result) := NativeFile.collect hashes plan mode file
  unless direct == expected && result == direct do
    throw (IO.userError "unexpected direct or collected verdict")
  replay (NativeFile.program plan mode file) calls result

def main (args : List String) : IO Unit := do
  let [root, plan, record, nonce, statement, proof] := args
    | throw (IO.userError "expected projection test inputs")
  let some pin := NativeFri.parseDigest root | throw (IO.userError "invalid test root")
  let some header := NativeFri.parse statement | throw (IO.userError "invalid test statement")
  let mode : ResidualSweep.Mode := if header.active.isSome then .residual else .expanded
  let source ← IO.FS.readFile plan
  let file : NativeRetry.Attempt := {
    fuel := 256, opening := ← IO.FS.readFile record, pin, statement
    nonce := (← IO.FS.readBinFile nonce).data.toList
    proof := (← IO.FS.readBinFile proof).data.toList }
  check source mode file true
  check source mode { file with proof := file.proof ++ [0] } false
