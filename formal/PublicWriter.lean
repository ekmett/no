import PublicPublish

/- Derive the canonical disclosure first. Only the residual plan and
   its checked private assignment enter the ordinary Gold writer. -/
namespace No.PublicWriter
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldVerifierInput (Relation)
open GoldWriterInput (Job)
open Encoding (Bytes)

private def direct :=
  "no equations remain, run --publish and then --specialize without output paths for an exact check"

-- With a full assignment the specializer reports the direct case as
-- an error. Distinguish it by the public statement, never by parsing
-- a diagnostic. On failure no case line or job is returned.
private def explain (plan : ByteArray) (relation : Relation ByteArray)
    (claims : ByteArray) (message : String) : String :=
  if (PublicStatement.read plan relation claims).any (fun s => s.plan.gates.isEmpty) then direct
  else message

def prepareWith (send : ByteArray → ByteArray → Except String Job) (plan : ByteArray)
    (relation : Relation ByteArray) (input : ByteArray) : Except String (String × Job) :=
  match PublicPublish.publish plan relation input with
  | none => .error "check the source, plan, full assignment and public marks. Named results require bounded natural expressions"
  | some line =>
    match PublicStatement.compile plan relation line.toUTF8 (some input) with
    | .error msg => .error (explain plan relation line.toUTF8 msg)
    | .ok .direct => .error direct
    | .ok (.files _ none) => .error "missing private assignment for the specialized plan"
    | .ok (.files text (some values)) =>
      match send text values with
      | .error msg => .error msg
      | .ok job => .ok (line,job)

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (plan : ByteArray)
    (relation : Relation ByteArray) (input : ByteArray) : Except String (String × Job) :=
  prepareWith (GoldWriterInput.prepare hash fuel mode) plan relation input

def issue (hash : Suite) (mode : Mode) (plan : ByteArray) (relation : Relation ByteArray)
    (input : ByteArray) (tape : Bytes) : Option Bytes :=
  (prepare hash 256 mode plan relation input).toOption.bind fun pair =>
    GoldWriterInput.run pair.2 tape

theorem prepareWith_iff {send plan relation input line job} :
    prepareWith send plan relation input = .ok (line,job) ↔
      PublicPublish.publish plan relation input = some line ∧
      ∃ text values,
        PublicStatement.compile plan relation line.toUTF8 (some input) =
          .ok (.files text (some values)) ∧
        send text values = .ok job := by
  constructor
  · intro hit
    unfold prepareWith at hit
    split at hit <;> try contradiction
    rename_i emitted
    split at hit <;> try contradiction
    rename_i compiled
    split at hit <;> try contradiction
    rename_i ready
    cases hit
    exact ⟨emitted,_,_,compiled,ready⟩
  · rintro ⟨pub,_,_,specialized,ready⟩
    simp only [prepareWith,pub,specialized,ready]

theorem prepare_iff {hash fuel mode plan relation input line job} :
    prepare hash fuel mode plan relation input = .ok (line,job) ↔
      PublicPublish.publish plan relation input = some line ∧
      ∃ text values,
        PublicStatement.compile plan relation line.toUTF8 (some input) =
          .ok (.files text (some values)) ∧
        GoldWriterInput.prepare hash fuel mode text values = .ok job :=
  prepareWith_iff

#print axioms prepareWith_iff
#print axioms prepare_iff
end No.PublicWriter
