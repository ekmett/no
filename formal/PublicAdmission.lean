import PublicWriter
import GoldAdmission

/- Public specialization precedes admission. Both sides use the same
   residual text. A disclosure and its projection still come from the
   checked original assignment. -/
namespace No.PublicAdmission
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldVerifierInput (Relation Read)
open GoldWriterInput (Job)
open Encoding (Bytes)

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (plan : ByteArray)
    (relation : Relation ByteArray) (claims : ByteArray) : Except String Read :=
  PublicStatement.prepareWith (GoldAdmission.prepareReader hash fuel mode) plan relation claims

def writer (hash : Suite) (fuel : Nat) (mode : Mode) (plan : ByteArray)
    (relation : Relation ByteArray) (input : ByteArray) : Except String (String × Job) :=
  PublicWriter.prepareWith (GoldAdmission.prepareWriter hash fuel mode) plan relation input

def issue (hash : Suite) (mode : Mode) (plan : ByteArray) (relation : Relation ByteArray)
    (input : ByteArray) (tape : Bytes) : Option Bytes :=
  (writer hash 256 mode plan relation input).toOption.bind fun pair =>
    GoldWriterInput.run pair.2 tape

def accepts (plan : ByteArray) (relation : Relation ByteArray) (claims : ByteArray)
    (mode : Mode) (hash : Suite) (proof : Bytes) : Bool :=
  match prepare hash 256 mode plan relation claims with
  | .error _ => false
  | .ok reader => reader.run proof

theorem prepare_iff {hash fuel mode plan relation claims reader} :
    prepare hash fuel mode plan relation claims = .ok reader ↔
      ∃ d text, PublicStatement.read plan relation claims = some d ∧ d.render = some text ∧
        reader = GoldAdmission.prepareReader hash fuel mode text :=
  PublicStatement.prepareWith_iff

theorem writer_iff {hash fuel mode plan relation input line job} :
    writer hash fuel mode plan relation input = .ok (line,job) ↔
      PublicPublish.publish plan relation input = some line ∧
      ∃ text values, PublicStatement.compile plan relation line.toUTF8 (some input) =
        .ok (.files text (some values)) ∧
        GoldAdmission.prepareWriter hash fuel mode text values = .ok job :=
  PublicWriter.prepareWith_iff

#print axioms prepare_iff
#print axioms writer_iff
end No.PublicAdmission
