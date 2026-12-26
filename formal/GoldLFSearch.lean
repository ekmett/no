import GoldLFAdmission
import RefinedSourceSolve

/- The source-only producer passes a checked solution directly to the
   existing writer. No graph reader or verifier calls this search. -/
namespace No.GoldLFSearch
set_option autoImplicit false
open GoldLFAdmission (Source)
open RefinedSourceSolve (solve Failure Solution)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (Job)
open Encoding (Bytes)

def writer (hash : Suite) (mode : Mode) : Source → Except String Job
  | .file .. => .error Failure.unsupported.message
  | .modules snap =>
    match solve snap with
    | .error reason => .error reason.message
    | .ok s => GoldAdmission.prepareWriter hash 256 mode s.t.text.toUTF8 s.text.toUTF8

def issue (hash : Suite) (mode : Mode) (source : Source) (tape : Bytes) : Option Bytes :=
  (writer hash mode source).toOption.bind fun job => GoldWriterInput.run job tape

variable {snap : EventText.ModuleSnapshot.Snapshot} {reason : Failure} {s : Solution snap}
    (hash : Suite) (mode : Mode)

theorem refused (miss : solve snap = .error reason) :
    writer hash mode (.modules snap) = .error reason.message ∧
    ∀ tape, issue hash mode (.modules snap) tape = none := by
  rw [writer,miss]
  exact ⟨rfl,fun _ => by rw [issue,writer,miss]; rfl⟩

theorem writer_eq (found : solve snap = .ok s) :
    writer hash mode (.modules snap) =
      GoldAdmission.prepareWriter hash 256 mode s.t.text.toUTF8 (GoldValues.encode s.words) := by
  rw [writer,found]
  rfl

#print axioms refused
#print axioms writer_eq
end No.GoldLFSearch
