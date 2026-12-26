import GoldLFAdmission
import LFRelativeSearch
import ModuleSearch

/- The source-only producer passes a checked solution directly to the
   existing writer. No graph reader or verifier calls this search. -/
namespace No.GoldLFSearch
set_option autoImplicit false
open GoldLFAdmission (Source)
open ModuleSearch (solve Solution)
open RefinedSourceSolve (Failure)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (Job)
open Encoding (Bytes)

def writer (hash : Suite) (mode : Mode) : Source → Except String Job
  | .file path input =>
    match GoldSpine.decode input with
    | none => .error LFRelativeSearch.Failure.unsupported.message
    | some raw =>
      match LFRelativeSearch.solve path raw with
      | .error reason => .error reason.message
      | .ok s => GoldAdmission.prepareWriter hash 256 mode s.t.text.toUTF8 s.text.toUTF8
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

variable {path src : String} {bytes : ByteArray} {s : LFRelativeSearch.Solution path src}

theorem relative_writer_eq (raw : GoldSpine.Original bytes src)
    (found : LFRelativeSearch.solve path src = .ok s) :
    writer hash mode (.file path bytes) =
      GoldAdmission.prepareWriter hash 256 mode s.t.text.toUTF8 (GoldValues.encode s.words) := by
  simp only [writer,GoldSpine.decode_iff.mpr raw,found]
  rfl

theorem relative_refused {why : LFRelativeSearch.Failure} (raw : GoldSpine.Original bytes src)
    (miss : LFRelativeSearch.solve path src = .error why) :
    writer hash mode (.file path bytes) = .error why.message ∧
      ∀ tape, issue hash mode (.file path bytes) tape = none := by
  simp only [writer,GoldSpine.decode_iff.mpr raw,miss]
  exact ⟨trivial,fun _ => by simp only [issue,writer,GoldSpine.decode_iff.mpr raw,miss]; rfl⟩

#print axioms relative_writer_eq
#print axioms relative_refused
#print axioms refused
#print axioms writer_eq
end No.GoldLFSearch
