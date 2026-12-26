import GoldAdmission
import GoldModulesWriter
import GoldSpineWriter

/- The public source determines both the LF claim and the arithmetic
   statement. Graphs supply assignments only for the writer. -/
namespace No.GoldLFAdmission
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open GoldModules (Claim)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldVerifierInput (Read)
open GoldWriterInput (Job)
open Encoding (Bytes)

inductive Source where
  | file (path : String) (input : ByteArray)
  | modules (snap : Snapshot)

def compile : Source → Option (Claim × String)
  | .file path input => (GoldSpine.plan input path).map (.relative, ·)
  | .modules snap => (ModuleApplications.target snap).map fun t => (GoldModules.classify t,t.text)

def project : Source → ByteArray → Option (String × String)
  | .file path input => GoldSpineWriter.project path input
  | .modules snap => GoldModulesWriter.project snap

private def invalid (s : Source) (writing : Bool) :=
  match s,writing with
  | .file .., false => "invalid, unsupported or oversized application source"
  | .modules .., false => "invalid, unsupported or oversized application modules"
  | .file .., true => "invalid or unsupported LF source or proof graph"
  | .modules .., true => "invalid or unsupported LF module snapshot or proof graph"

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (s : Source) :
    Except String (Claim × Read) :=
  match compile s with
  | none => .error (invalid s false)
  | some (claim,text) => .ok (claim,GoldAdmission.prepareReader hash fuel mode text)

def writer (hash : Suite) (fuel : Nat) (mode : Mode) (s : Source) (graph : ByteArray) :
    Except String Job :=
  match project s graph with
  | none => .error (invalid s true)
  | some (text,full) => GoldAdmission.prepareWriter hash fuel mode text.toUTF8 full.toUTF8

def read (s : Source) (mode : Mode) (hash : Suite) (proof : Bytes) : Bool :=
  match prepare hash 256 mode s with
  | .error _ => false
  | .ok (_,reader) => reader.run proof

def issue (hash : Suite) (mode : Mode) (s : Source) (graph : ByteArray) (tape : Bytes) :
    Option Bytes :=
  (writer hash 256 mode s graph).toOption.bind fun job => GoldWriterInput.run job tape

variable {s : Source} {graph : ByteArray} {claim : Claim} {text full : String}
    {hash : Suite} {mode : Mode} {reader : Read} {fuel : Nat}

theorem associated (h : project s graph = some (text,full)) :
    ∃ claim, compile s = some (claim,text) := by
  cases s with
  | file path input =>
    obtain ⟨source,_,original,_,plan,_⟩ := GoldSpineWriter.project_iff.mp h
    exact ⟨.relative, by simp [compile,GoldSpine.plan,GoldSpine.decode_iff.mpr original,
      Applications.planFile,plan]⟩
  | modules snap =>
    obtain ⟨_,_,plan,_⟩ := GoldModulesWriter.project_iff.mp h
    obtain ⟨t,built,rfl⟩ := GoldModules.plan_iff.mp plan
    exact ⟨GoldModules.classify t,by simp [compile,built]⟩

theorem prepare_iff :
    prepare hash fuel mode s = .ok (claim,reader) ↔
      ∃ text, compile s = some (claim,text) ∧ reader = GoldAdmission.prepareReader hash fuel mode text := by
  unfold prepare
  cases compile s with
  | none => simp
  | some pair => obtain ⟨c,t⟩ := pair; simp [eq_comm,and_assoc]

theorem read_eq (ok : compile s = some (claim,text)) (mode : Mode) (hash : Suite) (proof : Bytes) :
    read s mode hash proof = (GoldAdmission.prepareReader hash 256 mode text).run proof := by
  rw [read,prepare,ok]

theorem issue_eq (ok : project s graph = some (text,full)) (hash : Suite) (mode : Mode) (tape : Bytes) :
    issue hash mode s graph tape = GoldAdmission.issue hash mode text.toUTF8 full.toUTF8 tape := by
  rw [issue,writer,ok]
  rfl

theorem project_none (no : project s graph = none) (hash : Suite) (mode : Mode) (tape : Bytes) :
    issue hash mode s graph tape = none := by
  rw [issue,writer,no]
  rfl

#print axioms associated
#print axioms prepare_iff
#print axioms read_eq
#print axioms issue_eq
#print axioms project_none
end No.GoldLFAdmission
