import GoldModules
import GoldSpine

/- The snapshot alone selects the public plan. The only private input
   to projection is a bounded, byte-exact global NO-LF-1 graph. -/
namespace No.GoldModulesWriter
open EventText.ModuleSnapshot (Snapshot)
open NativeFri (Suite)
open GoldProtocol (Mode)
open Encoding (Bytes)
open GoldWriterInput (Job)
open ModuleApplications (planText valuesText)
open GoldSpine (Original)

abbrev graphLimit := GoldWriterInput.planLimit

def project (snap : Snapshot) (graph : ByteArray) : Option (String × String) := do
  let dag ← GoldSpine.decode graph
  let t ← ModuleApplications.target snap
  return (t.text,← t.record dag)

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (snap : Snapshot)
    (graph : ByteArray) : Except String Job :=
  match project snap graph with
  | none => .error "invalid or unsupported LF module snapshot or proof graph"
  | some (text,full) => GoldWriterInput.prepare hash fuel mode text.toUTF8 full.toUTF8

def issue (hash : Suite) (mode : Mode) (snap : Snapshot) (graph : ByteArray)
    (tape : Bytes) : Option Bytes :=
  (prepare hash 256 mode snap graph).toOption.bind fun job => GoldWriterInput.run job tape

theorem project_iff {snap : Snapshot} {text full : String} {graph : ByteArray} :
    project snap graph = some (text,full) ↔
      ∃ dag, Original graph dag ∧
        planText snap = some text ∧ valuesText dag snap = some full := by
  simp only [project,GoldSpine.decode_iff,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨d,raw,t,built,_,opened,rfl,rfl⟩
    exact ⟨d,raw,by simp [planText,built],by simp [valuesText,built,opened]⟩
  · rintro ⟨d,raw,plan,read⟩
    obtain ⟨t,built,rfl⟩ := Option.map_eq_some_iff.mp plan
    exact ⟨d,raw,t,built,_,by simpa [valuesText,built] using read,rfl,rfl⟩

#print axioms project_iff
end No.GoldModulesWriter
