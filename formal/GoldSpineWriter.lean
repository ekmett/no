import GoldSpine

/- A checked graph supplies the assignment for the same target the
   source-only reader builds. The source path selects syntax. The graph
   is always a raw NO-LF-1 table, with the same 256 KiB bound. -/
namespace No.GoldSpineWriter
open NativeFri (Suite)
open GoldProtocol (Mode)
open Encoding (Bytes)
open GoldWriterInput (Job)
open Applications (planText valuesText)
open GoldSpine (Original)

abbrev graphLimit := GoldWriterInput.planLimit

def project (path : String) (input graph : ByteArray) : Option (String × String) := do
  let source ← GoldSpine.decode input
  let dag ← GoldSpine.decode graph
  let t ← Applications.target source path
  return (t.text,← t.record dag)

def prepare (hash : Suite) (fuel : Nat) (mode : Mode) (path : String)
    (input graph : ByteArray) : Except String Job :=
  match project path input graph with
  | none => .error "invalid or unsupported LF source or proof graph"
  | some (text,full) => GoldWriterInput.prepare hash fuel mode text.toUTF8 full.toUTF8

def issue (hash : Suite) (mode : Mode) (path : String) (input graph : ByteArray)
    (tape : Bytes) : Option Bytes :=
  (prepare hash 256 mode path input graph).toOption.bind fun job => GoldWriterInput.run job tape

theorem project_iff {path text full : String} {input graph : ByteArray} :
    project path input graph = some (text,full) ↔
      ∃ source dag, Original input source ∧ Original graph dag ∧
        planText source path = some text ∧ valuesText dag source path = some full := by
  simp only [project,GoldSpine.decode_iff,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨src,original,d,raw,t,built,_,opened,rfl,rfl⟩
    exact ⟨src,d,original,raw,by simp [planText,built],by simp [valuesText,built,opened]⟩
  · rintro ⟨src,d,original,raw,plan,read⟩
    obtain ⟨t,built,e⟩ := Option.bind_eq_some_iff.mp plan
    cases e
    exact ⟨src,original,d,raw,t,built,_,by simpa [valuesText,built] using read,rfl,rfl⟩

#print axioms project_iff
end No.GoldSpineWriter
