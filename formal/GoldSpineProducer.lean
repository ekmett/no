import GoldProjection
import GoldSpineSound
import GoldSpineWriter

/- A successful graph projection fixes the original assignment and the
   exact writer input before the hash suite and random tape are chosen.
   The source-only reader has no access to the graph or the assignment. -/
namespace No.GoldSpine
open Applications (Target target valuesText)
open Encoding (Bytes)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldShared (PlainSource PaddedSource)

variable {source dag full path : String} {t : Target source path} {words : List Nat}

structure Projection (dag full : String) (t : Target source path) (words : List Nat) : Prop where
  built : target source path = some t
  plan : GoldSpine.plan source.toUTF8 path = some t.text
  linked : Applications.linkText source t.text full (some dag) path = true
  original : ∃ g xs, EventText.readGraph t.header dag = some g ∧
    Record.prepare t.program.tape words = some xs ∧
    t.program.Reads g (Record.values xs) ∧ t.program.Annotated g (Record.values xs) ∧
    t.program.Valid (Record.values xs)
  spelling : full = GoldValues.render words
  checked : Record.check t.program.tape words = true
  parsed : GoldWriterInput.parse t.text.toUTF8 full.toUTF8 = .ok (t.text,words)
  size : full.toUTF8.size ≤ 638984

theorem projected (ok : valuesText dag source path = some full) :
    ∃ t : Target source path, ∃ words, Projection dag full t words := by
  simp [valuesText,Target.record,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨t,built,g,graph,o,opened,read,rfl⟩ := ok
  have fit := (GoldWire.canonical t.decoded).1
  exact ⟨t,o.words,built,plan_iff.mpr ⟨source,bounded_source t,t,built,rfl⟩,
    Applications.graph_iff.mpr ⟨t,built,rfl,g,graph,o,opened,read⟩,
    ⟨g,o.xs,graph,o.ready,o.origin,t.program.annotation opened,
      t.program.sound o.ready o.checked⟩,
    rfl,o.checked,GoldValues.accepted fit.1 fit.2 t.decoded o.checked,
    (GoldValues.encoded t.decoded o.checked).1⟩

abbrev Delivered (path : String) (input : ByteArray) :=
  GoldProjection.Delivered (fun m h b => read input m h b path)

private theorem publicPlan (built : target source path = some t) :
    GoldProjection.Public t.program.tape t.text (fun m h b => read source.toUTF8 m h b path) :=
  ⟨t.decoded,read_eq (bounded_source t) built⟩

variable {hash : Suite}

/-- No support assumption is needed to check a proof the writer actually returned. -/
theorem issued (ok : valuesText dag source path = some full) {text : String}
    (rendered : Applications.planText source path = some text) {mode : Mode} {tape proof : Bytes}
    (law : NativeJoint.Xof hash)
    (hit : GoldProducer.issue hash mode text.toUTF8 full.toUTF8 tape = some proof) :
    read source.toUTF8 mode hash proof path = true := by
  obtain ⟨t,_,p⟩ := projected ok
  simp [Applications.planText,p.built] at rendered
  subst text
  exact (publicPlan p.built).issued law hit

namespace Projection
variable (p : Projection dag full t words)
include p

theorem plain (src : PlainSource t.program.tape t.text) (law : NativeJoint.Xof hash) :
    GoldProjection.Plain (fun m h b => read source.toUTF8 m h b path) full words src hash :=
  (publicPlan p.built).plain p.checked p.parsed src law

theorem padded (src : PaddedSource t.program.tape t.text) (law : NativeJoint.Xof hash) :
    GoldProjection.Padded (fun m h b => read source.toUTF8 m h b path) full words src hash :=
  (publicPlan p.built).padded p.checked p.parsed src law

theorem established : Established source.toUTF8 path :=
  (established_iff (bounded_source t) p.built).mpr ⟨words,p.checked⟩

end Projection

private theorem assignment (built : target source path = some t)
    (ok : valuesText dag source path = some full) :
    GoldWire.Assignment t.text.toUTF8 t.text t.program.tape full.toUTF8 := by
  obtain ⟨u,xs,p⟩ := projected ok
  cases Option.some.inj (p.built.symm.trans built)
  exact ⟨xs,p.parsed,p.checked⟩

variable (built : target source path = some t)
include built

theorem plain_rate (src : PlainSource t.program.tape t.text) :
    GoldProjection.PlainRate (fun m h b => read source.toUTF8 m h b path)
      (fun dag => valuesText dag source path) t.program.tape t.text :=
  (publicPlan built).plain_rate (assignment built) src

theorem padded_rate {A B : Type} (src : PaddedSource t.program.tape t.text)
    (history : List Bytes) (before : NativeCalls.Program B)
    (probe : List NativeCalls.Entry × B → RawPrivacy.Observer A) {Q N : Nat}
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    GoldProjection.PaddedRate (fun m h b => read source.toUTF8 m h b path)
      (fun dag => valuesText dag source path) src history before probe prior later :=
  (publicPlan built).padded_rate (assignment built) src history before probe prior later

#print axioms projected
#print axioms issued
#print axioms Projection.plain
#print axioms Projection.padded
#print axioms Projection.established
#print axioms plain_rate
#print axioms padded_rate
end No.GoldSpine

namespace No.GoldSpineWriter
open Applications (Target target valuesText planText)
open GoldSpine (Original Projection)
open NativeFri (Suite)
open GoldProtocol (Mode)
open Encoding (Bytes)

variable {path source dag text full : String} {input graph : ByteArray}
    {hash : Suite} {mode : Mode} {tape proof : Bytes} {t : Target source path}

/-- Both size bounds and exact UTF-8 round trips follow from the checked
    projection. Preparation needs no new premise about the private input. -/
theorem prepare_eq (ok : valuesText dag source path = some full)
    (rendered : planText source path = some text)
    (hash : Suite) (fuel : Nat) (mode : Mode) :
    prepare hash fuel mode path source.toUTF8 dag.toUTF8 =
      GoldWriterInput.prepare hash fuel mode text.toUTF8 full.toUTF8 := by
  obtain ⟨t,_,p⟩ := GoldSpine.projected ok
  obtain ⟨_,_,opened,_⟩ := p.original
  rw [prepare,project_iff.mpr
    ⟨source,dag,GoldSpine.bounded_source t,⟨GoldProjection.graph_bytes opened,rfl⟩,rendered,ok⟩]

/-- Every tape, even a short or refusing one, produces exactly the
    result of preparing the canonical plan and full assignment files. -/
theorem issue_eq (ok : valuesText dag source path = some full)
    (rendered : planText source path = some text)
    (hash : Suite) (mode : Mode) (tape : Bytes) :
    issue hash mode path source.toUTF8 dag.toUTF8 tape =
      GoldProducer.issue hash mode text.toUTF8 full.toUTF8 tape := by
  rw [issue,prepare_eq ok rendered]
  rfl

/-- The public reader receives only source and proof. Attribution to the
    exact checked graph is an internal guarantee of an honest issuance. -/
theorem verified (law : NativeJoint.Xof hash)
    (hit : issue hash mode path input graph tape = some proof) :
    GoldSpine.read input mode hash proof path = true ∧
    ∃ source dag, Original input source ∧ Original graph dag ∧
      ∃ t : Target source path, ∃ full words, Projection dag full t words ∧
        valuesText dag source path = some full ∧
        GoldProducer.issue hash mode t.text.toUTF8 full.toUTF8 tape = some proof := by
  cases made : project path input graph with
  | none => simp [issue,prepare,made,Except.toOption] at hit
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨source,dag,original,raw,plan,ok⟩ := project_iff.mp made
    obtain ⟨t,words,p⟩ := GoldSpine.projected ok
    rw [← original.2,← raw.2,issue_eq ok plan] at hit
    refine ⟨?_,source,dag,original,raw,t,full,words,p,ok,?_⟩
    · rw [← original.2]
      exact GoldSpine.issued ok plan law hit
    · simp [planText,p.built] at plan
      rw [plan]
      exact hit

theorem delivered_iff (ok : valuesText dag source path = some full)
    (built : target source path = some t) (mode : Mode) (hash : Suite) (tape : Bytes) :
    (∃ proof, issue hash mode path source.toUTF8 dag.toUTF8 tape = some proof ∧
      GoldSpine.read source.toUTF8 mode hash proof path = true) ↔
      GoldSpine.Delivered path source.toUTF8 t.text.toUTF8 full.toUTF8 mode hash tape := by
  have rendered : planText source path = some t.text := by simp [planText,built]
  simp only [issue_eq ok rendered,GoldSpine.Delivered,GoldProjection.Delivered]

/-- The padded observer sees the same population, including refusals,
    adaptive query logs and source-only verdicts, as in GoldSpine.padded_rate. -/
theorem observations_eq {A B : Type} (ok : valuesText dag source path = some full)
    (built : target source path = some t) (src : GoldShared.PaddedSource t.program.tape t.text)
    (before : NativeCalls.Program B)
    (probe : List NativeCalls.Entry × B → RawPrivacy.Observer A)
    (space : SingleRelease.Space t.program.tape) :
    GoldProjection.Observations (fun m h b => GoldSpine.read source.toUTF8 m h b path)
      (fun h => issue h .padded path source.toUTF8 dag.toUTF8) src before probe space =
    GoldWire.observations src.val before probe t.text.toUTF8 full.toUTF8 none space := by
  have rendered : planText source path = some t.text := by simp [planText,built]
  exact (GoldSpine.publicPlan built).observations_eq
    (fun h => issue_eq ok rendered h .padded) src before probe space

#print axioms prepare_eq
#print axioms issue_eq
#print axioms verified
#print axioms delivered_iff
#print axioms observations_eq
end No.GoldSpineWriter
