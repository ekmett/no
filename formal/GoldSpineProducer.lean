import GoldSpineSound
import GoldSpineWriter

/- A successful graph projection fixes the original assignment and the
   exact writer input before the hash suite and random tape are chosen.
   The source-only reader has no access to the graph or the assignment. -/
namespace No.GoldSpine
open Applications (Target target valuesText)
open GoldVerifierInput (Bounded)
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

def Delivered (path : String) (input plan values : ByteArray) (mode : Mode) (hash : Suite) (tape : Bytes) :=
  ∃ proof, GoldProducer.issue hash mode plan values tape = some proof ∧
    read input mode hash proof path = true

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
  obtain ⟨job,ready,run⟩ := Option.bind_eq_some_iff.mp hit
  have eq : GoldWriterInput.prepare hash 256 mode t.text.toUTF8 full.toUTF8 = .ok job := by
    cases h : GoldWriterInput.prepare hash 256 mode t.text.toUTF8 full.toUTF8 <;>
      rw [h] at ready
    · contradiction
    · exact congrArg Except.ok (Option.some.inj ready)
  obtain ⟨_,_,s,_,_,_,parsed,_,_,_,_,pass⟩ := GoldWriterInput.verified law eq run
  cases Option.some.inj ((Utf8.roundtrip t.text).symm.trans parsed)
  exact verify_iff.mpr ⟨_,p.plan,pass⟩

namespace Projection
variable (p : Projection dag full t words)
include p

/-- The graph fixes one packed assignment before any nonce is chosen.
    CRT members use it in the order of the actual nonce tape. -/
theorem plain (src : PlainSource t.program.tape t.text) (law : NativeJoint.Xof hash) :
    ∃ d : GoldPlain.Data t.program.tape, Compare.expand t.program.tape words =
      some d.x.record.inputs ∧ d.bytes = GoldOpening.pack t.program.tape d.x.record.words [] ∧
    ∀ draws : List GoldPlain.Draw, draws.length = GoldTrial.cap t.program.tape + 1 →
      GoldPlain.Distinct t.program.tape draws →
      (∀ a ∈ draws, GoldPlain.Success hash 256 src.val d a) →
      Delivered path source.toUTF8 t.text.toUTF8 full.toUTF8 .plain hash
        (GoldPlainReceipt.concat (draws.map GoldPlain.Draw.nonce)) := by
  obtain ⟨d,expanded,packed,write⟩ :=
    GoldPlainWriter.file_ok hash 256 src.val words law p.checked
  refine ⟨d,expanded,packed,?_⟩
  intro draws count distinct good
  obtain ⟨b,emitted,receipt⟩ := write draws count distinct good
  obtain ⟨_,_,_,_,pass,_⟩ := receipt
  rw [src.property] at pass
  refine ⟨b,?_,verify_iff.mpr ⟨_,p.plan,pass⟩⟩
  let ns := draws.map GoldPlain.Draw.nonce
  have n : ns.length = GoldTrial.cap t.program.tape + 1 := by simp [ns,count]
  have room := GoldPlainReceipt.length ns
  rw [n] at room
  have parsed := p.parsed
  rw [← src.property] at parsed
  have ready := (GoldWriterInput.plain_raw hash 256 src.val parsed _ (Nat.le_of_eq room)).1
  rw [← src.property,GoldProducer.issue,ready]
  change GoldWriterInput.run (GoldWriterInput.plainJob hash 256 src.val words) _ = _
  have assignment : GoldPlainReceipt.assignment full = some words := by
    rw [p.spelling]
    exact (GoldValues.encoded t.decoded p.checked).2.2
  have found : GoldPlainReceipt.parse src.val.text full (GoldPlainReceipt.concat ns) =
      some ⟨t.program.tape,src.val,words,ns⟩ :=
    GoldPlainReceipt.parse_iff.mpr ⟨rfl,assignment,n,rfl⟩
  rw [GoldWriterInput.plain_eq _ _ _ assignment,List.take_of_length_le (Nat.le_of_eq room),
    GoldPlainReceipt.receipt,found]
  exact emitted

/-- Padded issuance consumes a prefix of the finite random tape. The
    conditions refer to draws and sampler responses, never a verifier. -/
theorem padded (src : PaddedSource t.program.tape t.text) (law : NativeJoint.Xof hash) :
    ∃ w : OrdinaryPrivacy.RecordInput t.program.tape, SingleRelease.Original w words ∧
    ∀ (tape rest : Bytes) (s : NativeProjection.Selection) (d : GoldPaddedWriter.Draws s),
      tape.length ≤ GoldPaddedStream.limit t.program.tape →
      GoldPaddedWriter.Reads d tape rest t.program.tape →
      ∀ hit : GoldPaddedWriter.Selected hash src.val w.r.words d,
        ¬ GoldPaddedWriter.Refused w d hash src.val hit →
        Delivered path source.toUTF8 t.text.toUTF8 full.toUTF8 .padded hash tape := by
  obtain ⟨w,orig,write⟩ := GoldPaddedWriter.complete hash src.val law p.checked
  refine ⟨w,orig,?_⟩
  intro tape rest s d fit draws hit ok
  obtain ⟨b,emitted,pass⟩ := write tape rest s d draws hit ok
  rw [src.property.1,src.property.2] at pass
  refine ⟨b,?_,verify_iff.mpr ⟨_,p.plan,pass⟩⟩
  have parsed := p.parsed
  rw [← src.property.1] at parsed
  obtain ⟨ready,run⟩ := GoldWriterInput.padded_stream hash src.val parsed tape fit
  rw [src.property.2] at ready
  rw [← src.property.1,GoldProducer.issue,ready]
  exact run.trans (by rw [GoldPaddedStream.exact,emitted]; rfl)

theorem established : Established source.toUTF8 path :=
  (established_iff (bounded_source t) p.built).mpr ⟨words,p.checked⟩

end Projection

noncomputable section
open NativeWorld (hashes pool)
open NativeCalls (Program Entry)
open SimulationVerify (after accepted)
open Distance (count)
set_option exponentiation.threshold 520

private theorem assignment (built : target source path = some t)
    (ok : valuesText dag source path = some full) :
    GoldWire.Assignment t.text.toUTF8 t.text t.program.tape full.toUTF8 := by
  obtain ⟨u,xs,p⟩ := projected ok
  cases Option.some.inj (p.built.symm.trans built)
  exact ⟨xs,p.parsed,p.checked⟩

private theorem delivered_eq (built : target source path = some t) (mode : Mode)
    (hash : Suite) (tape : Bytes) :
    Delivered path source.toUTF8 t.text.toUTF8 full.toUTF8 mode hash tape =
      GoldWire.Issued t.text.toUTF8 full.toUTF8 none mode hash tape := by
  simp only [Delivered,GoldWire.Issued,read_eq (bounded_source t) built]

variable (built : target source path = some t)
include built

/-- One finite ideal pool suffices for every successful graph projection
    against this source. Refusals count as failures. -/
theorem plain_rate (src : PlainSource t.program.tape t.text) :
    GoldShared.Eventually fun s h =>
      let r := GoldTrial.cap t.program.tape + 1
      let trials := GoldPlainRate.worlds r (pool s h)
      0 < trials.length ∧
      ∀ dag full, valuesText dag source path = some full →
        count trials (fun z => ¬ Delivered path source.toUTF8 t.text.toUTF8 full.toUTF8
              .plain (hashes z.2) z.1.flatten) ≤
          r * GoldSelection.misses^NativeProjection.limit * trials.length /
            (2^256)^NativeProjection.limit +
              (GoldPlainRate.pairs r + GoldPlainRate.memberLoss r) * trials.length / 2^256 := by
  obtain ⟨a,n,ready⟩ := GoldShared.plain src.val
  refine ⟨a,n,?_⟩
  intro s h larger room r trials
  have fit : Bounded t.text.toUTF8 src.val.text := by
    rw [src.property]
    exact (GoldWire.canonical t.decoded).1
  have law := GoldWire.plain_bound fit (ready larger room)
  refine ⟨law.1,?_⟩
  intro dag full ok
  simp only [delivered_eq built]
  apply law.2 none none trivial src.val.parsed
  rw [src.property]
  exact assignment built ok

/-- The same simulator, independent of the graph and its assignment,
    covers all projected witnesses. Both populations include the probe,
    its query log and the source-only verdict, even on refusal. -/
theorem padded_rate {A B : Type} (src : PaddedSource t.program.tape t.text)
    (history : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) {Q N : Nat}
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    GoldShared.Eventually fun s h =>
      ∃ space : SingleRelease.Space t.program.tape, space.support = s ∧ space.blocks = h ∧
      let worlds := pool s h
      let trials := GoldPaddedRate.population t.program.tape worlds
      let f := SimulationVerify.profile src.val before probe prior later
      let sim := SimulationDemand.ideal f.N before (after src.val probe) src.val space
      let err := GoldWriterRelease.cost history f 256
      let refuse := GoldPaddedRate.price worlds.length (2^20+68)
      ∀ dag full, valuesText dag source path = some full →
        let out := GoldWire.observations src.val before probe
          t.text.toUTF8 full.toUTF8 none space
        0 < sim.length ∧ 0 < out.length ∧ out.length = trials.length ∧
        2^256 * worlds.length * count trials
          (fun z => ¬ Delivered path source.toUTF8 t.text.toUTF8 full.toUTF8
            .padded (hashes z.1) z.2) ≤ refuse * trials.length ∧
        LateMask.Close 1 err out sim ∧
        (∀ v ∈ out, accepted v = SimulationVerify.emitted v) ∧
        ∀ v ∈ out ++ sim, ∃ hash, NativeJoint.Xof hash ∧
          v.2.2 = (after src.val probe v.1 v.2.1).run hash ∧
          accepted v = (v.2.1.map (fun b => read source.toUTF8 .padded hash b path)).getD false := by
  let f := SimulationVerify.profile src.val before probe prior later
  obtain ⟨a,n,ready⟩ := GoldShared.padded src.val history before probe src.property.2 f
  refine ⟨a,n,?_⟩
  intro s h larger room
  have fit : Bounded t.text.toUTF8 src.val.text := by
    rw [src.property.1]
    exact (GoldWire.canonical t.decoded).1
  obtain ⟨space,raw,blocks,law⟩ := GoldWire.padded_bound src.val history before probe
    src.property.2 fit (ready larger room)
  refine ⟨space,raw,blocks,?_⟩
  intro worlds trials _ sim err refuse dag full ok out
  have valid : GoldWire.Assignment t.text.toUTF8 src.val.text t.program.tape full.toUTF8 := by
    rw [src.property.1]
    exact assignment built ok
  obtain ⟨xs,parsed,checked⟩ := valid
  obtain ⟨live,reached,_,honest⟩ :=
    law none none trivial src.val.parsed ⟨xs,checked⟩
  obtain ⟨pos,len,issued,close,real⟩ := honest full.toUTF8 ⟨xs,parsed,checked⟩
  refine ⟨live,pos,len,?_,close,fun v hit => (real v hit).2,?_⟩
  · simp only [delivered_eq built]
    exact issued
  intro v hit
  have played := (List.mem_append.mp hit).elim (fun mem => (real v mem).1) (reached v)
  obtain ⟨h,law,run,seen⟩ := played
  refine ⟨h,law,run,?_⟩
  rw [funext (read_eq (bounded_source t) built .padded h)]
  exact seen

end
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

private theorem graph_bytes {h g} (hit : EventText.readGraph h dag = some g) :
    Original dag.toUTF8 dag := by
  obtain ⟨_,cells,_⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp cells
  exact ⟨⟨by rw [String.size_toUTF8]; exact (TextRecord.framed_iff.mp rows).1,
    Utf8.roundtrip dag⟩,rfl⟩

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
    ⟨source,dag,GoldSpine.bounded_source t,graph_bytes opened,rendered,ok⟩]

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
  simp only [issue_eq ok rendered,GoldSpine.Delivered]

/-- The padded observer sees the same population, including refusals,
    adaptive query logs and source-only verdicts, as in GoldSpine.padded_rate. -/
theorem observations_eq {A B : Type} (ok : valuesText dag source path = some full)
    (built : target source path = some t) (src : GoldShared.PaddedSource t.program.tape t.text)
    (before : NativeCalls.Program B)
    (probe : List NativeCalls.Entry × B → RawPrivacy.Observer A)
    (space : SingleRelease.Space t.program.tape) :
    ((GoldPaddedRate.population t.program.tape space.suites).map fun z =>
      let h := NativeWorld.hashes z.1
      let first := before.run h
      let out := issue h .padded path source.toUTF8 dag.toUTF8 z.2
      let result := (SimulationVerify.after src.val probe first out).run h
      (first,out,result.1,result.2.1,
        (out.map (fun b => GoldSpine.read source.toUTF8 .padded h b path)).getD false)) =
    GoldWire.observations src.val before probe t.text.toUTF8 full.toUTF8 none space := by
  have rendered : planText source path = some t.text := by simp [planText,built]
  simp only [GoldWire.observations,issue_eq ok rendered,
    GoldSpine.read_eq (GoldSpine.bounded_source t) built]
  rfl

#print axioms prepare_eq
#print axioms issue_eq
#print axioms verified
#print axioms delivered_iff
#print axioms observations_eq
end No.GoldSpineWriter
