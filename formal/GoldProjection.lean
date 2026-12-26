import GoldBytes
import EventText

/- Once the source reader fixes a decoded plan and the graph reader
   supplies its checked assignment, issuance and both rate bounds
   depend only on these bytes. Refusals are included in the counts. -/
namespace No.GoldProjection
open Encoding (Bytes)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldShared (PlainSource PaddedSource)
open GoldVerifierInput (Bounded)
open NativeWorld (hashes pool)
open NativeCalls (Program Entry)
open SimulationVerify (after accepted)
open Distance (count)

abbrev Reader := Mode → Suite → Bytes → Bool

def Delivered (read : Reader) (plan values : ByteArray) (mode : Mode) (hash : Suite) (tape : Bytes) :=
  ∃ proof, GoldProducer.issue hash mode plan values tape = some proof ∧ read mode hash proof = true

structure Public (P : Record.Plan) (text : String) (read : Reader) : Prop where
  decoded : TextRecord.decodePlan text = some P
  verdict : ∀ m h b, read m h b = GoldWire.read text.toUTF8 none m h b

theorem graph_bytes {h g dag} (hit : EventText.readGraph h dag = some g) :
    Bounded dag.toUTF8 dag := by
  obtain ⟨_,cells,_⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,rows,_⟩ := Option.bind_eq_some_iff.mp cells
  exact ⟨by rw [String.size_toUTF8]; exact (TextRecord.framed_iff.mp rows).1,
    Utf8.roundtrip dag⟩

variable {P : Record.Plan} {text full : String} {read : Reader} {hash : Suite}
    {words : List Nat}

namespace Public
variable (pub : Public P text read)
include pub

private theorem accepts {mode : Mode} {proof : Bytes}
    (ok : GoldCRTReader.verify hash 256 mode text proof = true) : read mode hash proof = true := by
  rw [pub.verdict,GoldWire.verdict (rel := none) (q := none) (GoldWire.canonical pub.decoded).1 trivial]
  exact ok

theorem issued {mode : Mode} {tape proof : Bytes} {values : ByteArray}
    (law : NativeJoint.Xof hash)
    (hit : GoldProducer.issue hash mode text.toUTF8 values tape = some proof) :
    read mode hash proof = true := by
  obtain ⟨job,ready,run⟩ := Option.bind_eq_some_iff.mp hit
  have eq : GoldWriterInput.prepare hash 256 mode text.toUTF8 values = .ok job := by
    cases h : GoldWriterInput.prepare hash 256 mode text.toUTF8 values <;>
      rw [h] at ready
    · contradiction
    · exact congrArg Except.ok (Option.some.inj ready)
  obtain ⟨_,_,s,_,_,_,parsed,_,_,_,_,pass⟩ := GoldWriterInput.verified law eq run
  cases Option.some.inj ((Utf8.roundtrip text).symm.trans parsed)
  exact pub.accepts pass

private theorem delivered_eq (mode : Mode) (hash : Suite) (tape : Bytes) :
    Delivered read text.toUTF8 full.toUTF8 mode hash tape =
      GoldWire.Issued text.toUTF8 full.toUTF8 none mode hash tape := by
  simp only [Delivered,GoldWire.Issued,pub.verdict]

end Public

-- The graph fixes the packed assignment before the first nonce draw.
abbrev Plain (read : Reader) (full : String) (words : List Nat)
    (src : PlainSource P text) (hash : Suite) : Prop :=
    ∃ d : GoldPlain.Data P, Compare.expand P words =
      some d.x.record.inputs ∧ d.bytes = GoldOpening.pack P d.x.record.words [] ∧
    ∀ draws : List GoldPlain.Draw, draws.length = GoldTrial.cap P + 1 →
      GoldPlain.Distinct P draws →
      (∀ a ∈ draws, GoldPlain.Success hash 256 src.val d a) →
      Delivered read text.toUTF8 full.toUTF8 .plain hash
        (GoldPlainReceipt.concat (draws.map GoldPlain.Draw.nonce))

theorem Public.plain (pub : Public P text read) (checked : Record.check P words = true)
    (parsed : GoldWriterInput.parse text.toUTF8 full.toUTF8 = .ok (text,words))
    (src : PlainSource P text) (law : NativeJoint.Xof hash) : Plain read full words src hash := by
  obtain ⟨d,expanded,packed,write⟩ :=
    GoldPlainWriter.file_ok hash 256 src.val words law checked
  refine ⟨d,expanded,packed,?_⟩
  intro draws count distinct good
  obtain ⟨b,emitted,receipt⟩ := write draws count distinct good
  obtain ⟨_,_,_,_,pass,_⟩ := receipt
  rw [src.property] at pass
  refine ⟨b,?_,pub.accepts pass⟩
  let ns := draws.map GoldPlain.Draw.nonce
  have n : ns.length = GoldTrial.cap P + 1 := by simp [ns,count]
  have room := GoldPlainReceipt.length ns
  rw [n] at room
  rw [← src.property] at parsed
  have ready := (GoldWriterInput.plain_raw hash 256 src.val parsed _ (Nat.le_of_eq room)).1
  rw [← src.property,GoldProducer.issue,ready]
  change GoldWriterInput.run (GoldWriterInput.plainJob hash 256 src.val words) _ = _
  obtain ⟨record,decoded,assignment⟩ := (GoldWriterInput.parse_iff.mp parsed).2.2.2
  cases Option.some.inj (decoded.symm.trans (Utf8.roundtrip full))
  have found : GoldPlainReceipt.parse src.val.text full (GoldPlainReceipt.concat ns) =
      some ⟨P,src.val,words,ns⟩ :=
    GoldPlainReceipt.parse_iff.mpr ⟨rfl,assignment,n,rfl⟩
  rw [GoldWriterInput.plain_eq _ _ _ assignment,List.take_of_length_le (Nat.le_of_eq room),
    GoldPlainReceipt.receipt,found]
  exact emitted

-- The finite tape may have a suffix left over after padded issuance.
abbrev Padded (read : Reader) (full : String) (words : List Nat)
    (src : PaddedSource P text) (hash : Suite) : Prop :=
    ∃ w : OrdinaryPrivacy.RecordInput P, SingleRelease.Original w words ∧
    ∀ (tape rest : Bytes) (s : NativeProjection.Selection) (d : GoldPaddedWriter.Draws s),
      tape.length ≤ GoldPaddedStream.limit P →
      GoldPaddedWriter.Reads d tape rest P →
      ∀ hit : GoldPaddedWriter.Selected hash src.val w.r.words d,
        ¬ GoldPaddedWriter.Refused w d hash src.val hit →
        Delivered read text.toUTF8 full.toUTF8 .padded hash tape

theorem Public.padded (pub : Public P text read) (checked : Record.check P words = true)
    (parsed : GoldWriterInput.parse text.toUTF8 full.toUTF8 = .ok (text,words))
    (src : PaddedSource P text) (law : NativeJoint.Xof hash) : Padded read full words src hash := by
  obtain ⟨w,orig,write⟩ := GoldPaddedWriter.complete hash src.val law checked
  refine ⟨w,orig,?_⟩
  intro tape rest s d fit draws hit ok
  obtain ⟨b,emitted,pass⟩ := write tape rest s d draws hit ok
  rw [src.property.1,src.property.2] at pass
  refine ⟨b,?_,pub.accepts pass⟩
  rw [← src.property.1] at parsed
  obtain ⟨ready,run⟩ := GoldWriterInput.padded_stream hash src.val parsed tape fit
  rw [src.property.2] at ready
  rw [← src.property.1,GoldProducer.issue,ready]
  exact run.trans (by rw [GoldPaddedStream.exact,emitted]; rfl)

noncomputable section
set_option exponentiation.threshold 520
variable {values : String → Option String} (pub : Public P text read)
    (assignment : ∀ {dag full}, values dag = some full →
      GoldWire.Assignment text.toUTF8 text P full.toUTF8)

abbrev PlainRate (read : Reader) (values : String → Option String)
    (P : Record.Plan) (text : String) : Prop :=
    GoldShared.Eventually fun s h =>
      let r := GoldTrial.cap P + 1
      let trials := GoldPlainRate.worlds r (pool s h)
      0 < trials.length ∧
      ∀ dag full, values dag = some full →
        count trials (fun z => ¬ Delivered read text.toUTF8 full.toUTF8
              .plain (hashes z.2) z.1.flatten) ≤
          r * GoldSelection.misses^NativeProjection.limit * trials.length /
            (2^256)^NativeProjection.limit +
              (GoldPlainRate.pairs r + GoldPlainRate.memberLoss r) * trials.length / 2^256

include pub assignment in
theorem Public.plain_rate (src : PlainSource P text) :
    PlainRate read values P text := by
  obtain ⟨a,n,ready⟩ := GoldShared.plain src.val
  refine ⟨a,n,?_⟩
  intro s h larger room r trials
  have fit : Bounded text.toUTF8 src.val.text := by
    rw [src.property]
    exact (GoldWire.canonical pub.decoded).1
  have law := GoldWire.plain_bound fit (ready larger room)
  refine ⟨law.1,?_⟩
  intro dag full ok
  simp only [pub.delivered_eq]
  apply law.2 none none trivial src.val.parsed
  rw [src.property]
  exact assignment ok

-- One simulator covers every projected graph. Its population and the
-- real population both retain the probe, log and public verdict.
abbrev PaddedRate (read : Reader) (values : String → Option String)
    {A B : Type} (src : PaddedSource P text)
    (history : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) {Q N : Nat}
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) : Prop :=
    GoldShared.Eventually fun s h =>
      ∃ space : SingleRelease.Space P, space.support = s ∧ space.blocks = h ∧
      let worlds := pool s h
      let trials := GoldPaddedRate.population P worlds
      let f := SimulationVerify.profile src.val before probe prior later
      let sim := SimulationDemand.ideal f.N before (after src.val probe) src.val space
      let err := GoldWriterRelease.cost history f 256
      let refuse := GoldPaddedRate.price worlds.length (2^20+68)
      ∀ dag full, values dag = some full →
        let out := GoldWire.observations src.val before probe
          text.toUTF8 full.toUTF8 none space
        0 < sim.length ∧ 0 < out.length ∧ out.length = trials.length ∧
        2^256 * worlds.length * count trials
          (fun z => ¬ Delivered read text.toUTF8 full.toUTF8
            .padded (hashes z.1) z.2) ≤ refuse * trials.length ∧
        LateMask.Close 1 err out sim ∧
        (∀ v ∈ out, accepted v = SimulationVerify.emitted v) ∧
        ∀ v ∈ out ++ sim, ∃ hash, NativeJoint.Xof hash ∧
          v.2.2 = (after src.val probe v.1 v.2.1).run hash ∧
          accepted v = (v.2.1.map (fun b => read .padded hash b)).getD false

include pub assignment in
theorem Public.padded_rate {A B : Type} (src : PaddedSource P text)
    (history : List Bytes) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) {Q N : Nat}
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    PaddedRate read values src history before probe prior later := by
  let f := SimulationVerify.profile src.val before probe prior later
  obtain ⟨a,n,ready⟩ := GoldShared.padded src.val history before probe src.property.2 f
  refine ⟨a,n,?_⟩
  intro s h larger room
  have fit : Bounded text.toUTF8 src.val.text := by
    rw [src.property.1]
    exact (GoldWire.canonical pub.decoded).1
  obtain ⟨space,raw,blocks,law⟩ := GoldWire.padded_bound src.val history before probe
    src.property.2 fit (ready larger room)
  refine ⟨space,raw,blocks,?_⟩
  intro worlds trials _ sim err refuse dag full ok out
  have valid : GoldWire.Assignment text.toUTF8 src.val.text P full.toUTF8 := by
    rw [src.property.1]
    exact assignment ok
  obtain ⟨xs,parsed,checked⟩ := valid
  obtain ⟨live,reached,_,honest⟩ :=
    law none none trivial src.val.parsed ⟨xs,checked⟩
  obtain ⟨pos,len,issued,close,real⟩ := honest full.toUTF8 ⟨xs,parsed,checked⟩
  refine ⟨live,pos,len,?_,close,fun v hit => (real v hit).2,?_⟩
  · simp only [pub.delivered_eq]
    exact issued
  intro v hit
  have played := (List.mem_append.mp hit).elim (fun mem => (real v mem).1) (reached v)
  obtain ⟨h,law,run,seen⟩ := played
  refine ⟨h,law,run,?_⟩
  rw [funext (pub.verdict .padded h)]
  exact seen

end

-- The observer's first stage precedes issuance. Its second stage sees
-- the actual output of the writer, including a possible refusal.
noncomputable abbrev Observations {A B : Type} (read : Reader) (issue : Suite → Bytes → Option Bytes)
    (src : PaddedSource P text) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) (space : SingleRelease.Space P) :=
    ((GoldPaddedRate.population P space.suites).map fun z =>
      let h := NativeWorld.hashes z.1
      let first := before.run h
      let out := issue h z.2
      let result := (SimulationVerify.after src.val probe first out).run h
      (first,out,result.1,result.2.1,
        (out.map (fun b => read .padded h b)).getD false))

theorem Public.observations_eq {A B : Type} (pub : Public P text read)
    {issue : Suite → Bytes → Option Bytes} (same : ∀ h tape,
      issue h tape = GoldProducer.issue h .padded text.toUTF8 full.toUTF8 tape)
    (src : PaddedSource P text) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) (space : SingleRelease.Space P) :
    Observations read issue src before probe space =
      GoldWire.observations src.val before probe text.toUTF8 full.toUTF8 none space := by
  simp only [Observations,GoldWire.observations,same,pub.verdict]
  rfl

#print axioms graph_bytes
#print axioms Public.issued
#print axioms Public.plain
#print axioms Public.padded
#print axioms Public.plain_rate
#print axioms Public.padded_rate
#print axioms Public.observations_eq
end No.GoldProjection
