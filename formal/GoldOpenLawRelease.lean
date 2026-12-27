import GoldSequenceSound
import GoldComparisonSound
import GoldPermutationSound
import GoldOpenLawAdmission
import GoldAdmissionStream

/- The source fixes one physical padded statement. Both request forms
   use the actual dispatched handle jobs. The witness record is only an
   index into the existing stream theorem. -/
namespace No.GoldOpenLaw
set_option autoImplicit false
noncomputable section
open Encoding (Bytes)
open EventText.ModuleSnapshot (Snapshot)
open NativeCalls (Program Entry)
open GoldAdmissionStream (Prepared)
open GoldSpineDispatch (choose picked)
open SimulationVerify (after)
variable {snap : Snapshot} {src : GoldLFAdmission.Source}

private def statementCase {text : String} {tape : Record.Plan}
    (decoded : TextRecord.decodePlan text = some tape)
    (selected : ∃ r, GoldAdmission.select .padded text = some r) :
    GoldAdmissionBatch.Case :=
  ⟨text.toUTF8,none,text,none,selected.choose,(GoldWire.canonical decoded).1,
    trivial,selected.choose_spec,.inr rfl,selected.choose.parsed⟩

def writeSource (src : GoldLFAdmission.Source) (request : Option ByteArray) :=
  fun h => (choose src).writer h .padded request

def readSource (src : GoldLFAdmission.Source) :=
  fun h => ((choose src).prepare h .padded).map Prod.snd

private theorem prepared_record {text : String} {tape : Record.Plan}
    (decoded : TextRecord.decodePlan text = some tape)
    (selected : ∃ r, GoldAdmission.select .padded text = some r)
    {request : Option ByteArray} {ws : List Nat} (checked : Record.check tape ws)
    (job : ∀ h, writeSource src request h =
      GoldAdmission.prepareWriter h 256 .padded text.toUTF8 (GoldValues.encode ws))
    (file : ∀ h, readSource src h = .ok (GoldAdmission.prepareReader h 256 .padded text)) :
    Prepared (statementCase decoded selected).source.link (GoldValues.encode ws)
      (writeSource src request) (readSource src) := by
  let d := statementCase decoded selected
  have same : d.route.original = tape := Option.some.inj (d.route.parsed.symm.trans decoded)
  have valid : Record.check d.route.original ws := by rw [same]; exact checked
  have eligible : d.source.ready (GoldValues.encode ws) :=
    ⟨ws,GoldValues.accepted d.bounded.1 d.bounded.2 d.route.parsed valid,valid⟩
  have prior := GoldAdmissionStream.arithmetic d eligible
  refine ⟨eligible,fun h => ?_,fun h => ?_⟩
  · rw [job]
    exact prior.write h
  · change readSource src h = .ok (GoldVerifierInput.reader h 256 .padded d.route.text)
    rw [file,GoldAdmission.prepareReader,selected.choose_spec]
    rfl

abbrev writer (snap : Snapshot) := writeSource (.modules snap)
abbrev reader (snap : Snapshot) := readSource (.modules snap)

private theorem selected_native {text : String}
    (native : ∃ r, GoldAdmission.select .padded text = some r ∧ r.lowered = false) :
    ∃ r, GoldAdmission.select .padded text = some r :=
  ⟨_,native.choose_spec.1⟩

variable (p : Plan snap)

def Plan.arithmetic := statementCase p.target.decoded (selected_native (p.native .padded))

abbrev Plan.link := p.arithmetic.source.link

theorem Plan.prepared {request : Option ByteArray} {ws : List Nat}
    (ok : p.assignment request = some ws) :
    Prepared p.link (GoldValues.encode ws) (GoldOpenLaw.writer snap request)
      (GoldOpenLaw.reader snap) := by
  apply prepared_record p.target.decoded (selected_native (p.native .padded)) (p.checked ok)
  · intro h
    rw [writeSource,(picked h .padded p request).2,p.writer_eq ok]
  · intro h
    rw [readSource,(picked h .padded p request).1]
    rfl

variable {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

-- The simulator is chosen before a request and before either handle's
-- fragmentation. Failed graph checks are not sampling refusals.
abbrev SourceGuarantee (src : GoldLFAdmission.Source) (c : LinkedBatch.Link)
    (eligible : Option ByteArray → Prop) (history : List Bytes) {Q N : Nat}
    (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) : Prop :=
    let f := SimulationVerify.profile c.src.val before probe early later
    GoldShared.Eventually fun support horizon =>
      ∃ s : SingleRelease.Space c.P, s.support = support ∧ s.blocks = horizon ∧
        GoldAdmissionBytes.Bound c before probe f history s ∧
        ∀ request, eligible request → ∀ entropy file tail,
          let showAll := GoldAdmissionBytes.visible (A:=A) (B:=B) c
          let sim := SimulationBytes.distribution c.src.val s f.N 256 before (after c.src.val probe)
          let out := GoldAdmissionStream.observations entropy file before probe c
            (GoldOpenLaw.writeSource src request) (GoldOpenLaw.readSource src) s tail
          LateMask.Close 1 (SimulationBytes.error history f 256)
            (out.map (Option.map showAll)) ((sim.map showAll).map some)

private theorem uniform {c : LinkedBatch.Link} {eligible : Option ByteArray → Prop}
    (ready : ∀ request, eligible request → ∃ v, Prepared c v (writeSource src request) (readSource src))
    (history : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    SourceGuarantee before probe src c eligible history early later := by
  obtain ⟨base,n,enough⟩ := GoldAdmissionStream.release before probe c history early later
  refine ⟨base,n,?_⟩
  intro support horizon sub room
  obtain ⟨space,a,b,bound,all⟩ := enough sub room
  refine ⟨space,a,b,bound,?_⟩
  intro request ok
  obtain ⟨v,h⟩ := ready request ok
  exact all v _ _ h

abbrev Guarantee (snap : Snapshot) := SourceGuarantee before probe (.modules snap)

theorem Plan.release (history : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    Guarantee before probe snap p.link (fun r => (p.assignment r).isSome) history early later := by
  refine uniform before probe ?_ history early later
  intro request eligible
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp eligible
  exact ⟨_,p.prepared ok⟩

#print axioms Plan.prepared
#print axioms Plan.release
end
end No.GoldOpenLaw

namespace No.GoldSpineDispatch.Comparison
set_option autoImplicit false
noncomputable section
open GoldOpenLaw (statementCase selected_native prepared_record writer reader Guarantee uniform)
open GoldAdmissionStream (Prepared)
open NativeCalls (Program Entry)
open Encoding (Bytes)

variable {snap : EventText.ModuleSnapshot.Snapshot} (p : Comparison snap)

abbrev link := (statementCase p.target.decoded (selected_native (p.native .padded))).source.link

theorem prepared {request : Option ByteArray} {ws : List Nat}
    (ok : p.assignment request = .ok ws) :
    Prepared p.link (GoldValues.encode ws) (writer snap request) (reader snap) := by
  apply prepared_record p.target.decoded (selected_native (p.native .padded)) (p.assigned ok)
  · exact fun h => p.writer_eq ok h .padded
  · intro h
    rw [GoldOpenLaw.readSource,p.source]
    rfl

-- In particular the theorem does not assume that an arbitrary
-- comparison plan has any successful request.
theorem release {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)
    (history : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    Guarantee before probe snap p.link (fun r => ∃ ws, p.assignment r = .ok ws)
      history early later := by
  refine uniform before probe ?_ history early later
  rintro request ⟨_,ok⟩
  exact ⟨_,p.prepared ok⟩

#print axioms prepared
#print axioms release
end
end No.GoldSpineDispatch.Comparison

namespace No.GoldSpineDispatch.PermutationPlan
set_option autoImplicit false
noncomputable section
open GoldOpenLaw (statementCase prepared_record writer reader Guarantee uniform)
open GoldAdmissionStream (Prepared)
open NativeCalls (Program Entry)
open Encoding (Bytes)

variable {snap : EventText.ModuleSnapshot.Snapshot} (p : PermutationPlan snap)
    (support : p.Supported .padded)

private theorem selected_route :
    p.Supported .padded → ∃ r, GoldAdmission.select .padded p.target.text = some r :=
  fun h => Option.isSome_iff_exists.mp ((p.available .padded).mpr h)

-- The selected plan and its encoding belong to the public snapshot.
-- A single release covers every eligible request, including limb jobs.
abbrev link (h : p.Supported .padded) :=
  (statementCase p.target.decoded (p.selected_route h)).source.link

theorem prepared {request : Option ByteArray} {ws : List Nat}
    (ok : p.assignment request = .ok ws) :
    Prepared (p.link support) (GoldValues.encode ws) (writer snap request) (reader snap) := by
  apply prepared_record p.target.decoded (p.selected_route support) (p.assigned ok)
  · exact fun h => p.writer_eq ok h .padded
  · intro h
    rw [GoldOpenLaw.readSource,p.source]
    rfl

theorem release {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)
    (history : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    Guarantee before probe snap (p.link support) (fun r => ∃ ws, p.assignment r = .ok ws)
      history early later := by
  refine uniform before probe ?_ history early later
  rintro request ⟨_,ok⟩
  exact ⟨_,p.prepared support ok⟩

#print axioms prepared
#print axioms release
end
end No.GoldSpineDispatch.PermutationPlan

namespace No.GoldSpineDispatch.Sequence
set_option autoImplicit false
noncomputable section
open GoldOpenLaw (statementCase selected_native prepared_record writeSource readSource
  SourceGuarantee uniform)
open GoldAdmissionStream (Prepared)
open NativeCalls (Program Entry)
open Encoding (Bytes)

variable {source path : String} {input : ByteArray}
    (t : LFSequencePlan.Target source path) (raw : GoldSpine.decode input = some source)

abbrev link := (statementCase t.decoded (selected_native (native t .padded))).source.link

include raw

theorem prepared {request : Option ByteArray} {ws : List Nat}
    (ok : sequenceAssignment t request = .ok ws) :
    Prepared (link t) (GoldValues.encode ws) (writeSource (.file path input) request)
      (readSource (.file path input)) := by
  apply prepared_record t.decoded (selected_native (native t .padded)) (checked t ok)
  · exact fun h => writer_eq t raw ok h .padded
  · intro h
    rw [readSource,reader t raw]
    rfl

theorem release {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)
    (history : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    SourceGuarantee before probe (.file path input) (link t)
      (fun r => ∃ ws, sequenceAssignment t r = .ok ws) history early later := by
  refine uniform before probe ?_ history early later
  rintro request ⟨_,ok⟩
  exact ⟨_,prepared t raw ok⟩

#print axioms prepared
#print axioms release
end
end No.GoldSpineDispatch.Sequence
