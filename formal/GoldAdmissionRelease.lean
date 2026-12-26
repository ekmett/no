import GoldAdmissionSound
import GoldProjection

/- A checked assignment crosses to the arithmetic plan selected from the
   public bytes. Both writer and verifier keep their original input API.
   Sampling, observations and budgets refer to the selected plan. -/
namespace No.GoldAdmission
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program Entry)
open NativeWorld (hashes pool)
open GoldVerifierInput (Decoded Relation)
open GoldShared (Linked Holds)
open GoldProtocol (Mode)
open SimulationVerify (after accepted emitted)
open Distance (count)

variable {text : String} {r : Route .padded text} {values : ByteArray}
    {rel : Option (Relation ByteArray)} {q : Option GoldClaim.Query}
    {xs ys : List Nat}

-- Arbitrary accepted record spellings on the source side give the
-- canonical target record. In particular, refusal is preserved as well.
structure Crossing {text : String} (r : Route .padded text) (values : ByteArray)
    (xs ys : List Nat) : Prop where
  parsed : GoldWriterInput.parse text.toUTF8 values = .ok (text,xs)
  original : Record.check r.original xs = true
  mapped : r.encode xs = some ys
  checked : Record.check r.plan ys = true
  encoded : GoldWriterInput.parse r.text.toUTF8 (GoldValues.encode ys) = .ok (r.text,ys)
  writer : ∀ hash tape, issue hash .padded text.toUTF8 values tape =
    GoldProducer.issue hash .padded r.text.toUTF8 (GoldValues.encode ys) tape

theorem Crossing.unique {xs' ys' : List Nat}
    (a : Crossing r values xs ys) (b : Crossing r values xs' ys') : xs = xs' ∧ ys = ys' := by
  have same := (Prod.mk.inj (Except.ok.inj (a.parsed.symm.trans b.parsed))).2
  subst xs'
  exact ⟨rfl,Option.some.inj (a.mapped.symm.trans b.mapped)⟩

variable (selected : select .padded text = some r)
include selected

theorem crossing (assigned : GoldWire.Assignment text.toUTF8 text r.original values) :
    ∃ xs ys, Crossing r values xs ys := by
  obtain ⟨xs,parsed,valid⟩ := assigned
  obtain ⟨ys,mapped,checked⟩ := r.total valid
  have fit := (GoldWire.canonical r.decoded).1
  exact ⟨xs,ys,parsed,valid,mapped,checked,
    GoldValues.accepted fit.1 fit.2 r.decoded checked,
    issue_eq selected rfl parsed valid mapped⟩

-- Preparation itself, before any random bytes are read, returns the
-- effective stream program with its own byte allowance and assignment.
theorem Crossing.prepared (mapped : Crossing r values xs ys) (hash : Suite) :
    prepareWriter hash 256 .padded text.toUTF8 values =
      .ok (.padded (GoldPaddedStream.limit r.plan)
        (GoldPaddedStream.program hash r.admitted.val ys)) := by
  have bound := (GoldWire.canonical r.parsed).1
  rcases r.policy with ⟨native,_,_,same,enc⟩ | low
  · have eq := mapped.mapped
    rw [enc] at eq
    cases eq
    have src := (congrArg (GoldPaddedWriter.source 256) same.symm).trans r.admitted_source
    rw [writer_native bound selected native,GoldWriterInput.prepare,mapped.parsed]
    simp only [src]
    rfl
  · simp [prepareWriter,GoldVerifierInput.decode_iff.mpr bound,routeBytes,guard,selected,
      write,low.1,mapped.parsed,bind,Except.bind,pure,Except.pure,mapped.original,
      mapped.mapped,mapped.checked,GoldWriterInput.prepare,mapped.encoded,r.admitted_source,
      GoldWriterInput.paddedJob]

-- Satisfiability is measured on the original statement. It supplies
-- concrete records on both sides of this particular selected route.
theorem crossing_iff (link : Linked q text r.original) :
    Holds q text r.original ↔ ∃ xs ys, Crossing r (GoldValues.encode xs) xs ys := by
  rw [link.exact]
  constructor
  · rintro ⟨xs,valid⟩
    have fit := (GoldWire.canonical r.parsed).1
    have parsed := GoldValues.accepted fit.1 fit.2 r.parsed valid
    obtain ⟨input,ys,mapped⟩ := crossing selected ⟨xs,parsed,valid⟩
    cases (Prod.mk.inj (Except.ok.inj (parsed.symm.trans mapped.parsed))).2
    exact ⟨xs,ys,mapped⟩
  · rintro ⟨xs,ys,mapped⟩
    exact ⟨xs,mapped.original⟩

-- Resolve the optional query against the original public statement.
-- Only the effective verifier runs on the issued proof.
theorem read_target (source : Decoded rel q) (link : Linked q text r.original)
    (hash : Suite) (b : Bytes) :
    verify hash 256 .padded text.toUTF8 rel ⟨b.toArray⟩ =
      GoldWire.read r.text.toUTF8 none .padded hash b := by
  have eq := verify_eq selected (GoldWire.canonical r.parsed).1 rfl source link hash b
  exact eq.trans (GoldWire.verdict (rel := none) (q := none)
    (GoldWire.canonical r.decoded).1 trivial hash .padded b).symm

omit selected in
private theorem public_target (r : Route .padded text) :
    GoldProjection.Public r.plan r.text (GoldWire.read r.text.toUTF8 none) :=
  ⟨r.decoded,fun _ _ _ => rfl⟩

-- Keep the actual non-refusing draw hypothesis on the selected plan.
theorem on_draws (source : Decoded rel q) (link : Linked q text r.original)
    (assigned : GoldWire.Assignment text.toUTF8 text r.original values)
    {hash : Suite} (law : NativeJoint.Xof hash) :
    ∃ xs ys, Crossing r values xs ys ∧
      ∃ w : OrdinaryPrivacy.RecordInput r.plan, SingleRelease.Original w ys ∧
      ∀ (tape rest : Bytes) (s : NativeProjection.Selection) (d : GoldPaddedWriter.Draws s),
        tape.length ≤ GoldPaddedStream.limit r.plan →
        GoldPaddedWriter.Reads d tape rest r.plan →
        ∀ hit : GoldPaddedWriter.Selected hash r.admitted.val w.r.words d,
          ¬ GoldPaddedWriter.Refused w d hash r.admitted.val hit →
          ∃ b, issue hash .padded text.toUTF8 values tape = some b ∧
            verify hash 256 .padded text.toUTF8 rel ⟨b.toArray⟩ = true := by
  obtain ⟨xs,ys,mapped⟩ := crossing selected assigned
  obtain ⟨w,orig,send⟩ := (public_target r).padded (full := GoldValues.render ys)
    mapped.checked mapped.encoded r.admitted law
  refine ⟨xs,ys,mapped,w,orig,?_⟩
  intro tape rest s d limit consumes hit sent
  obtain ⟨b,out,pass⟩ := send tape rest s d limit consumes hit sent
  rw [mapped.writer]
  exact ⟨b,out,(read_target selected source link hash b).trans pass⟩

-- For these suites every returned packet has an accepting verdict.
-- Thus the non-delivery event is exactly a refusal of the outer writer.
omit selected in
private theorem refused (mapped : Crossing r values xs ys) (z : NativeWorld.Tape × Bytes) :
    issue (hashes z.1) .padded text.toUTF8 values z.2 = none ↔
      ¬ GoldWire.Issued r.text.toUTF8 (GoldValues.encode ys) none .padded (hashes z.1) z.2 := by
  rw [mapped.writer,GoldWire.Issued]
  cases hit : GoldProducer.issue (hashes z.1) .padded r.text.toUTF8 (GoldValues.encode ys) z.2 with
  | none => simp
  | some b => simp [(public_target r).issued (NativeWorld.xof z.1) hit]

noncomputable section
set_option exponentiation.threshold 520
variable {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

-- Both logs are for the actual suite. The probe sees the original
-- writer's output, including none. The reader sees the original plan.
theorem observations_eq (source : Decoded rel q) (link : Linked q text r.original)
    (mapped : Crossing r values xs ys) (space : SingleRelease.Space r.plan) :
    GoldProjection.Observations
      (fun m h b => verify h 256 m text.toUTF8 rel ⟨b.toArray⟩)
      (fun h => issue h .padded text.toUTF8 values) r.admitted before probe space =
    GoldWire.observations r.admitted.val before probe r.text.toUTF8
      (GoldValues.encode ys) none space := by
  simp only [GoldProjection.Observations,GoldWire.observations,
    mapped.writer,read_target selected source link]
  rfl

-- One allocation and one simulation cover every linked original
-- query and every checked input spelling. Charge the effective plan
-- for the reader, for the sampler's byte tape and for its refusals.
theorem release (history : List Bytes) {Q N : Nat}
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    GoldShared.Eventually fun s h =>
      ∃ space : SingleRelease.Space r.plan, space.support = s ∧ space.blocks = h ∧
      let worlds := pool s h
      let trials := GoldPaddedRate.population r.plan worlds
      let f := SimulationVerify.profile r.admitted.val before probe prior later
      let sim := SimulationDemand.ideal f.N before (after r.admitted.val probe) r.admitted.val space
      let err := GoldWriterRelease.cost history f 256
      let refuse := GoldPaddedRate.price worlds.length (2^20+68)
      ∀ rel q, Decoded rel q → Linked q text r.original → Holds q text r.original →
        let reader : GoldProjection.Reader := fun m hash b => verify hash 256 m text.toUTF8 rel ⟨b.toArray⟩
        let replay := fun v : SimulationVerify.View B A =>
          ∃ hash, NativeJoint.Xof hash ∧
            v.2.2 = (after r.admitted.val probe v.1 v.2.1).run hash ∧
            accepted v = (v.2.1.map (reader .padded hash)).getD false
        0 < sim.length ∧ (∀ v ∈ sim, replay v) ∧
        2^512 * worlds.length * count sim (fun v => accepted v = false) ≤
          (2^256 * refuse + err * worlds.length) * sim.length ∧
        ∀ values, GoldWire.Assignment text.toUTF8 text r.original values →
          let writer := fun hash => issue hash .padded text.toUTF8 values
          let out := GoldProjection.Observations reader writer r.admitted before probe space
          (∃ xs ys, Crossing r values xs ys) ∧
          0 < out.length ∧ out.length = trials.length ∧
          2^256 * worlds.length * count trials (fun z => writer (hashes z.1) z.2 = none) ≤
            refuse * trials.length ∧
          LateMask.Close 1 err out sim ∧
          ∀ v ∈ out, replay v ∧ accepted v = emitted v := by
  let src := r.admitted
  let f := SimulationVerify.profile src.val before probe prior later
  obtain ⟨base,n,ready⟩ := GoldShared.padded src.val history before probe src.property.2 f
  refine ⟨base,n,?_⟩
  intro s h sub room
  have fit : GoldVerifierInput.Bounded r.text.toUTF8 src.val.text := by
    rw [src.property.1]
    exact (GoldWire.canonical r.decoded).1
  obtain ⟨space,same,blocks,all⟩ :=
    GoldWire.padded_bound src.val history before probe src.property.2 fit (ready sub room)
  refine ⟨space,same,blocks,?_⟩
  intro worlds trials profile sim err refuse rel q source link sat reader replay
  have target : Holds none src.val.text r.plan := by
    obtain ⟨_,ys,mapped⟩ := (crossing_iff selected link).mp sat
    exact ⟨ys,mapped.checked⟩
  have trace {v} (seen : GoldWire.Replayed src.val probe r.text.toUTF8 none v) : replay v := by
    obtain ⟨hash,law,run,verdict⟩ := seen
    refine ⟨hash,law,run,?_⟩
    have agree : reader .padded hash = GoldWire.read r.text.toUTF8 none .padded hash :=
      funext (read_target selected source link hash)
    rw [agree]
    exact verdict
  obtain ⟨live,reached,limit,produce⟩ := all none none trivial src.val.parsed target
  refine ⟨live,fun _ hit => trace (reached _ hit),limit,?_⟩
  intro values assigned writer out
  obtain ⟨xs,ys,mapped⟩ := crossing selected assigned
  have actual : GoldWire.Assignment r.text.toUTF8 src.val.text r.plan (GoldValues.encode ys) := by
    rw [src.property.1]
    exact ⟨ys,mapped.encoded,mapped.checked⟩
  obtain ⟨pos,len,loss,close,honest⟩ := produce _ actual
  have event : (fun z : NativeWorld.Tape × Bytes => writer (hashes z.1) z.2 = none) =
      (fun z => ¬ GoldWire.Issued r.text.toUTF8 (GoldValues.encode ys) none .padded (hashes z.1) z.2) :=
    funext fun z => propext (refused mapped z)
  unfold out
  rw [observations_eq selected before probe source link mapped,event]
  exact ⟨⟨xs,ys,mapped⟩,pos,len,loss,close,fun _ hit => ⟨trace (honest _ hit).1,(honest _ hit).2⟩⟩

end

#print axioms Crossing.unique
#print axioms crossing
#print axioms Crossing.prepared
#print axioms crossing_iff
#print axioms read_target
#print axioms on_draws
#print axioms observations_eq
#print axioms release
end No.GoldAdmission
