import GoldAdmissionRelease
import GoldLFAdmission
import GoldRelativeSound
import GoldModulesProducer

/- The graph supplies the original assignment, before any conversion
   to limbs. The source alone selects the public plan and its reader. -/
namespace No.GoldLFAdmission
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program Entry)
open NativeWorld (hashes pool)
open GoldProtocol (Mode)
open SimulationVerify (after accepted emitted)
open Distance (count)
open GoldSpine (Original)
open GoldAdmission (Route select Crossing)

variable {s : Source} {graph : ByteArray} {text full : String} {claim : GoldModules.Claim}
    {p : Record.Plan} {xs : List Nat} {hash : Suite} {mode : Mode} {tape proof : Bytes}

-- Retain the original reader's certificate, including its annotation,
-- so class and refinement checks still apply to this exact graph.
def Origin (s : Source) (graph : ByteArray) (text full : String) (p : Record.Plan)
    (xs : List Nat) : Prop :=
  ∃ dag, Original graph dag ∧
  match s with
  | .file path input =>
    ∃ src, Original input src ∧ ∃ t : LFRelativeRoute.Selection path src,
      LFRelativeRoute.select path src = some t ∧
      t.text = text ∧ t.tape = p ∧ GoldRelative.Projection dag full t xs
  | .modules snap =>
    ∃ t : ModuleApplications.Target snap,
      t.text = text ∧ t.tape = p ∧ GoldModules.Projection dag full t xs

theorem origin (ok : project s graph = some (text,full)) :
    ∃ p xs, Origin s graph text full p xs := by
  cases s with
  | file path input =>
    obtain ⟨src,dag,original,raw,t,built,rfl,record⟩ := GoldRelative.project_iff.mp ok
    obtain ⟨words,checked⟩ := GoldRelative.projected built record
    exact ⟨_,words,dag,raw,src,original,t,built,rfl,rfl,checked⟩
  | modules snap =>
    obtain ⟨dag,raw,plan,values⟩ := GoldModulesWriter.project_iff.mp ok
    obtain ⟨t,words,checked⟩ := GoldModules.projected values
    exact ⟨_,words,dag,raw,t,by simpa [ModuleApplications.planText,checked.built] using plan,
      rfl,checked⟩

theorem Origin.checked (o : Origin s graph text full p xs) :
    TextRecord.decodePlan text = some p ∧
    GoldWriterInput.parse text.toUTF8 full.toUTF8 = .ok (text,xs) ∧
    Record.check p xs = true := by
  obtain ⟨dag,_,cert⟩ := o
  cases s with
  | file path input =>
    obtain ⟨_,_,t,_,rfl,rfl,c⟩ := cert
    exact ⟨t.decoded,c.checked⟩
  | modules snap =>
    obtain ⟨t,rfl,rfl,c⟩ := cert
    exact ⟨t.decoded,c.parsed,c.checked⟩

theorem assignment (ok : project s graph = some (text,full))
    (decoded : TextRecord.decodePlan text = some p) :
    GoldWire.Assignment text.toUTF8 text p full.toUTF8 := by
  obtain ⟨_,words,o⟩ := origin ok
  cases Option.some.inj (o.checked.1.symm.trans decoded)
  exact ⟨words,o.checked.2⟩

theorem attributed (ok : project s graph = some (text,full))
    (decoded : TextRecord.decodePlan text = some p)
    (parsed : GoldWriterInput.parse text.toUTF8 full.toUTF8 = .ok (text,xs)) :
    Origin s graph text full p xs := by
  obtain ⟨_,_,o⟩ := origin ok
  cases Option.some.inj (o.checked.1.symm.trans decoded)
  cases (Prod.mk.inj (Except.ok.inj (o.checked.2.1.symm.trans parsed))).2
  exact o

-- Any packet comes from the deterministic encoding of this graph,
-- with the very same suite and tape, in either mode.
theorem issue_origin (hit : issue hash mode s graph tape = some proof) :
    ∃ claim text full, ∃ r : Route mode text, ∃ xs ys,
      compile s = some (claim,text) ∧ project s graph = some (text,full) ∧
      select mode text = some r ∧ Origin s graph text full r.original xs ∧
      r.encode xs = some ys ∧ Record.check r.plan ys = true ∧
      GoldProducer.issue hash mode r.text.toUTF8 (GoldValues.encode ys) tape = some proof := by
  cases h : project s graph with
  | none => rw [project_none h] at hit; contradiction
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨label,built⟩ := associated h
    rw [issue_eq h] at hit
    cases selected : select mode text with
    | none =>
      obtain ⟨_,_,o⟩ := origin h
      rw [GoldAdmission.issue_none (GoldWire.canonical o.checked.1).1 selected] at hit
      contradiction
    | some r =>
      obtain ⟨words,parsed,valid⟩ := assignment h r.parsed
      obtain ⟨ys,mapped,checked⟩ := r.total valid
      rw [GoldAdmission.issue_eq selected rfl parsed valid mapped] at hit
      exact ⟨label,text,full,r,words,ys,built,rfl,selected,attributed h r.parsed parsed,
        mapped,checked,hit⟩

-- Issuance for a symbolic relative plan certifies the actual submitted
-- graph, including its checked caller and the exact projected record.
private theorem issue_selected {path src : String} {input : ByteArray}
    {t : LFRelativeRoute.Selection path src}
    (raw : Original input src) (built : LFRelativeRoute.select path src = some t)
    (hit : issue hash mode (.file path input) graph tape = some proof) :
    ∃ dag full xs, Original graph dag ∧ GoldRelative.Projection dag full t xs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨dag,bytes,_,source,_,chosen,_,_,cert⟩,_⟩ := issue_origin hit
  cases Option.some.inj (source.1.2.symm.trans raw.1.2)
  cases Option.some.inj (chosen.symm.trans built)
  exact ⟨dag,_,_,bytes,cert⟩

theorem issue_relative {path src : String} {input : ByteArray} {t : LFRelative.Target src path}
    (raw : Original input src) (built : LFRelativeRoute.select path src = some (.relative t))
    (hit : issue hash mode (.file path input) graph tape = some proof) :
    ∃ dag full xs, Original graph dag ∧ t.record dag = some full ∧
      full = GoldValues.render xs ∧ Record.check t.tape xs = true ∧
      t.link t.text full (some dag) = true ∧ LFRelative.verify t.code dag = true ∧
      ∃ g, LFRelative.read t.s dag = some g ∧ t.read xs = some g.term ∧
        LFRelative.Solution t g.term :=
  issue_selected raw built hit

theorem issue_ground {path src : String} {input : ByteArray} {t : LFRelative.Ground.Target src path}
    (raw : Original input src) (built : LFRelativeRoute.select path src = some (.ground t))
    (hit : issue hash mode (.file path input) graph tape = some proof) :
    ∃ dag full xs, Original graph dag ∧ t.record dag = some full ∧
      full = GoldValues.render xs ∧ Record.check t.tape xs = true ∧
      t.link t.text full (some dag) = true ∧ LFRelative.verify t.code dag = true ∧
      ∃ g, LFRelative.read t.s dag = some g ∧ t.read xs = some g.term ∧
        LFRelative.Ground.Solution t g.term :=
  issue_selected raw built hit

-- On an open plan each charged local belongs to the caller actually
-- supplied to the writer, even when a different solution also exists.
theorem issue_linear {path src : String} {input : ByteArray}
    {t : LFRelative.Ground.Target src path} {spec : LFRelative.Ground.Open.Spec}
    (raw : Original input src) (built : LFRelativeRoute.select path src = some (.ground t))
    (opened : t.spec = some spec) (hit : issue hash mode (.file path input) graph tape = some proof) :
    ∃ dag full xs g, Original graph dag ∧ t.record dag = some full ∧
      full = GoldValues.render xs ∧ Record.check t.tape xs = true ∧
      LFRelative.read t.s dag = some g ∧ t.read xs = some g.term ∧
      GoldRelative.LinearWitness t spec g.term := by
  obtain ⟨dag,full,xs,bytes,record,rendered,checked,_,_,g,read,term,_⟩ :=
    issue_ground raw built hit
  exact ⟨dag,full,xs,g,bytes,record,rendered,checked,read,term,
    (GoldRelative.linear_record opened).mp ⟨xs,checked,term⟩⟩

#print axioms issue_linear
#print axioms issue_ground
#print axioms issue_relative

-- For a refined statement the same private graph also passes direct
-- replay of every public observation, in either issuance mode.
theorem issue_direct {snap : EventText.ModuleSnapshot.Snapshot}
    (built : compile (.modules snap) = some (.refined,text))
    (hit : issue hash mode (.modules snap) graph tape = some proof) :
    ∃ t : ModuleApplications.Target snap, ModuleApplications.target snap = some t ∧
      GoldModules.classify t = .refined ∧
      ∃ dag, Original graph dag ∧ RefineClosed.check t.src dag = true := by
  obtain ⟨t,target,same⟩ := Option.map_eq_some_iff.mp built
  have label := (Prod.mk.inj same).1
  obtain ⟨_,_,_,_,_,_,_,projected,_⟩ := issue_origin hit
  obtain ⟨dag,raw,_,_,accepted⟩ := GoldModulesWriter.project_direct target label projected
  exact ⟨t,target,label,dag,raw,accepted⟩

theorem issue_mixed {snap : EventText.ModuleSnapshot.Snapshot}
    (built : compile (.modules snap) = some (.mixed,text))
    (hit : issue hash mode (.modules snap) graph tape = some proof) :
    ∃ t : ModuleApplications.Target snap, ModuleApplications.target snap = some t ∧
      GoldModules.classify t = .mixed ∧
      ∃ dag, Original graph dag ∧ EventText.ClosedDispatch.check (.inr t.src) dag = true := by
  obtain ⟨t,target,same⟩ := Option.map_eq_some_iff.mp built
  have label := (Prod.mk.inj same).1
  obtain ⟨_,_,_,_,_,_,_,projected,_⟩ := issue_origin hit
  obtain ⟨dag,raw,_,_,accepted⟩ := GoldModulesWriter.project_mixed target label projected
  exact ⟨t,target,label,dag,raw,accepted⟩

#print axioms issue_mixed

theorem verified (law : NativeJoint.Xof hash)
    (hit : issue hash mode s graph tape = some proof) : read s mode hash proof = true := by
  obtain ⟨_,_,_,r,_,_,built,_,selected,_,_,_,sent⟩ := issue_origin hit
  have pub : GoldProjection.Public r.plan r.text (GoldWire.read r.text.toUTF8 none) :=
    ⟨r.decoded,fun _ _ _ => rfl⟩
  rw [read_eq built,GoldAdmission.reader_eq selected]
  exact (GoldWire.verdict (rel := none) (q := none) (GoldWire.canonical r.decoded).1
    trivial hash mode proof).symm.trans (pub.issued law sent)

variable {r : Route .padded text} (selected : select .padded text = some r)
include selected

theorem crossing (ok : project s graph = some (text,full)) :
    ∃ xs ys, Origin s graph text full r.original xs ∧ Crossing r full.toUTF8 xs ys := by
  obtain ⟨xs,ys,c⟩ := GoldAdmission.crossing selected (assignment ok r.parsed)
  exact ⟨xs,ys,attributed ok r.parsed c.parsed,c⟩

private theorem adapter (built : compile s = some (claim,text)) (h : Suite) (b : Bytes) :
    read s .padded h b = GoldAdmission.verify h 256 .padded text.toUTF8 none ⟨b.toArray⟩ := by
  rw [read_eq built,GoldAdmission.reader_eq selected]
  exact (GoldAdmission.verify_eq (rel := none) (q := none) selected
    (GoldWire.canonical r.parsed).1 rfl trivial r.parsed h b).symm

theorem on_draws (ok : project s graph = some (text,full)) (law : NativeJoint.Xof hash) :
    ∃ xs ys, Origin s graph text full r.original xs ∧ Crossing r full.toUTF8 xs ys ∧
      ∃ w : OrdinaryPrivacy.RecordInput r.plan, SingleRelease.Original w ys ∧
      ∀ (tape rest : Bytes) (sel : NativeProjection.Selection) (d : GoldPaddedWriter.Draws sel),
        tape.length ≤ GoldPaddedStream.limit r.plan →
        GoldPaddedWriter.Reads d tape rest r.plan →
        ∀ hit : GoldPaddedWriter.Selected hash r.admitted.val w.r.words d,
          ¬ GoldPaddedWriter.Refused w d hash r.admitted.val hit →
          ∃ b, issue hash .padded s graph tape = some b ∧ read s .padded hash b = true := by
  obtain ⟨_,built⟩ := associated ok
  obtain ⟨xs,ys,c,w,record,deliver⟩ := GoldAdmission.on_draws (q := none) (rel := none)
    selected trivial r.parsed (assignment ok r.parsed) law
  refine ⟨xs,ys,attributed ok r.parsed c.parsed,c,w,record,?_⟩
  intro tape rest sel d limit draws hit send
  obtain ⟨b,issued,accepted⟩ := deliver tape rest sel d limit draws hit send
  exact ⟨b,(issue_eq ok hash .padded tape).trans issued,(adapter selected built hash b).trans accepted⟩

noncomputable section
set_option exponentiation.threshold 520
variable {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

-- Choose the simulation before the private graph. The entire population
-- retains refusals and the reader's verdict on each actual packet.
theorem release (built : compile s = some (claim,text)) (history : List Bytes) {Q N : Nat}
    (prior : NativeIdeal.Budget before Q) (later : SimulationVerify.ProbeBudget before probe N) :
    GoldShared.Eventually fun support h =>
      ∃ space : SingleRelease.Space r.plan, space.support = support ∧ space.blocks = h ∧
      let worlds := pool support h
      let trials := GoldPaddedRate.population r.plan worlds
      let f := SimulationVerify.profile r.admitted.val before probe prior later
      let sim := SimulationDemand.ideal f.N before (after r.admitted.val probe) r.admitted.val space
      let err := GoldWriterRelease.cost history f 256
      let refuse := GoldPaddedRate.price worlds.length (2^20+68)
      let replay := fun v : SimulationVerify.View B A =>
        ∃ hash, NativeJoint.Xof hash ∧
          v.2.2 = (after r.admitted.val probe v.1 v.2.1).run hash ∧
          accepted v = (v.2.1.map (read s .padded hash)).getD false
      ∀ graph full, project s graph = some (text,full) →
        let writer := fun hash => issue hash .padded s graph
        let out := GoldProjection.Observations (read s) writer r.admitted before probe space
        (∃ xs ys, Origin s graph text full r.original xs ∧ Crossing r full.toUTF8 xs ys) ∧
        0 < sim.length ∧ (∀ v ∈ sim, replay v) ∧
        2^512 * worlds.length * count sim (fun v => accepted v = false) ≤
          (2^256 * refuse + err * worlds.length) * sim.length ∧
        0 < out.length ∧ out.length = trials.length ∧
        2^256 * worlds.length * count trials (fun z => writer (hashes z.1) z.2 = none) ≤
          refuse * trials.length ∧
        LateMask.Close 1 err out sim ∧
        ∀ v ∈ out, replay v ∧ accepted v = emitted v := by
  obtain ⟨base,n,ready⟩ := GoldAdmission.release selected before probe history prior later
  refine ⟨base,n,?_⟩
  intro support h sub room
  obtain ⟨space,same,blocks,all⟩ := ready sub room
  refine ⟨space,same,blocks,?_⟩
  intro worlds trials f sim err refuse replay graph full ok writer out
  have assigned := assignment ok r.parsed
  have sat : GoldShared.Holds none text r.original := by
    obtain ⟨xs,_,checked⟩ := assigned
    exact ⟨xs,checked⟩
  obtain ⟨live,reached,limit,produce⟩ := all none none trivial r.parsed sat
  obtain ⟨⟨xs,ys,c⟩,rest⟩ := produce _ assigned
  refine ⟨⟨xs,ys,attributed ok r.parsed c.parsed,c⟩,live,?_⟩
  have reader : read s .padded = fun h b =>
      GoldAdmission.verify h 256 .padded text.toUTF8 none ⟨b.toArray⟩ :=
    funext fun h => funext (adapter selected built h)
  simp only [out,writer,replay,GoldProjection.Observations,reader,issue_eq ok]
  exact ⟨reached,limit,rest⟩

end

#print axioms origin
#print axioms Origin.checked
#print axioms assignment
#print axioms attributed
#print axioms issue_origin
#print axioms issue_direct
#print axioms verified
#print axioms crossing
#print axioms on_draws
#print axioms release
end No.GoldLFAdmission
