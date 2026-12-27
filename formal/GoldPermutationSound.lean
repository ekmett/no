import GoldSpineDispatchSound
import OpenLawTemplateTargetSound
import PermutationAdmission

/- The template fixes the arithmetic record before a caller is supplied.
   A padded reader may check a different, limb-encoded statement. -/
namespace No.GoldSpineDispatch.PermutationPlan
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (Job)
open GoldFinish (Observer)
open Encoding (Bytes)
open NativeWorld (hashes)
open OpenLaw.Template (Certified)
open PermutationRelation (Valid)

variable {snap : Snapshot} (p : PermutationPlan snap)
    {words : List Nat} {graph : ByteArray} {request : Option ByteArray}
    {hash : Suite} {mode : Mode} {tape proof : Bytes} {job : Job}

theorem source (hash : Suite) (mode : Mode) :
    (choose (.modules snap)).prepare hash mode =
      .ok (.openLaws,GoldAdmission.prepareReader hash 256 mode p.target.text) := by
  rw [permutation p]
  rfl

theorem graph_iff :
    p.assignment (some graph) = .ok words ↔
      ∃ dag, GoldSpine.Original graph dag ∧ ∃ r : OpenLaw.Reading p.service.problem.request dag,
        OpenLaw.read p.service.problem.request dag = some r ∧
          p.target.decode words = some r.raw.term := by
  unfold assignment
  rw [assignment_graph_iff]
  simp only [p.target.project_iff]

theorem assigned (ok : p.assignment request = .ok words) :
    Record.check p.target.tape words = true := by
  cases request with
  | none => exact p.target.solved ok
  | some graph =>
    obtain ⟨_,_,_,_,hit⟩ := p.graph_iff.mp ok
    exact p.target.decode_checked hit

theorem writer_eq (ok : p.assignment request = .ok words) (hash : Suite) (mode : Mode) :
    (choose (.modules snap)).writer hash mode request =
      GoldAdmission.prepareWriter hash 256 mode p.target.text.toUTF8 (GoldValues.encode words) := by
  rw [permutation p,Route.writer,ok]
  rfl

theorem refusal {reason : String} (miss : p.assignment request = .error reason)
    (hash : Suite) (mode : Mode) :
    (choose (.modules snap)).writer hash mode request = .error reason := by
  rw [permutation p,Route.writer,miss]
  rfl

include p in
theorem verified (law : NativeJoint.Xof hash)
    (ready : (choose (.modules snap)).writer hash mode request = .ok job)
    (issued : GoldWriterInput.run job tape = some proof) :
    ∃ reader, (choose (.modules snap)).prepare hash mode = .ok (.openLaws,reader) ∧
      reader.run proof = true := by
  cases hit : p.assignment request with
  | error reason => rw [p.refusal hit] at ready; contradiction
  | ok ws =>
    rw [p.writer_eq hit] at ready
    obtain ⟨_,same,pass⟩ := GoldAdmission.verified law ready issued
    rw [Utf8.roundtrip] at same
    cases Option.some.inj same
    exact ⟨_,p.source hash mode,pass⟩

def Supported (mode : Mode) :=
  mode = .plain ∨ GoldTrial.cap p.target.tape = 0 ∨
    let q := LimbCompiler.layout p.target.text p.target.tape
    TextRecord.decodePlan (Compare.render q) = some q

theorem available (mode : Mode) :
    GoldLFSearch.Available mode p.target.text ↔ p.Supported mode := by
  have parsed := p.target.decoded
  have spelling := p.target.rendered
  unfold Supported
  rw [p.target.layout] at parsed spelling ⊢
  exact PermutationRelation.Shared.available p.target.built parsed spelling mode

theorem ready_iff (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    (∃ job, (choose (.modules snap)).writer hash mode request = .ok job) ↔
      p.Supported mode ∧ ∃ ws, p.assignment request = .ok ws := by
  cases hit : p.assignment request with
  | error why => rw [p.refusal hit]; simp
  | ok ws =>
    rw [p.writer_eq hit,GoldLFSearch.admitted_iff p.target.decoded (p.assigned hit),p.available]
    simp

abbrev Feasible := ∃ js, Valid p.service.problem.rows p.service.problem.tests js

theorem feasible_iff :
    p.Feasible ↔ ∃ ws, Record.check p.target.tape ws = true := by
  rw [p.target.exists_iff,OpenLaw.Template.Problem.exists_iff]

theorem search_ready (hash : Suite) (mode : Mode) :
    (∃ job, (choose (.modules snap)).writer hash mode none = .ok job) ↔
      p.Supported mode ∧ p.Feasible := by
  rw [p.ready_iff,p.feasible_iff,← p.target.propose_iff]
  change (_ ∧ ∃ ws, p.target.solve = .ok ws) ↔ _
  unfold OpenLaw.Template.Target.solve
  cases p.target.propose <;> simp [Except.mapError]

theorem graph_ready (hash : Suite) (mode : Mode) (graph : ByteArray) :
    (∃ job, (choose (.modules snap)).writer hash mode (some graph) = .ok job) ↔
      p.Supported mode ∧ ∃ ws dag, GoldSpine.Original graph dag ∧
        ∃ r : OpenLaw.Reading p.service.problem.request dag,
          OpenLaw.read p.service.problem.request dag = some r ∧
            p.target.decode ws = some r.raw.term := by
  simp only [p.ready_iff,p.graph_iff]

theorem no_job (no : ¬p.Feasible) (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    ∃ reason, (choose (.modules snap)).writer hash mode request = .error reason := by
  cases hit : p.assignment request with
  | error reason => exact ⟨reason,p.refusal hit hash mode⟩
  | ok ws => exact (no (p.feasible_iff.mpr ⟨ws,p.assigned hit⟩)).elim

theorem impossible (miss : p.target.propose = .error .inconsistent) : ¬p.Feasible :=
  fun h => p.target.impossible miss (p.feasible_iff.mp h)

#print axioms source
#print axioms graph_iff
#print axioms verified
#print axioms available
#print axioms ready_iff
#print axioms graph_ready
#print axioms search_ready
#print axioms no_job
#print axioms impossible

def Established :=
  ∃ body, p.service.problem.Admits body ∧ Certified p.service.problem body

theorem meaning (possible : p.Feasible) : p.Established := by
  obtain ⟨ws,checked⟩ := p.feasible_iff.mp possible
  obtain ⟨body,member,_,_,proof⟩ := p.target.sound checked
  exact ⟨body,member,proof⟩

def statement (mode : Mode) :=
  (GoldAdmission.select mode p.target.text).map (·.text)

-- The physical plan has a witness iff the original order constraints do.
theorem physical {text : String} (hit : p.statement mode = some text) :
    ∃ q, TextRecord.decodePlan text = some q ∧
      (p.Feasible ↔ ∃ ws, Record.check q ws = true) := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨r.plan,r.decoded,?_⟩
  rw [← r.exact,Option.some.inj (r.parsed.symm.trans p.target.decoded),p.feasible_iff]

theorem reports {claim : Prop} (valid : p.Feasible → claim) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (p.statement mode) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true ∧ ¬ (c = .openLaws ∧ claim)) := by
  have bound := GoldSpine.soundPlan (p.statement mode) mode obs (claim:=claim)
    (fun h => (GoldAdmission.prepareReader h 256 mode p.target.text).run) (by
      intro h b pass
      change (GoldAdmission.prepareReader h 256 mode p.target.text).run b = true at pass
      cases hit : GoldAdmission.select mode p.target.text with
      | none => rw [GoldAdmission.reader_none hit] at pass; contradiction
      | some r =>
        exact ⟨r.text,by rw [statement,hit]; rfl,(GoldAdmission.reader_eq hit h 256 b).symm.trans pass⟩)
    (by
      intro text hit
      obtain ⟨q,parsed,same⟩ := p.physical hit
      exact ⟨q,parsed,fun ok => valid (same.mpr ok)⟩)
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,issued,c,r,ready,pass,bad⟩
  rw [p.source] at ready
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ready)
  exact ⟨⟨b,issued,pass⟩,fun ok => bad ⟨rfl,ok⟩⟩

theorem accepted (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (p.statement mode) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true ∧ ¬ (c = .openLaws ∧ p.Established)) :=
  p.reports p.meaning mode obs

theorem unsatisfiable (no : ¬p.Feasible) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (p.statement mode) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true) := by
  simpa using p.reports (claim:=False) no mode obs

#print axioms physical
#print axioms reports
#print axioms accepted
#print axioms unsatisfiable
end No.GoldSpineDispatch.PermutationPlan
