import GoldSpineDispatchSound
import OpenLawComparisonSound
import ChoiceReady

/- A reader for related observations is selected by the public source.
   It needs no proof search and no assumption of a satisfying choice.
   Only requests to write a proof need a checked tuple. -/
namespace No.GoldSpineDispatch.Comparison
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (Job)
open GoldFinish (Observer)
open Encoding (Bytes)
open NativeWorld (hashes)
open OpenLaw.Related (Certified)

variable {snap : Snapshot} (p : Comparison snap)
    {words : List Nat} {graph : ByteArray} {request : Option ByteArray}
    {hash : Suite} {mode : Mode} {tape proof : Bytes} {job : Job}

def Established :=
  let q := p.service.problem
  ∃ body js, q.menu.choices body = some js ∧ ChoiceRelation.Valid q.menu.widths q.tests js ∧
    Certified q body

theorem meaning {js} (ok : ChoiceRelation.Valid p.service.problem.menu.widths
    p.service.problem.tests js) : p.Established := by
  obtain ⟨body,_,chosen,typed⟩ := p.service.problem.realized ok
  exact ⟨body,js,chosen,ok,typed⟩

theorem source (hash : Suite) (mode : Mode) :
    (choose (.modules snap)).prepare hash mode =
      .ok (.openLaws,GoldAdmission.prepareReader hash 256 mode p.target.text) := by
  rw [comparison p]
  rfl

theorem graph_iff :
    p.assignment (some graph) = .ok words ↔
    ∃ dag, GoldSpine.Original graph dag ∧ p.target.project dag = some words := by
  rw [assignment]
  generalize done : (GoldSpine.decode graph).bind p.target.project = work
  simp only [← GoldSpine.decode_iff,← Option.bind_eq_some_iff,done]
  cases work <;> simp

theorem assigned (ok : p.assignment request = .ok words) :
    Record.check p.target.tape words = true := by
  cases request with
  | none => exact p.target.solved ok
  | some graph =>
    obtain ⟨_,_,hit⟩ := p.graph_iff.mp ok
    obtain ⟨_,_,_,pass⟩ := p.target.projected hit
    exact pass

theorem writer_eq (ok : p.assignment request = .ok words) (hash : Suite) (mode : Mode) :
    (choose (.modules snap)).writer hash mode request =
      GoldAdmission.prepareWriter hash 256 mode p.target.text.toUTF8 (GoldValues.encode words) := by
  rw [comparison p,Route.writer,ok]

theorem refusal {reason : String} (miss : p.assignment request = .error reason)
    (hash : Suite) (mode : Mode) :
    (choose (.modules snap)).writer hash mode request = .error reason := by
  rw [comparison p,Route.writer,miss]

theorem verified (law : NativeJoint.Xof hash) (choice : p.assignment request = .ok words)
    (ready : (choose (.modules snap)).writer hash mode request = .ok job)
    (issued : GoldWriterInput.run job tape = some proof) :
    ∃ reader, (choose (.modules snap)).prepare hash mode = .ok (.openLaws,reader) ∧
      reader.run proof = true := by
  rw [p.writer_eq choice] at ready
  obtain ⟨_,same,pass⟩ := GoldAdmission.verified law ready issued
  rw [Utf8.roundtrip] at same
  cases Option.some.inj same
  exact ⟨_,p.source hash mode,pass⟩

theorem native (mode : Mode) :
    ∃ route, GoldAdmission.select mode p.target.text = some route ∧ route.lowered = false := by
  have decoded := p.target.decoded
  rw [p.target.rendered,p.target.layout] at decoded ⊢
  exact ChoiceRelation.native p.target.built decoded mode

theorem ready_iff (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    (∃ job, (choose (.modules snap)).writer hash mode request = .ok job) ↔
      ∃ ws, p.assignment request = .ok ws := by
  cases hit : p.assignment request with
  | error why => rw [p.refusal hit]; simp
  | ok ws =>
    rw [p.writer_eq hit]
    have decoded := p.target.decoded
    have checked := p.assigned hit
    rw [p.target.rendered,p.target.layout] at decoded ⊢
    rw [p.target.layout] at checked
    exact iff_of_true (ChoiceRelation.ready p.target.built decoded checked hash mode) ⟨_,rfl⟩



theorem search_ready (hash : Suite) (mode : Mode) :
    (∃ job, (choose (.modules snap)).writer hash mode none = .ok job) ↔
      ∃ ws, p.target.solve = .ok ws :=
  p.ready_iff hash mode none

theorem graph_ready (hash : Suite) (mode : Mode) (graph : ByteArray) :
    (∃ job, (choose (.modules snap)).writer hash mode (some graph) = .ok job) ↔
      ∃ dag, GoldSpine.Original graph dag ∧
        ∃ r : OpenLaw.Reading p.service.problem.request dag,
          OpenLaw.read p.service.problem.request dag = some r ∧
            ∃ ws, p.target.decode ws = some r.raw.term := by
  rw [p.ready_iff]
  constructor
  · rintro ⟨ws,hit⟩
    obtain ⟨dag,raw,ok⟩ := p.graph_iff.mp hit
    obtain ⟨r,checked,read⟩ := p.target.project_iff.mp ok
    exact ⟨dag,raw,r,checked,ws,read⟩
  · rintro ⟨dag,raw,r,checked,ws,read⟩
    exact ⟨ws,p.graph_iff.mpr ⟨dag,raw,p.target.project_iff.mpr ⟨r,checked,read⟩⟩⟩

#print axioms search_ready
#print axioms graph_ready
-- Every job needs a valid assignment, even though the reader does not.
-- A failed bounded search alone would not justify this conclusion.
theorem no_job (no : ∀ js,
    ¬ChoiceRelation.Valid p.service.problem.menu.widths p.service.problem.tests js)
    (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    ∃ reason, (choose (.modules snap)).writer hash mode request = .error reason := by
  cases hit : p.assignment request with
  | error reason => exact ⟨reason,p.refusal hit hash mode⟩
  | ok ws =>
    have checked := p.assigned hit
    rw [p.target.layout] at checked
    obtain ⟨_,binding,range,_⟩ := Record.check_iff.mp checked
    have valid := (ChoiceRelation.framed_sound p.target.built
      (Record.prepare_iff.mpr ⟨binding,range⟩) checked).1
    exact (no _ valid).elim

#print axioms no_job
-- Transfer a consequence of all valid tuples to the actual reader.
-- The empty relation is included and bounds acceptance itself.
theorem reports {claim : Prop} (valid : ∀ js, ChoiceRelation.Valid p.service.problem.menu.widths
    p.service.problem.tests js → claim) (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some p.target.text) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true ∧ ¬ (c = .openLaws ∧ claim)) := by
  have decoded := p.target.decoded
  rw [p.target.rendered,p.target.layout] at decoded
  have bound := ChoiceRelation.reports p.target.built decoded valid mode obs
  rw [← p.target.layout,← p.target.rendered] at bound
  refine ⟨bound.1,Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono ?_)) bound.2⟩
  rintro ω _ ⟨b,issued,c,r,ready,pass,bad⟩
  rw [p.source] at ready
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ready)
  exact ⟨⟨b,issued,pass⟩,fun ok => bad ⟨rfl,ok⟩⟩

theorem accepted (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some p.target.text) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true ∧ ¬ (c = .openLaws ∧ p.Established)) :=
  p.reports (fun _ => p.meaning) mode obs

theorem unsatisfiable (no : ∀ js,
    ¬ChoiceRelation.Valid p.service.problem.menu.widths p.service.problem.tests js)
    (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some p.target.text) mode obs) (fun ω =>
      ∃ proof ∈ obs.value (hashes ω), ∃ c reader,
        (choose (.modules snap)).prepare (hashes ω) mode = .ok (c,reader) ∧
          reader.run proof = true) := by
  simpa using p.reports (claim:=False) no mode obs

-- Only the proved inconsistency result rules out all jobs. The other
-- bounded solver errors carry no corresponding negative conclusion.
theorem impossible (miss : p.target.propose = .error .inconsistent) :
    ∀ js, ¬ ChoiceRelation.Valid p.service.problem.menu.widths p.service.problem.tests js := by
  intro js valid
  obtain ⟨body,hit,_⟩ := p.service.problem.realized valid
  exact p.target.impossible miss (p.target.exists_iff.mpr
    ⟨body,OpenLaw.Related.Problem.admits_iff.mpr ⟨js,valid,hit⟩⟩)

#print axioms impossible
#print axioms source
#print axioms verified
#print axioms native
#print axioms ready_iff
#print axioms accepted
#print axioms unsatisfiable
end No.GoldSpineDispatch.Comparison
