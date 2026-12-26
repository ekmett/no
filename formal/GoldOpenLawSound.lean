import GoldOpenLaw
import OpenLawRouteSound
import GoldLFSearchSound

/- The original arithmetic statement recovers a single caller satisfying
   all the source equations. Acceptance reports only existence. -/
namespace No.GoldOpenLaw
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (Job)
open Encoding (Bytes)
open GoldFinish (Observer)
open NativeWorld (hashes)

variable {snap : Snapshot} (p : Plan snap)
    {graph : ByteArray} {words : List Nat} {request : Option ByteArray}
    {hash : Suite} {mode : Mode} {tape proof : Bytes} {job : Job}

theorem Plan.first : p.assignment none = some p.target.first := rfl

theorem Plan.graph_iff :
    p.assignment (some graph) = some words ↔
      ∃ dag, GoldSpine.Original graph dag ∧
        ∃ r : OpenLaw.Reading p.service.laws.request dag,
          OpenLaw.read p.service.laws.request dag = some r ∧ p.target.decode words = some r.raw.term := by
  simp only [assignment,Option.bind_eq_some_iff,GoldSpine.decode_iff,p.service.project_iff p.active]

theorem Plan.checked (hit : p.assignment request = some words) :
    Record.check p.target.tape words = true := by
  cases request with
  | none => cases hit; exact p.target.first_checked
  | some g =>
    obtain ⟨dag,_,r,read,decoded⟩ := p.graph_iff.mp hit
    obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp decoded
    exact (Record.checkedValues_iff.mp ok).choose_spec.2.1

theorem Plan.writer_eq (hit : p.assignment request = some words) (hash : Suite) (mode : Mode) :
    p.writer hash mode request =
      GoldAdmission.prepareWriter hash 256 mode p.target.text.toUTF8 (GoldValues.encode words) := by
  rw [writer,hit]

theorem Plan.same_job (hit : p.assignment (some graph) = some p.target.first)
    (hash : Suite) (mode : Mode) :
    p.writer hash mode (some graph) = p.writer hash mode none := by
  rw [p.writer_eq hit,p.writer_eq p.first]

theorem Plan.issued (hit : p.assignment request = some words)
    (hash : Suite) (mode : Mode) (tape : Bytes) :
    p.issue hash mode request tape =
      GoldAdmission.issue hash mode p.target.text.toUTF8 (GoldValues.encode words) tape := by
  rw [issue,p.writer_eq hit]
  rfl

theorem Plan.refused (miss : p.assignment request = none)
    (hash : Suite) (mode : Mode) (tape : Bytes) :
    p.issue hash mode request tape = none := by
  rw [issue,writer,miss]
  rfl

theorem Plan.ready_iff (hash : Suite) (mode : Mode) (request : Option ByteArray) :
    (∃ j, p.writer hash mode request = .ok j) ↔
      (p.assignment request).isSome ∧ GoldLFSearch.Available mode p.target.text := by
  cases hit : p.assignment request with
  | none => simp [writer,hit]
  | some ws =>
    rw [p.writer_eq hit,GoldLFSearch.admitted_iff p.target.decoded (p.checked hit)]
    simp

theorem Plan.verified (law : NativeJoint.Xof hash) (ready : p.writer hash mode request = .ok job)
    (issued : GoldWriterInput.run job tape = some proof) :
    p.read hash mode proof = true := by
  unfold writer at ready
  split at ready <;> try contradiction
  obtain ⟨_,same,pass⟩ := GoldAdmission.verified law ready issued
  rw [Utf8.roundtrip] at same
  cases Option.some.inj same
  exact pass

-- This property quantifies one service body across every equation.
def Plan.Established :=
  ∃ body, p.service.recipe.menu.Allows body ∧ OpenLaw.Certified p.service.laws body

theorem Plan.constructive : p.Established := by
  obtain ⟨body,_,member,proof⟩ := p.service.constructive
  exact ⟨body,member,proof⟩

def Plan.statement (mode : Mode) :=
  (GoldAdmission.select mode p.target.text).map (·.text)

theorem Plan.replay (accepted : p.read hash mode proof = true) :
    ∃ text, p.statement mode = some text ∧
      GoldCRTReader.verify hash 256 mode text proof = true := by
  unfold read reader at accepted
  cases hit : GoldAdmission.select mode p.target.text with
  | none => rw [GoldAdmission.reader_none hit] at accepted; contradiction
  | some r =>
    rw [GoldAdmission.reader_eq hit] at accepted
    exact ⟨_,by rw [statement,hit]; rfl,accepted⟩

theorem Plan.statement_valid {text : String} (selected : p.statement mode = some text) :
    ∃ q, TextRecord.decodePlan text = some q ∧
      ((∃ words, Record.check q words = true) → p.Established) := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp selected
  refine ⟨r.plan,r.decoded,fun checked => ?_⟩
  obtain ⟨ws,ok⟩ := r.exact.mpr checked
  rw [Option.some.inj (r.parsed.symm.trans p.target.decoded)] at ok
  obtain ⟨body,member,_,_,proof⟩ := p.target.sound ok
  exact ⟨body,member,proof⟩

theorem Plan.sound (mode : Mode) (obs : Observer) :
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (p.statement mode) mode obs) (fun ω =>
      (∃ b ∈ obs.value (hashes ω), p.read (hashes ω) mode b = true) ∧ ¬p.Established) :=
  GoldSpine.soundPlan _ mode obs (fun hash => p.read hash mode) p.replay p.statement_valid

#print axioms Plan.graph_iff
#print axioms Plan.ready_iff
#print axioms Plan.verified
#print axioms Plan.constructive
#print axioms Plan.sound
end No.GoldOpenLaw
