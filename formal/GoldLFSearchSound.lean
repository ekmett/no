import GoldLFSearch
import LFRelativeSearchSound
import ModuleSearchSound
import GoldLFAdmissionSound
import GoldAdmissionRelease
import BoundedRead

/- For both modes, the original public target selects the verifier.
   Admission of a checked solution gives a job. The sampler may still refuse.
   Relate the actual writer stream to replay on the same source. -/
namespace No.GoldLFSearch
set_option autoImplicit false
open GoldLFAdmission (Source)
open RefinedSourceSolve (Solution)
open NativeFri (Suite)
open GoldProtocol (Mode)
open GoldWriterInput (Job)
open Encoding (Bytes)

variable {snap : EventText.ModuleSnapshot.Snapshot}
    {hash : Suite} {mode : Mode} {input : Source} {job : Job} {tape proof : Bytes}

private theorem label (s : Solution snap) : GoldModules.classify s.t = .refined :=
  (GoldModules.classify_refined s.t).mpr ⟨s.r,s.front⟩

-- The already checked record goes to the unmodified stream job,
-- without another plan or an auxiliary assignment.
theorem native (s : Solution snap) (hash : Suite) (mode : Mode) :
    writer hash mode (.modules snap) =
      GoldWriterInput.prepare hash 256 mode s.t.text.toUTF8 (GoldValues.encode s.words) := by
  obtain ⟨_,selected,orig⟩ := GoldLFAdmission.refined_route (label s) mode
  rw [writer_eq hash mode (ModuleSearch.preserved s)]
  exact GoldAdmission.writer_native (GoldWire.canonical s.t.decoded).1 selected orig hash 256 _

theorem reader (s : Solution snap) (hash : Suite) (mode : Mode) :
    GoldLFAdmission.prepare hash 256 mode (.modules snap) =
      .ok (.refined,GoldVerifierInput.reader hash 256 mode s.t.text) := by
  rw [GoldLFAdmission.refined_reader s.compiled (label s),GoldModules.prepareClaim,s.compiled]
  simp only [label]

theorem issue_eq (s : Solution snap) (hash : Suite) (mode : Mode) (tape : Bytes) :
    issue hash mode (.modules snap) tape =
      GoldProducer.issue hash mode s.t.text.toUTF8 (GoldValues.encode s.words) tape := by
  rw [issue,native s]
  rfl

-- Explicit graphs are still processed by the graph writer. If the
-- graph projects to these very words, the jobs coincide before sampling.
theorem same_job (s : Solution snap) {graph : ByteArray}
    (same : GoldLFAdmission.project (.modules snap) graph = some (s.t.text,s.text))
    (hash : Suite) (mode : Mode) :
    GoldLFAdmission.writer hash 256 mode (.modules snap) graph =
      writer hash mode (.modules snap) := by
  rw [GoldLFAdmission.writer,same,writer_eq hash mode (ModuleSearch.preserved s)]
  rfl

theorem plain_source {p : Record.Plan} {text : String}
    (decoded : TextRecord.decodePlan text = some p) (supported : Compare.supported p = true)
    (limits : ProtectedSetup.Limits p) :
    ∃ src : GoldPlain.Source p, GoldPlainPrior.source text = some ⟨p,src⟩ := by
  have room := limits.early
  unfold GoldRequest.scalarBytes at room
  have active : GoldRequest.active p ≤ 16384 := by
    simp only [Compare.supported,Bool.and_eq_true,decide_eq_true_eq] at supported
    exact Nat.le_trans (AffinePartition.active_order (Compare.compile p)
      (CompareWidths.profile p).allow).1.length_le
        (Nat.le_trans (List.length_filterMap_le ..) supported.1.2)
  let src : GoldPlain.Source p := ⟨text,decoded,supported,active,by omega⟩
  exact ⟨src,GoldPlainPrior.source_ok src⟩

private theorem ready {p : Record.Plan} {text : String} {xs : List Nat}
    (decoded : TextRecord.decodePlan text = some p)
    (checked : Record.check p xs = true) (supported : Compare.supported p = true)
    (limits : ProtectedSetup.Limits p) (zero : GoldTrial.cap p = 0)
    (hash : Suite) (mode : Mode) :
    ∃ job, GoldWriterInput.prepare hash 256 mode text.toUTF8 (GoldValues.encode xs) = .ok job := by
  have parsed := GoldValues.accepted (GoldValues.plan_size decoded) (Utf8.roundtrip _) decoded checked
  cases mode with
  | plain =>
    obtain ⟨_,read⟩ := plain_source decoded supported limits
    simp [GoldWriterInput.prepare,parsed,read]
  | padded =>
    let src : SingleRelease.Source p := ⟨text,256,decoded,supported,beq_iff_eq.mpr zero,limits⟩
    have read : GoldPaddedWriter.source 256 text = some ⟨p,src⟩ := GoldPaddedWriter.source_ok src
    simp [GoldWriterInput.prepare,parsed,read]

-- A refinement still prepares in either mode exactly when its
-- observations are reachable by a nonempty word.
theorem refined_ready_iff {t : ModuleApplications.Target snap} {r}
    (built : ModuleApplications.target snap = some t) (front : t.front = .refined r)
    (hash : Suite) (mode : Mode) :
    (∃ job, writer hash mode (.modules snap) = .ok job) ↔ RefinedCorrect.Reachable r := by
  rw [← RefinedSourceSolve.solved_iff built front]
  cases step : RefinedSourceSolve.solve snap with
  | error reason =>
    have failed : ModuleSearch.solve snap = .error reason := by
      rw [ModuleSearch.refined built front,step]; rfl
    simp [(refused hash mode failed).1]
  | ok s =>
    obtain ⟨supported,limits⟩ := FlowBound.refined_sizes s.t s.r s.front
    rw [native s]
    exact iff_of_true (ready s.t.decoded s.checked supported limits
      (FlowBound.refined_cap s.t s.r s.front) hash mode) ⟨s,rfl⟩

-- On a compiled mixed request the selected plan is already admissible.
-- Search forwards the original assignment, with no auxiliary record.
theorem mixed_native {t : ModuleApplications.Target snap} {m ws}
    (built : ModuleApplications.target snap = some t) (front : t.front = .mixed m)
    (found : MixedAssignment.solve m = some ws) (hash : Suite) (mode : Mode) :
    writer hash mode (.modules snap) =
      GoldWriterInput.prepare hash 256 mode t.text.toUTF8 (GoldValues.encode ws) := by
  have mixed := (GoldModules.classify_mixed t).mpr ⟨m,front⟩
  obtain ⟨_,selected,orig⟩ := GoldLFAdmission.mixed_route mixed mode
  rw [writer_eq hash mode (ModuleSearch.selected built front found)]
  exact GoldAdmission.writer_native (GoldWire.canonical t.decoded).1 selected orig hash 256 _

/-- After compilation, preparation in either mode is equivalent to one
    nonempty common word on the selected table. Sampling is separate. -/
theorem mixed_ready_iff {t : ModuleApplications.Target snap} {m}
    (built : ModuleApplications.target snap = some t) (front : t.front = .mixed m)
    (hash : Suite) (mode : Mode) :
    (∃ job, writer hash mode (.modules snap) = .ok job) ↔ ∃ js, m.inventory.Reaches js := by
  cases hit : MixedAssignment.solve m with
  | none =>
    have no := (MixedAssignment.none_iff front).mp hit
    have failed := (ModuleSearch.mixed_none built front).mpr
      (fun record => no ((MixedAssignment.record_iff front).mp record))
    simp [(refused hash mode failed).1,no]
  | some ws =>
    obtain ⟨js,witness,_⟩ := MixedAssignment.solved front hit
    have h := FlowBound.mixed_admission t m front
    rw [mixed_native built front hit]
    exact iff_of_true (ready t.decoded witness.checked h.sizes.1 h.sizes.2 h.cap hash mode)
      ⟨js,witness.path⟩

-- A graph may project to a different record than the search chooses.
theorem mixed_graph_iff {t : ModuleApplications.Target snap} {m}
    (built : ModuleApplications.target snap = some t) (front : t.front = .mixed m)
    (graph : ByteArray) (hash : Suite) (mode : Mode) :
    (∃ job, GoldLFAdmission.writer hash 256 mode (.modules snap) graph = .ok job) ↔
      ∃ text full, GoldLFAdmission.project (.modules snap) graph = some (text,full) := by
  have label := (GoldModules.classify_mixed t).mpr ⟨m,front⟩
  rw [GoldLFAdmission.mixed_writer built label,GoldLFAdmission.project]
  cases projected : GoldModulesWriter.project snap graph with
  | none => simp [GoldModulesWriter.prepare,projected]
  | some pair =>
    obtain ⟨text,full⟩ := pair
    obtain ⟨_,_,rfl,values,_⟩ := GoldModulesWriter.project_mixed built label projected
    obtain ⟨_,_,p⟩ := GoldModules.projected values
    cases Option.some.inj (built.symm.trans p.built)
    have h := FlowBound.mixed_admission t m front
    simp only [GoldModulesWriter.prepare,projected,p.spelling]
    exact iff_of_true (ready t.decoded p.checked h.sizes.1 h.sizes.2 h.cap hash mode)
      ⟨_,_,rfl⟩

theorem module_same_job (s : ModuleSearch.Solution snap) {graph : ByteArray}
    (same : GoldLFAdmission.project (.modules snap) graph = some (s.t.text,s.text))
    (hash : Suite) (mode : Mode) :
    GoldLFAdmission.writer hash 256 mode (.modules snap) graph =
      writer hash mode (.modules snap) := by
  rw [GoldLFAdmission.writer,same,writer_eq hash mode s.chosen]
  rfl

-- The prepared cells determine the same typed LF caller and raw
-- computation on every written input. Public replay does not require
-- the verifier to recover the particular path selected by the search.
theorem meaning (s : Solution snap) :
    GoldLFAdmission.compile (.modules snap) = some (.refined,s.t.text) ∧
    GoldLFAdmission.Holds (.modules snap) .refined ∧
    ModuleFrame.recover s.t.tape.slots = some snap ∧
    GoldWriterInput.parse s.t.text.toUTF8 s.text.toUTF8 = .ok (s.t.text,s.words) ∧
    ∃ cells, Record.prepare s.t.program.tape s.words = some cells ∧
      RefinedCorrect.Solution s.r (s.r.program.evidence (Record.values cells))
        (s.r.typed.rawF (Record.values cells)) := by
  obtain ⟨cells,ready,_⟩ := s.t.sound s.checked
  exact ⟨by simp [GoldLFAdmission.compile,s.compiled,label s],
    s.established,s.t.recovered,s.parsed,cells,ready,
    RefinedCorrect.assignment s.front s.checked ready⟩

-- A source-only assignment still needs admission by the requested backend.
def Available (mode : Mode) (text : String) : Prop :=
  match mode with
  | .plain => (GoldPlainPrior.source text).isSome
  | .padded => (GoldAdmission.select .padded text).isSome

theorem admitted_iff {text : String} {p : Record.Plan} {words : List Nat}
    (decoded : TextRecord.decodePlan text = some p)
    (checked : Record.check p words = true)
    (hash : Suite) (mode : Mode) :
    (∃ job, GoldAdmission.prepareWriter hash 256 mode text.toUTF8 (GoldValues.encode words) = .ok job) ↔
      Available mode text := by
  have parsed := GoldValues.accepted (GoldValues.plan_size decoded) (Utf8.roundtrip _) decoded checked
  have bound := (GoldWire.canonical decoded).1
  cases mode with
  | plain =>
    obtain ⟨r,chosen,native⟩ := GoldAdmission.select_plain decoded
    rw [GoldAdmission.writer_native bound chosen native]
    cases hit : GoldPlainPrior.source text with
    | none => simp [GoldWriterInput.prepare,parsed,hit,Available]
    | some pair =>
      obtain ⟨_,_⟩ := pair
      simp [GoldWriterInput.prepare,parsed,hit,Available]
  | padded =>
    cases hit : GoldAdmission.select .padded text with
    | none =>
      simp [GoldAdmission.prepareWriter,GoldVerifierInput.decode_iff.mpr bound,
        GoldAdmission.routeBytes,hit,Available]
    | some r =>
      have same := Option.some.inj (decoded.symm.trans r.parsed)
      have checked : Record.check r.original words := by rw [← same]; exact checked
      obtain ⟨_,_,cross⟩ := GoldAdmission.crossing hit ⟨_,parsed,checked⟩
      exact iff_of_true ⟨_,GoldAdmission.Crossing.prepared hit cross hash⟩ (by simp [Available,hit])

-- The ordinary and ordered class plans use the same arithmetic
-- admission checks as a graph projected onto that plan.
theorem ready_iff (hash : Suite) (mode : Mode) :
    (∃ job, writer hash mode (.modules snap) = .ok job) ↔
      ∃ s, ModuleSearch.solve snap = .ok s ∧ Available mode s.t.text := by
  cases step : ModuleSearch.solve snap with
  | error reason =>
    rw [(refused hash mode step).1]
    simp
  | ok s =>
    rw [writer_eq hash mode step]
    simpa using admitted_iff s.t.decoded s.checked hash mode

section Relative
variable {path src : String} {bytes : ByteArray} (raw : GoldSpine.Original bytes src)
    (s : LFRelativeSearch.Solution path src)

-- Ordinary application plans have their own admission policy. The
-- original relative and ground compilers still guarantee native jobs.
theorem file_bounds (t : LFRelativeSearch.Target src path)
    (selected : LFRelativeRoute.select path src = some t.selection)
    (prior : Applications.target src path = none) :
    Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape ∧
      GoldTrial.cap t.tape = 0 := by
  cases t with
  | relative u => exact GoldRelative.relative_bounds u
  | ground u => exact u.admission
  | bridge old _ _ | ordinary old _ _ | indexed old _ _ =>
    have found := (LFRelativeRoute.legacy_iff (t := old)).mp selected
    rw [prior] at found
    contradiction

theorem file_admitted (t : LFRelativeSearch.Target src path)
    (selected : LFRelativeRoute.select path src = some t.selection)
    (prior : Applications.target src path = none) (mode : Mode) :
    ∃ r, GoldAdmission.select mode t.text = some r ∧ r.lowered = false :=
  GoldRelative.native_route t.decoded (file_bounds t selected prior) mode

-- Legacy tapes retain their old suffix. They do not carry the mode
-- tag of the producer's auxiliary ground problem.
def Framed (t : LFRelativeSearch.Target src path) : Prop :=
  match t.selection with
  | .legacy u => ∃ front, u.program.tape.slots = front ++ Compare.publicWords src
  | .relative u => LFRelative.SourceFrame.recover u.tape.slots = some (src,path.endsWith ".lno")
  | .ground u => LFRelative.Ground.SourceFrame.recover u.tape.slots = some (src,path.endsWith ".lno")

theorem recovered (t : LFRelativeSearch.Target src path) : Framed t := by
  cases t with
  | bridge old _ _ | ordinary old _ _ | indexed old _ _ => exact old.program.bound
  | relative u => exact LFRelativeRoute.relative_source u
  | ground u => exact LFRelativeRoute.ground_source u

#print axioms file_bounds
#print axioms file_admitted
#print axioms recovered
include raw

theorem relative_native (prior : Applications.target src path = none)
    (hash : Suite) (mode : Mode) :
    writer hash mode (.file path bytes) =
      GoldWriterInput.prepare hash 256 mode s.t.text.toUTF8 (GoldValues.encode s.words) := by
  obtain ⟨_,selected,orig⟩ := file_admitted s.t s.selected prior mode
  rw [relative_writer_eq hash mode raw s.chosen]
  exact GoldAdmission.writer_native (GoldWire.canonical s.t.decoded).1 selected orig hash 256 _

theorem relative_issue_eq (prior : Applications.target src path = none)
    (hash : Suite) (mode : Mode) (tape : Bytes) :
    issue hash mode (.file path bytes) tape =
      GoldProducer.issue hash mode s.t.text.toUTF8 (GoldValues.encode s.words) tape := by
  rw [issue,relative_native raw s prior]
  rfl

theorem relative_same_job {graph : ByteArray}
    (same : GoldLFAdmission.project (.file path bytes) graph = some (s.t.text,s.text))
    (hash : Suite) (mode : Mode) :
    GoldLFAdmission.writer hash 256 mode (.file path bytes) graph =
      writer hash mode (.file path bytes) := by
  rw [GoldLFAdmission.writer,same,relative_writer_eq hash mode raw s.chosen]
  rfl

theorem relative_meaning :
    GoldLFAdmission.compile (.file path bytes) = some (.relative,s.t.text) ∧
    GoldLFAdmission.Holds (.file path bytes) .relative ∧
    Framed s.t ∧
    GoldWriterInput.parse s.t.text.toUTF8 (GoldValues.encode s.words) = .ok (s.t.text,s.words) ∧
    s.Evidence := by
  have plan : GoldRelative.plan bytes path = some s.t.text :=
    GoldRelative.plan_iff.mpr ⟨_,raw,_,s.selected,rfl⟩
  have ok := (GoldRelative.established_iff raw s.selected).mpr ⟨_,s.checked⟩
  exact ⟨by rw [GoldLFAdmission.compile,plan]; rfl,
    ⟨rfl,GoldRelative.inhabited ok⟩,recovered s.t,s.parsed,s.evidence⟩

-- A prior proposal supplies an LF caller. If unavailable, the original
-- mixed compiler supplies checked evidence on the same public tape.
theorem bridge_meaning {old : Applications.Target src path}
    {p : LFRelative.Preflight src path} {parsed}
    (chosen : s.t = .bridge old p parsed) :
    GoldLFAdmission.compile (.file path bytes) = some (.relative,old.text) ∧
    GoldSpine.Established bytes path ∧ Record.check old.program.tape s.words = true ∧
      ((∃ e, LFProducer.recover old p s.words = some e ∧ LFProducer.Proposed old p e ∧
        ∃ u, p.s.signature.check p.s.goal e = some u ∧ Usage.run u [] = some []) ∨
        (LFProducer.solve old p = none ∧ LFRelativeSearch.Retained old s.words)) := by
  have compiled := (relative_meaning raw s).1
  have selected := s.selected
  have checked := s.checked
  have solved := s.solved
  rw [chosen] at compiled selected checked solved
  have built := (LFRelativeRoute.legacy_iff (t := old)).mp selected
  refine ⟨compiled,(GoldSpine.established_iff raw built).mpr ⟨_,checked⟩,checked,?_⟩
  rcases LFRelativeSearch.bridge_ok.mp solved with h|⟨miss,h⟩
  · exact .inl (LFProducer.solved_caller h)
  · exact .inr ⟨miss,LFRelativeSearch.retained h⟩

theorem indexed_meaning {old : Applications.Target src path} {off mixed}
    (chosen : s.t = .indexed old off mixed) :
    GoldLFAdmission.compile (.file path bytes) = some (.relative,old.text) ∧
    GoldSpine.Established bytes path ∧ Record.check old.program.tape s.words = true ∧
    LFRelativeSearch.Retained old s.words := by
  have compiled := (relative_meaning raw s).1
  have selected := s.selected
  have checked := s.checked
  have solved := s.solved
  rw [chosen] at compiled selected checked solved
  have built := (LFRelativeRoute.legacy_iff (t := old)).mp selected
  exact ⟨compiled,(GoldSpine.established_iff raw built).mpr ⟨_,checked⟩,checked,
    LFRelativeSearch.retained (LFRelativeSearch.first_ok.mp solved)⟩

#print axioms indexed_meaning

#print axioms bridge_meaning

theorem ordinary_meaning {old : Applications.Target src path} {off supported}
    (chosen : s.t = .ordinary old off supported) :
    GoldLFAdmission.compile (.file path bytes) = some (.relative,old.text) ∧
    GoldSpine.Established bytes path ∧ Record.check old.program.tape s.words = true ∧
      ∃ e t, LFProducer.CoreCaller.propose old = some e ∧
        LFProducer.CoreCaller.recover old s.words = some t ∧
        LFProducer.CoreCaller.Exact old s.words t e := by
  have compiled := (relative_meaning raw s).1
  have selected := s.selected
  have checked := s.checked
  have solved := s.solved
  rw [chosen] at compiled selected checked solved
  have built := (LFRelativeRoute.legacy_iff (t := old)).mp selected
  obtain ⟨e,proposed,projected⟩ := LFRelativeSearch.ordinary_ok solved
  obtain ⟨t,read,exactTerm⟩ := LFProducer.CoreCaller.project_exact projected
  exact ⟨compiled,(GoldSpine.established_iff raw built).mpr ⟨_,checked⟩,checked,
    e,t,proposed,read,exactTerm⟩

#print axioms ordinary_meaning

-- A successful source-only job witnesses the same charge accounting
-- as an assignment supplied by an explicit graph.
theorem linear_meaning {t : LFRelative.Ground.Target src path}
    {spec : LFRelative.Ground.Open.Spec}
    (chosen : s.t = .ground t) (opened : t.spec = some spec) :
    GoldLFAdmission.compile (.file path bytes) = some (.relative,t.text) ∧
      Record.check t.tape s.words = true ∧
      ∃ e, t.read s.words = some e ∧ GoldRelative.LinearWitness t spec e := by
  have compiled := (relative_meaning raw s).1
  have checked := s.checked
  rw [chosen] at compiled checked
  obtain ⟨e,term,_⟩ := t.extract checked
  exact ⟨compiled,checked,e,term,(GoldRelative.linear_record opened).mp ⟨s.words,checked,term⟩⟩

-- A completed negative search excludes both sources of assignments
-- for this public plan, without making a claim about deeper trees.
theorem linear_refusal {height : Nat}
    (miss : LFRelativeSearch.solve path src = .error (.bounded height)) :
    ¬ GoldRelative.Established bytes path ∧
    (∀ h mode tape, issue h mode (.file path bytes) tape = none) ∧
    ∀ h mode graph tape, GoldLFAdmission.issue h mode (.file path bytes) graph tape = none := by
  obtain ⟨t,built,_,_,empty,noGraph⟩ := LFRelativeSearch.bounded miss
  refine ⟨fun yes => empty ((GoldRelative.established_iff raw built).mp yes),
    fun h mode => (relative_refused h mode raw miss).2,?_⟩
  intro h mode graph tape
  apply GoldLFAdmission.project_none
  cases hit : GoldSpine.decode graph <;>
    simp [GoldLFAdmission.project,GoldRelative.project,GoldSpine.decode_iff.mpr raw,hit,
      built,LFRelativeRoute.Selection.record,noGraph]

#print axioms linear_refusal
#print axioms linear_meaning

theorem relative_reader (prior : Applications.target src path = none)
    (hash : Suite) (mode : Mode) :
    GoldLFAdmission.prepare hash 256 mode (.file path bytes) =
      .ok (.relative,GoldVerifierInput.reader hash 256 mode s.t.text) := by
  obtain ⟨_,selected,orig⟩ := file_admitted s.t s.selected prior mode
  exact GoldLFAdmission.prepare_iff.mpr ⟨_,(relative_meaning raw s).1,
    (GoldAdmission.reader_native selected orig ..).symm⟩

theorem file_ready_iff (hash : Suite) (mode : Mode) (path : String) :
    (∃ job, writer hash mode (.file path bytes) = .ok job) ↔
      ∃ s, LFRelativeSearch.solve path src = .ok s ∧ Available mode s.t.text := by
  cases step : LFRelativeSearch.solve path src with
  | error reason =>
    rw [(relative_refused hash mode raw step).1]
    simp
  | ok result =>
    rw [relative_writer_eq hash mode raw step]
    simpa using admitted_iff result.t.decoded result.checked hash mode

#print axioms file_ready_iff

-- The two prior searchable file compilers guarantee successful admission.
theorem relative_ready_iff (hash : Suite) (mode : Mode) (path : String)
    (prior : Applications.target src path = none) :
    (∃ job, writer hash mode (.file path bytes) = .ok job) ↔
      ∃ s, LFRelativeSearch.solve path src = .ok s := by
  cases step : LFRelativeSearch.solve path src with
  | error reason =>
    rw [(relative_refused hash mode raw step).1]
    simp
  | ok result =>
    rw [relative_native raw result prior]
    obtain ⟨support,limits,cap⟩ := file_bounds result.t result.selected prior
    exact iff_of_true (ready result.t.decoded result.checked support limits cap hash mode)
      ⟨result,rfl⟩

#print axioms relative_native
#print axioms relative_issue_eq
#print axioms relative_same_job
#print axioms relative_meaning
#print axioms relative_reader
#print axioms relative_ready_iff
end Relative

-- Successful search on a file establishes only a relative judgment.
-- Module claims come from the same public compiler used by the reader.
def searchClaim : Source → GoldModules.Claim
  | .file .. => .relative
  | .modules snap => ((ModuleApplications.target snap).map GoldModules.classify).getD .refined

inductive Origin : Source → String → List Nat → Prop where
  | file {path src : String} {bytes : ByteArray} (raw : GoldSpine.Original bytes src)
      (s : LFRelativeSearch.Solution path src) : Origin (.file path bytes) s.t.text s.words
  | modules {snap} (s : ModuleSearch.Solution snap) : Origin (.modules snap) s.t.text s.words

theorem Origin.public {text words} (found : Origin input text words) :
    GoldLFAdmission.compile input = some (searchClaim input,text) ∧
    GoldLFAdmission.Holds input (searchClaim input) ∧
    ∃ p, TextRecord.decodePlan text = some p ∧ Record.check p words = true := by
  cases found with
  | file raw s =>
    obtain ⟨compiled,holds,_⟩ := relative_meaning raw s
    exact ⟨compiled,holds,_,s.t.decoded,s.checked⟩
  | modules s =>
    simp only [GoldLFAdmission.compile,searchClaim,s.compiled,Option.map_some,Option.getD_some]
    exact ⟨trivial,s.established,_,s.t.decoded,s.checked⟩

theorem Origin.reader_eq {text words} (found : Origin input text words)
    (hash : Suite) (mode : Mode) :
    GoldLFAdmission.prepare hash 256 mode input = .ok
      (searchClaim input,GoldAdmission.prepareReader hash 256 mode text) :=
  GoldLFAdmission.prepare_iff.mpr ⟨_,found.public.1,rfl⟩

theorem Origin.job_eq {text words} (found : Origin input text words)
    (hash : Suite) (mode : Mode) :
    writer hash mode input =
      GoldAdmission.prepareWriter hash 256 mode text.toUTF8 (GoldValues.encode words) := by
  cases found with
  | file raw s => exact relative_writer_eq hash mode raw s.chosen
  | modules s => exact writer_eq hash mode s.chosen

-- Both the reader and the writer use admission on the original plan.
-- Only its selected arithmetic route can change the prover's words.
theorem origin (sent : issue hash mode input tape = some proof) :
    ∃ text words, Origin input text words ∧ ∃ r : GoldAdmission.Route mode text, ∃ ys,
      GoldAdmission.select mode text = some r ∧ r.encode words = some ys ∧
      Record.check r.plan ys = true ∧
      GoldProducer.issue hash mode r.text.toUTF8 (GoldValues.encode ys) tape = some proof := by
  have solved : ∃ text words, Origin input text words := by
    cases input with
    | file path bytes =>
      cases decoded : GoldSpine.decode bytes with
      | none => simp [issue,writer,decoded,Except.toOption] at sent
      | some src =>
        have raw := GoldSpine.decode_iff.mp decoded
        cases step : LFRelativeSearch.solve path src with
        | error reason => rw [(relative_refused hash mode raw step).2] at sent; contradiction
        | ok s => exact ⟨_,_,.file raw s⟩
    | modules snap =>
      cases found : ModuleSearch.solve snap with
      | error reason => rw [(refused hash mode found).2] at sent; contradiction
      | ok s => exact ⟨_,_,.modules s⟩
  obtain ⟨text,words,source⟩ := solved
  obtain ⟨_,_,p,decoded,checked⟩ := source.public
  have out : GoldAdmission.issue hash mode text.toUTF8 (GoldValues.encode words) tape =
      some proof := by rw [issue,source.job_eq] at sent; exact sent
  have bound := (GoldWire.canonical decoded).1
  cases selected : GoldAdmission.select mode text with
  | none => rw [GoldAdmission.issue_none bound selected] at out; contradiction
  | some r =>
    have parsed := GoldValues.accepted bound.1 bound.2 decoded checked
    cases Option.some.inj (r.parsed.symm.trans decoded)
    obtain ⟨ys,mapped,ok⟩ := r.total checked
    rw [GoldAdmission.issue_eq selected rfl parsed checked mapped] at out
    exact ⟨_,_,source,r,ys,selected,mapped,ok,out⟩

theorem verified (law : NativeJoint.Xof hash)
    (sent : issue hash mode input tape = some proof) :
    GoldLFAdmission.read input mode hash proof = true ∧
      GoldLFAdmission.Holds input (searchClaim input) := by
  obtain ⟨_,_,found,r,_,selected,_,_,out⟩ := origin sent
  obtain ⟨compiled,holds,_⟩ := found.public
  have pub : GoldProjection.Public r.plan r.text (GoldWire.read r.text.toUTF8 none) :=
    ⟨r.decoded,fun _ _ _ => rfl⟩
  rw [GoldLFAdmission.read_eq compiled,GoldAdmission.reader_eq selected]
  exact ⟨(GoldWire.verdict (rel := none) (q := none) (GoldWire.canonical r.decoded).1
    trivial hash mode proof).symm.trans (pub.issued law out),holds⟩

-- On the two successful bounded IO traces the unchanged LF reader
-- accepts exactly the returned packet, with no unread suffix.
theorem streamed {ε σ δ τ : Type}
    {pull : BoundedRead.Pull ε σ} {entropy : σ → Bytes → Prop} {i j : σ}
    {get : BoundedRead.Pull δ τ} {file : τ → Bytes → Prop} {u v : τ}
    {claim : GoldModules.Claim} {r : GoldVerifierInput.Read} {result : Bool}
    (law : NativeJoint.Xof hash)
    (start : writer hash mode input = .ok job)
    (random : BoundedRead.Law pull entropy) (available : entropy i tape)
    (out : BoundedRead.issue pull job i = .ok (.ok (some proof)) j)
    (prepared : GoldLFAdmission.prepare hash 256 mode input = .ok (claim,r))
    (reading : BoundedRead.Law get file) (opened : file u proof)
    (finished : BoundedRead.stream get r u = .ok result v) :
    claim = searchClaim input ∧ result = true ∧ file v [] ∧ GoldLFAdmission.Holds input (searchClaim input) := by
  have sent : issue hash mode input tape = some proof := by
    rw [issue,start]
    exact (BoundedRead.issue_ok random available out).1.symm
  obtain ⟨pass,holds⟩ := verified law sent
  obtain ⟨_,_,found,_,_,selected,_⟩ := origin sent
  rw [GoldLFAdmission.read,prepared] at pass
  have accepted := (BoundedRead.stream_ok reading opened finished).1.trans pass
  rw [found.reader_eq hash mode,GoldAdmission.prepareReader,selected] at prepared
  cases prepared
  subst result
  exact ⟨rfl,rfl,BoundedRead.accepted_end reading opened finished,holds⟩

#print axioms native
#print axioms reader
#print axioms issue_eq
#print axioms same_job
#print axioms refined_ready_iff
#print axioms mixed_native
#print axioms mixed_ready_iff
#print axioms mixed_graph_iff
#print axioms module_same_job
#print axioms plain_source
#print axioms admitted_iff
#print axioms ready_iff
#print axioms meaning
#print axioms Origin.job_eq
#print axioms Origin.reader_eq
#print axioms Origin.public
#print axioms origin
#print axioms verified
#print axioms streamed
end No.GoldLFSearch
