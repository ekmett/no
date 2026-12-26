import GoldLFSearch
import LFRelativeSearchSound
import RefinedSourceSolveSound
import GoldLFAdmissionSound
import BoundedRead

/- For both modes, the original public target selects the verifier.
   A checked solution always gives a job. The sampler may still refuse.
   Relate the actual writer stream to replay on the same source. -/
namespace No.GoldLFSearch
set_option autoImplicit false
open GoldLFAdmission (Source)
open RefinedSourceSolve (solve Solution)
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
  rw [writer_eq hash mode s.chosen]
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
  rw [GoldLFAdmission.writer,same,writer_eq hash mode s.chosen]
  rfl

private theorem ready {p : Record.Plan} {text : String} {xs : List Nat}
    (decoded : TextRecord.decodePlan text = some p)
    (checked : Record.check p xs = true) (supported : Compare.supported p = true)
    (limits : ProtectedSetup.Limits p) (zero : GoldTrial.cap p = 0)
    (hash : Suite) (mode : Mode) :
    ∃ job, GoldWriterInput.prepare hash 256 mode text.toUTF8 (GoldValues.encode xs) = .ok job := by
  have parsed := GoldValues.accepted (GoldValues.plan_size decoded) (Utf8.roundtrip _) decoded checked
  cases mode with
  | plain =>
    have room := limits.early
    unfold GoldRequest.scalarBytes at room
    have active : GoldRequest.active p ≤ 16384 := by
      simp only [Compare.supported,Bool.and_eq_true,decide_eq_true_eq] at supported
      exact Nat.le_trans (AffinePartition.active_order (Compare.compile p)
        (CompareWidths.profile p).allow).1.length_le
          (Nat.le_trans (List.length_filterMap_le ..) supported.1.2)
    let src : GoldPlain.Source p := ⟨text,decoded,supported,active,by omega⟩
    have read : GoldPlainPrior.source text = some ⟨p,src⟩ := GoldPlainPrior.source_ok src
    simp [GoldWriterInput.prepare,parsed,read]
  | padded =>
    let src : SingleRelease.Source p := ⟨text,256,decoded,supported,beq_iff_eq.mpr zero,limits⟩
    have read : GoldPaddedWriter.source 256 text = some ⟨p,src⟩ := GoldPaddedWriter.source_ok src
    simp [GoldWriterInput.prepare,parsed,read]

-- This is reachability by one nonempty word, without a length
-- premise. Preparation is deterministic. Issuance can still refuse.
theorem ready_iff (hash : Suite) (mode : Mode) :
    (∃ job, writer hash mode (.modules snap) = .ok job) ↔
      ∃ t : ModuleApplications.Target snap, ModuleApplications.target snap = some t ∧
        ∃ r, t.front = .refined r ∧ RefinedCorrect.Reachable r := by
  cases step : solve snap with
  | error reason =>
    rw [(refused hash mode step).1]
    constructor
    · rintro ⟨_,bad⟩
      contradiction
    rintro ⟨t,built,r,front,path⟩
    cases reason with
    | unsupported =>
      exact (RefinedSourceSolve.unsupported_iff.mp step ⟨t,built,r,front⟩).elim
    | unreachable =>
      exact ((RefinedSourceSolve.unreachable_iff built front).mp step path).elim
  | ok s =>
    rw [native s]
    constructor
    · intro _
      exact ⟨s.t,s.compiled,s.r,s.front,(RefinedCorrect.reachable_iff s.compiled s.front).mpr
        ((RefinedCorrect.holds_iff s.front).mp s.established)⟩
    intro _
    obtain ⟨supported,limits⟩ := FlowBound.refined_sizes s.t s.r s.front
    exact ready s.t.decoded s.checked supported limits
      (FlowBound.refined_cap s.t s.r s.front) hash mode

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

section Relative
variable {path src : String} {bytes : ByteArray} (raw : GoldSpine.Original bytes src)
    (s : LFRelativeSearch.Solution path src)

-- Both file targets retain the original byte frame and use native
-- admission. Only their syntax tags and application evidence differ.
theorem file_bounds (t : LFRelativeSearch.Target src path) :
    Compare.supported t.tape = true ∧ ProtectedSetup.Limits t.tape ∧
      GoldTrial.cap t.tape = 0 := by
  cases t with
  | relative u => exact GoldRelative.relative_bounds u
  | ground u => exact u.admission

theorem file_admitted (t : LFRelativeSearch.Target src path) (mode : Mode) :
    ∃ r, GoldAdmission.select mode t.text = some r ∧ r.lowered = false :=
  GoldRelative.native_route t.decoded (file_bounds t) mode

def fileFrame : LFRelativeSearch.Target src path → Record.Slots → Option (String × Bool)
  | .relative _ => LFRelative.SourceFrame.recover
  | .ground _ => LFRelative.Ground.SourceFrame.recover

theorem recovered (t : LFRelativeSearch.Target src path) :
    fileFrame t t.tape.slots = some (src,path.endsWith ".lno") := by
  cases t with
  | relative u => exact LFRelativeRoute.relative_source u
  | ground u => exact LFRelativeRoute.ground_source u

#print axioms file_bounds
#print axioms file_admitted
#print axioms recovered
include raw

theorem relative_native (hash : Suite) (mode : Mode) :
    writer hash mode (.file path bytes) =
      GoldWriterInput.prepare hash 256 mode s.t.text.toUTF8 (GoldValues.encode s.words) := by
  obtain ⟨_,selected,orig⟩ := file_admitted s.t mode
  rw [relative_writer_eq hash mode raw s.chosen]
  exact GoldAdmission.writer_native (GoldWire.canonical s.t.decoded).1 selected orig hash 256 _

theorem relative_issue_eq (hash : Suite) (mode : Mode) (tape : Bytes) :
    issue hash mode (.file path bytes) tape =
      GoldProducer.issue hash mode s.t.text.toUTF8 (GoldValues.encode s.words) tape := by
  rw [issue,relative_native raw s]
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
    fileFrame s.t s.t.tape.slots = some (src,path.endsWith ".lno") ∧
    GoldWriterInput.parse s.t.text.toUTF8 (GoldValues.encode s.words) = .ok (s.t.text,s.words) ∧
    ∃ e, s.t.read s.words = some e ∧ s.t.Solution e := by
  have plan : GoldRelative.plan bytes path = some s.t.text :=
    GoldRelative.plan_iff.mpr ⟨_,raw,_,s.selected,rfl⟩
  have ok := (GoldRelative.established_iff raw s.selected).mpr ⟨_,s.checked⟩
  exact ⟨by rw [GoldLFAdmission.compile,plan]; rfl,
    ⟨rfl,GoldRelative.inhabited ok⟩,recovered s.t,s.parsed,s.t.extract s.checked⟩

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

theorem relative_reader (hash : Suite) (mode : Mode) :
    GoldLFAdmission.prepare hash 256 mode (.file path bytes) =
      .ok (.relative,GoldVerifierInput.reader hash 256 mode s.t.text) := by
  obtain ⟨_,selected,orig⟩ := file_admitted s.t mode
  exact GoldLFAdmission.prepare_iff.mpr ⟨_,(relative_meaning raw s).1,
    (GoldAdmission.reader_native selected orig ..).symm⟩

-- A timeout of bounded search does not imply the plan has no solution.
theorem relative_ready_iff (hash : Suite) (mode : Mode) (path : String) :
    (∃ job, writer hash mode (.file path bytes) = .ok job) ↔
      ∃ s, LFRelativeSearch.solve path src = .ok s := by
  cases step : LFRelativeSearch.solve path src with
  | error reason =>
    rw [(relative_refused hash mode raw step).1]
    simp
  | ok result =>
    rw [relative_native raw result]
    obtain ⟨support,limits,cap⟩ := file_bounds result.t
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
-- Module search still selects exclusively the checked refinement branch.
def searchClaim : Source → GoldModules.Claim
  | .file .. => .relative
  | .modules .. => .refined

inductive Origin : Source → String → List Nat → Prop where
  | file {path src : String} {bytes : ByteArray} (raw : GoldSpine.Original bytes src)
      (s : LFRelativeSearch.Solution path src) : Origin (.file path bytes) s.t.text s.words
  | modules {snap} (s : Solution snap) : Origin (.modules snap) s.t.text s.words

theorem Origin.reader_eq {text words} (found : Origin input text words)
    (hash : Suite) (mode : Mode) :
    GoldLFAdmission.prepare hash 256 mode input = .ok
      (searchClaim input,GoldVerifierInput.reader hash 256 mode text) := by
  cases found with
  | file raw s => exact relative_reader raw s hash mode
  | modules s => exact reader s hash mode

private theorem public_of_reader {p : Record.Plan} {text : String}
    (decoded : TextRecord.decodePlan text = some p)
    (prepared : ∀ h m, GoldLFAdmission.prepare h 256 m input =
      .ok (searchClaim input,GoldVerifierInput.reader h 256 m text)) :
    GoldProjection.Public p text (GoldLFAdmission.read input) := by
  refine ⟨decoded,fun m h b => ?_⟩
  rw [GoldLFAdmission.read,prepared]
  exact (GoldVerifierInput.reader_eq h 256 m text b).trans
    (GoldWire.verdict (rel:=none) (q:=none) (GoldWire.canonical decoded).1 trivial h m b).symm

theorem Origin.public {text words} (found : Origin input text words) :
    GoldLFAdmission.compile input = some (searchClaim input,text) ∧
    GoldLFAdmission.Holds input (searchClaim input) ∧
      ∃ p, GoldProjection.Public p text (GoldLFAdmission.read input) ∧
        Record.check p words = true := by
  cases found with
  | file raw s =>
    obtain ⟨compiled,holds,_⟩ := relative_meaning raw s
    exact ⟨compiled,holds,_,public_of_reader s.t.decoded (relative_reader raw s),s.checked⟩
  | modules s =>
    obtain ⟨compiled,holds,_⟩ := meaning s
    exact ⟨compiled,holds,_,public_of_reader s.t.decoded (reader s),s.checked⟩

-- The same suite and tape are used by the existing producer on the
-- exact assignment recovered from the selected source.
theorem origin (sent : issue hash mode input tape = some proof) :
    ∃ text words, Origin input text words ∧
      GoldProducer.issue hash mode text.toUTF8 (GoldValues.encode words) tape = some proof := by
  cases input with
  | file path bytes =>
    cases decoded : GoldSpine.decode bytes with
    | none => simp [issue,writer,decoded,Except.toOption] at sent
    | some src =>
      have raw := GoldSpine.decode_iff.mp decoded
      cases step : LFRelativeSearch.solve path src with
      | error reason => rw [(relative_refused hash mode raw step).2] at sent; contradiction
      | ok s => exact ⟨_,_,.file raw s,(relative_issue_eq raw s hash mode tape).symm.trans sent⟩
  | modules snap =>
    cases found : solve snap with
    | error reason => rw [(refused hash mode found).2] at sent; contradiction
    | ok s => exact ⟨_,_,.modules s,(issue_eq s hash mode tape).symm.trans sent⟩

theorem verified (law : NativeJoint.Xof hash)
    (sent : issue hash mode input tape = some proof) :
    GoldLFAdmission.read input mode hash proof = true ∧
      GoldLFAdmission.Holds input (searchClaim input) := by
  obtain ⟨_,_,found,out⟩ := origin sent
  obtain ⟨_,holds,_,pub,_⟩ := found.public
  exact ⟨pub.issued law out,holds⟩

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
  obtain ⟨_,_,found,_⟩ := origin sent
  rw [GoldLFAdmission.read,prepared] at pass
  have accepted := (BoundedRead.stream_ok reading opened finished).1.trans pass
  rw [found.reader_eq hash mode] at prepared
  cases prepared
  subst result
  exact ⟨rfl,rfl,BoundedRead.accepted_end reading opened finished,holds⟩

#print axioms native
#print axioms reader
#print axioms issue_eq
#print axioms same_job
#print axioms ready_iff
#print axioms meaning
#print axioms Origin.reader_eq
#print axioms Origin.public
#print axioms origin
#print axioms verified
#print axioms streamed
end No.GoldLFSearch
