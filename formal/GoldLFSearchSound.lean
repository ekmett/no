import GoldLFSearch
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

private def plain (s : Solution snap) : GoldShared.PlainSource s.t.tape s.t.text := by
  obtain ⟨supported,limits⟩ := FlowBound.refined_sizes s.t s.r s.front
  have room := limits.early
  unfold GoldRequest.scalarBytes at room
  refine ⟨⟨s.t.text,s.t.decoded,supported,?_,by omega⟩,rfl⟩
  simp only [Compare.supported,Bool.and_eq_true,decide_eq_true_eq] at supported
  exact Nat.le_trans (AffinePartition.active_order (Compare.compile s.t.tape)
    (CompareWidths.profile s.t.tape).allow).1.length_le
      (Nat.le_trans (List.length_filterMap_le ..) supported.1.2)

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
    cases mode with
    | plain =>
      obtain ⟨src,same⟩ := plain s
      have read := GoldPlainPrior.source_ok src
      rw [same] at read
      have parsed : GoldWriterInput.parse s.t.text.toUTF8 (GoldValues.encode s.words) =
          .ok (s.t.text,s.words) := s.parsed
      simp [GoldWriterInput.prepare,parsed,read]
    | padded => exact (FlowBound.padded_inputs s.t s.r s.front s.checked hash 256).1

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

-- Every emitted packet comes from the exact assignment obtained by
-- search, using the same suite and tape as the existing producer.
theorem origin (sent : issue hash mode input tape = some proof) :
    ∃ snap, input = .modules snap ∧ ∃ s : Solution snap,
      solve snap = .ok s ∧
      GoldProducer.issue hash mode s.t.text.toUTF8 (GoldValues.encode s.words) tape = some proof := by
  cases input with
  | file => contradiction
  | modules snap =>
    cases found : solve snap with
    | error reason => rw [(refused hash mode found).2] at sent; contradiction
    | ok s => exact ⟨snap,rfl,s,found,(issue_eq s hash mode tape).symm.trans sent⟩

theorem verified (law : NativeJoint.Xof hash)
    (sent : issue hash mode input tape = some proof) :
    GoldLFAdmission.read input mode hash proof = true ∧ GoldLFAdmission.Holds input .refined := by
  obtain ⟨snap,rfl,s,_,out⟩ := origin sent
  have pub : GoldProjection.Public s.t.tape s.t.text (GoldLFAdmission.read (.modules snap)) := by
    refine ⟨s.t.decoded,fun m h b => ?_⟩
    rw [GoldLFAdmission.read,reader s h m]
    exact (GoldVerifierInput.reader_eq h 256 m s.t.text b).trans
      (GoldWire.verdict (rel:=none) (q:=none) (GoldWire.canonical s.t.decoded).1 trivial h m b).symm
  exact ⟨pub.issued law out,s.established⟩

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
    claim = .refined ∧ result = true ∧ file v [] ∧ GoldLFAdmission.Holds input .refined := by
  have sent : issue hash mode input tape = some proof := by
    rw [issue,start]
    exact (BoundedRead.issue_ok random available out).1.symm
  obtain ⟨pass,holds⟩ := verified law sent
  obtain ⟨snap,rfl,s,_,_⟩ := origin sent
  rw [GoldLFAdmission.read,prepared] at pass
  have accepted := (BoundedRead.stream_ok reading opened finished).1.trans pass
  rw [reader s hash mode] at prepared
  cases prepared
  subst result
  exact ⟨rfl,rfl,BoundedRead.accepted_end reading opened finished,holds⟩

#print axioms native
#print axioms reader
#print axioms issue_eq
#print axioms same_job
#print axioms ready_iff
#print axioms meaning
#print axioms origin
#print axioms verified
#print axioms streamed
end No.GoldLFSearch
