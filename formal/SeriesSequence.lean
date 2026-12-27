import GoldOpenLawRelease
import SeriesCommands
import SeriesStreamRelease

/- A series position uses the ordinary Gold spine dispatch on the
   original file. Only the comparison indexes requests by bytes. -/
namespace No.Series.Adaptive.Stream.Sequence
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open GoldLFSearchPrivacy (Request Policy)
open GoldSpineDispatch (sequenceAssignment)
open GoldOpenLaw (writeSource readSource)
open GoldAdmissionStream (Input)
open LinkedBatch (Link Caller)
open NativeCalls (Program)

-- These tags never enter the source, graph, proof file or oracle.
-- In particular an empty supplied graph still requests projection.
def pack : Request → ByteArray
  | none => ⟨#[0]⟩
  | some g => ⟨(1 :: g.data.toList).toArray⟩

def unpack (v : ByteArray) : Option Request :=
  match v.data.toList with
  | [0] => some none
  | 1 :: bytes => some (some ⟨bytes.toArray⟩)
  | _ => none

theorem unpack_pack (q : Request) : unpack (pack q) = some q := by
  cases q with
  | none => rfl
  | some g => cases g; simp [pack,unpack]

theorem unpack_iff {v : ByteArray} {q : Request} : unpack v = some q ↔ pack q = v := by
  constructor
  · cases v with
    | mk a =>
      unfold unpack
      generalize e : a.toList = bs
      have same : a = bs.toArray := by rw [←e]
      split <;> intro hit <;> cases hit <;> simp [pack,same]
  · rintro rfl
    exact unpack_pack _

variable {source path : String} {input : ByteArray}
    (t : LFSequencePlan.Target source path) (raw : GoldSpine.decode input = some source)
    {A B : Type} {q : Request} {ws : List Nat}

def attempt (path : String) (input : ByteArray) (q : Request) (h : Suite) (tape : Bytes) :=
  (writeSource (.file path input) q h).toOption.bind fun job => GoldWriterInput.run job tape

include raw in
private theorem checked (hit : sequenceAssignment t q = .ok ws) (h : Suite) (tape : Bytes) :
    attempt path input q h tape =
      (GoldSpineDispatch.Sequence.link t).issue (GoldValues.encode ws) h tape := by
  obtain ⟨job,prepared,run⟩ := (GoldSpineDispatch.Sequence.prepared t raw hit).write h
  rw [attempt,prepared]
  exact run tape

noncomputable section

-- The public identities, link and allowed tape size are fixed even
-- for a source where no request can successfully prepare a job.
include raw in
def link : Link where
  X := String × ByteArray
  publicData := (path,input)
  P := (GoldSpineDispatch.Sequence.link t).P
  text := (GoldSpineDispatch.Sequence.link t).text
  src := (GoldSpineDispatch.Sequence.link t).src
  ready := fun v => ∃ req words, unpack v = some req ∧ sequenceAssignment t req = .ok words
  project := fun v => do
    let req ← unpack v
    let words ← (sequenceAssignment t req).toOption
    (GoldSpineDispatch.Sequence.link t).project (GoldValues.encode words)
  issue := fun v h tape => (unpack v).bind fun req => attempt path input req h tape
  read := (GoldSpineDispatch.Sequence.link t).read
  reader := (GoldSpineDispatch.Sequence.link t).reader
  writer := by
    rintro v ⟨req,words,tag,ok⟩
    obtain ⟨xs,hit,valid,same⟩ := (GoldSpineDispatch.Sequence.link t).writer
      (GoldSpineDispatch.Sequence.prepared t raw ok).eligible
    refine ⟨xs,?_,valid,?_⟩
    · simp only [tag,Option.bind_eq_bind,Option.bind_some,ok,Except.toOption]
      exact hit
    · intro h tape
      rw [tag]
      exact (checked t raw ok h tape).trans (same h tape)

theorem ready :
    (link t raw).ready (pack q) ↔ ∃ words, sequenceAssignment t q = .ok words := by
  constructor
  · rintro ⟨req,words,tag,ok⟩
    cases Option.some.inj ((unpack_pack q).symm.trans tag)
    exact ⟨_,ok⟩
  · rintro ⟨words,ok⟩
    exact ⟨q,words,unpack_pack q,ok⟩

theorem no_request : ¬(link t raw).ready ByteArray.empty := by
  rintro ⟨_,_,hit,_⟩
  contradiction

theorem issue_eq (q : Request) (h : Suite) (tape : Bytes) :
    (link t raw).issue (pack q) h tape = attempt path input q h tape := by
  change (unpack (pack q)).bind _ = _
  rw [unpack_pack]
  rfl

-- Reader equality is unconditional, including for an empty choice set.
theorem reader_eq (h : Suite) :
    readSource (.file path input) h =
      .ok (GoldVerifierInput.reader h 256 .padded (link t raw).text) := by
  have selected : ∃ r, GoldAdmission.select .padded t.text = some r :=
    ⟨_,(GoldSpineDispatch.Sequence.native t .padded).choose_spec.1⟩
  rw [readSource,GoldSpineDispatch.Sequence.reader t raw]
  change Except.ok (GoldAdmission.prepareReader h 256 .padded t.text) =
    Except.ok (GoldVerifierInput.reader h 256 .padded selected.choose.text)
  conv => lhs; rw [GoldAdmission.prepareReader,selected.choose_spec]

theorem prepared (ok : (link t raw).ready (pack q)) :
    GoldAdmissionStream.Prepared (link t raw) (pack q)
      (writeSource (.file path input) q) (readSource (.file path input)) := by
  obtain ⟨_,hit⟩ := (ready t raw).mp ok
  refine ⟨ok,?_,reader_eq t raw⟩
  intro h
  obtain ⟨job,built,run⟩ := (GoldSpineDispatch.Sequence.prepared t raw hit).write h
  exact ⟨job,built,fun tape =>
    (run tape).trans ((issue_eq t raw q h tape).trans (checked t raw hit h tape)).symm⟩

def command (request : Policy B) (entropy file : Input) : Command B where
  link := link t raw
  input := fun past => pack (request past)
  writer := fun past => writeSource (.file path input) (request past)
  reader := readSource (.file path input)
  entropy := entropy
  file := file
  prepared := fun _ ok => prepared t raw ok

variable (request : Policy B) (entropy file : Input) (past : BatchPolicy.History B)

theorem command_ready :
    let cmd := command t raw request entropy file
    cmd.link.ready (cmd.input past) ↔ ∃ words, sequenceAssignment t (request past) = .ok words :=
  ready t raw

theorem command_ready_iff (h : Suite) :
    let cmd := command t raw request entropy file
    cmd.link.ready (cmd.input past) ↔ ∃ job, cmd.writer past h = .ok job :=
  (ready t raw).trans (GoldSpineDispatch.Sequence.ready_iff t raw h .padded (request past)).symm

theorem issued (h : Suite) {tape : Bytes} (full : tape.length = GoldPaddedStream.limit (link t raw).P)
    (tail : Bytes) (ok : ∃ words, sequenceAssignment t (request past) = .ok words) :
    let cmd := command t raw request entropy file
    GoldAdmissionStream.issue entropy (cmd.writer past h) (tape ++ tail) =
      some (attempt path input (request past) h tape) := by
  rw [← issue_eq t raw]
  exact GoldAdmissionStream.issued entropy (prepared t raw ((ready t raw).mpr ok)) h full tail

theorem failed {why : String} (miss : sequenceAssignment t (request past) = .error why)
    (h : Suite) (bs : Bytes) :
    let cmd := command t raw request entropy file
    cmd.writer past h = .error why ∧ GoldAdmissionStream.issue entropy (cmd.writer past h) bs = none := by
  have rejected := GoldSpineDispatch.Sequence.refusal t raw miss h .padded
  exact ⟨rejected,by simp [command,writeSource,rejected,GoldAdmissionStream.issue,Except.toOption]⟩

#print axioms unpack_iff
#print axioms no_request
#print axioms ready
#print axioms issue_eq
#print axioms reader_eq
#print axioms prepared
#print axioms command_ready
#print axioms command_ready_iff
#print axioms issued
#print axioms failed

-- A recipient only needs the source and the proof. The request and
-- the existence of any successful writer are irrelevant here.
theorem verified (h : Suite) (proof : Bytes) :
    GoldAdmissionStream.verify file (readSource (.file path input) h) proof =
      some ((link t raw).read h proof) := by
  rw [GoldAdmissionStream.verify,reader_eq t raw,(link t raw).reader]
  obtain ⟨_,done,_⟩ := BoundedRead.stream_total file.reliable (file.opened proof)
    (GoldVerifierInput.reader h 256 .padded (link t raw).text)
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,EStateM.run',EStateM.run,
    done,GoldVerifierInput.reader_eq]

-- Repeating the command reuses the public file and policy. Each
-- position opens its own independent tape and its own proof handle.
theorem repeated (n : Nat) :
    Implements (List.replicate n (link t raw))
      (List.replicate n (command t raw request entropy file)) (pack ∘ request) := by
  constructor
  · simp [links,command]
  · intro history c hit
    rw [List.getElem?_replicate] at hit
    split at hit <;> cases hit
    rfl

theorem populated (n : Nat) (hit : sequenceAssignment t q = .ok ws) :
    Issued (List.replicate n (link t raw)) (List.replicate n (pack q)) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact .cons ((ready t raw).mpr ⟨_,hit⟩) ih

-- Only histories reaching an actual attempt need an eligible request.
-- The fixed successful input supplies the comparison on dormant slots.
theorem release (n : Nat) (pre : Program B) (caller : Caller B A)
    (old : List Bytes) (live : ∃ req xs, sequenceAssignment t req = .ok xs)
    {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → LinkedBatch.Calls (caller (pre.run h)) n N) :
    let cs := List.replicate n (link t raw)
    let after := N + n * GoldFinish.perFile 256
    GoldShared.Eventually fun support horizon =>
      let sim := SeriesSimulator.distribution cs support horizon (Q + after) 256 pre
        (strategy cs caller)
      let visible := disclose (A:=A) (B:=B) cs
      let actual := fun request entropy file =>
        (observations (List.replicate n (command t raw request entropy file))
          pre caller support horizon).map (Option.map visible)
      let eligible := fun r : Policy B => Allowed cs pre caller support horizon (pack ∘ r)
      (∀ r entropy file, eligible r →
        LateMask.Close 1 (Adaptive.charge n Q after old.length 256)
          (actual r entropy file) ((sim.map visible).map some)) ∧
      ∀ l r le lf re rf, eligible l → eligible r →
        LateMask.Close 1 (2 * Adaptive.error n Q after old.length)
          (actual l le lf) (actual r re rf) := by
  intro cs after
  have len : cs.length = n := List.length_replicate
  obtain ⟨_,names,width,all⟩ := Stream.audited cs pre caller old early (N:=N) (by rwa [len])
  refine ⟨names,width,?_⟩
  intro support horizon sub room
  obtain ⟨req,xs,hit⟩ := live
  have comparisons := (all sub room).2 ⟨_,populated t raw n hit⟩
  rw [len] at comparisons
  obtain ⟨one,two⟩ := comparisons
  constructor
  · exact fun r e f ok => one _ (pack ∘ r) (repeated t raw r e f n) ok
  · exact fun l r le lf re rf lo ro => two _ _ (pack ∘ l) (pack ∘ r)
      (repeated t raw l le lf n) (repeated t raw r re rf n) lo ro

#print axioms verified
#print axioms repeated
#print axioms populated
#print axioms release
end
end No.Series.Adaptive.Stream.Sequence
