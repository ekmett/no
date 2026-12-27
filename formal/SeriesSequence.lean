import SeriesDispatch
import SeriesStreamRelease

/- A series position uses the ordinary Gold spine dispatch on the
   original file or module snapshot. Only the comparison indexes requests by bytes. -/
namespace No.Series.Adaptive.Stream.Dispatch
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open GoldLFSearchPrivacy (Request Policy)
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

variable (c : Case) {A B : Type} {q : Request}

def attempt (src : GoldLFAdmission.Source) (q : Request) (h : Suite) (tape : Bytes) :=
  (writeSource src q h).toOption.bind fun job => GoldWriterInput.run job tape

noncomputable section

-- Keep the effective plan and the actual source reader on every
-- history. A malformed tag cannot introduce a private assignment.
def link : Link where
  X := c.Public
  publicData := c.publicData
  P := c.base.P
  text := c.base.text
  src := c.base.src
  ready := fun v => ∃ req, unpack v = some req ∧ c.Eligible req
  project := fun v => do
    let req ← unpack v
    let record ← c.record req
    c.base.project record
  issue := fun v h tape => (unpack v).bind fun req => attempt c.source req h tape
  read := c.base.read
  reader := c.base.reader
  writer := by
    rintro v ⟨req,tag,ok⟩
    obtain ⟨record,hit,prepared⟩ := c.assignment ok
    obtain ⟨xs,projected,valid,same⟩ := c.base.writer prepared.eligible
    refine ⟨xs,?_,valid,?_⟩
    · simp only [tag,Option.bind_eq_bind,Option.bind_some,hit]
      exact projected
    · intro h tape
      obtain ⟨_,job,run⟩ := prepared.write h
      simp only [tag,Option.bind_some,attempt,job,Except.toOption]
      exact (run tape).trans (same h tape)

theorem ready : (link c).ready (pack q) ↔ c.Eligible q := by
  constructor
  · rintro ⟨req,tag,ok⟩
    cases Option.some.inj ((unpack_pack q).symm.trans tag)
    exact ok
  · exact fun ok => ⟨q,unpack_pack q,ok⟩

theorem no_request : ¬(link c).ready ByteArray.empty := by
  rintro ⟨_,hit,_⟩
  contradiction

theorem issue_eq (q : Request) (h : Suite) (tape : Bytes) :
    (link c).issue (pack q) h tape = attempt c.source q h tape := by
  change (unpack (pack q)).bind _ = _
  rw [unpack_pack]
  rfl

theorem reader_eq (h : Suite) :
    readSource c.source h =
      .ok (GoldVerifierInput.reader h 256 .padded (link c).text) := by
  rw [readSource,c.report]
  rfl

theorem prepared (ok : (link c).ready (pack q)) :
    GoldAdmissionStream.Prepared (link c) (pack q)
      (writeSource c.source q) (readSource c.source) := by
  obtain ⟨_,_,checked⟩ := c.assignment ((ready c).mp ok)
  refine ⟨ok,?_,reader_eq c⟩
  intro h
  obtain ⟨job,built,_⟩ := checked.write h
  refine ⟨job,built,fun tape => ?_⟩
  rw [issue_eq,attempt,built]
  rfl

def command (request : Policy B) (entropy file : Input) : Command B where
  link := link c
  input := fun past => pack (request past)
  writer := fun past => writeSource c.source (request past)
  reader := readSource c.source
  entropy := entropy
  file := file
  prepared := fun _ ok => prepared c ok

variable (request : Policy B) (entropy file : Input) (past : BatchPolicy.History B)

theorem command_ready :
    let cmd := command c request entropy file
    cmd.link.ready (cmd.input past) ↔ c.Eligible (request past) :=
  ready c

theorem command_ready_iff (h : Suite) :
    let cmd := command c request entropy file
    cmd.link.ready (cmd.input past) ↔ ∃ job, cmd.writer past h = .ok job :=
  (ready c).trans (c.ready_iff h)

theorem issued (h : Suite) {tape : Bytes} (full : tape.length = GoldPaddedStream.limit (link c).P)
    (tail : Bytes) (ok : c.Eligible (request past)) :
    let cmd := command c request entropy file
    GoldAdmissionStream.issue entropy (cmd.writer past h) (tape ++ tail) =
      some (attempt c.source (request past) h tape) := by
  rw [← issue_eq c]
  exact GoldAdmissionStream.issued entropy (prepared c ((ready c).mpr ok)) h full tail

theorem failed (miss : ¬c.Eligible (request past)) (h : Suite) (bs : Bytes) :
    let cmd := command c request entropy file
    ∃ why, cmd.writer past h = .error why ∧ GoldAdmissionStream.issue entropy (cmd.writer past h) bs = none := by
  change ∃ why, writeSource c.source (request past) h = .error why ∧ _
  cases hit : writeSource c.source (request past) h with
  | ok j => exact (miss ((c.ready_iff h).mpr ⟨_,hit⟩)).elim
  | error why =>
    exact ⟨why,rfl,by simp [command,hit,GoldAdmissionStream.issue,Except.toOption]⟩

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
    GoldAdmissionStream.verify file (readSource c.source h) proof =
      some ((link c).read h proof) := by
  rw [GoldAdmissionStream.verify,reader_eq c,(link c).reader]
  obtain ⟨_,done,_⟩ := BoundedRead.stream_total file.reliable (file.opened proof)
    (GoldVerifierInput.reader h 256 .padded (link c).text)
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,EStateM.run',EStateM.run,
    done,GoldVerifierInput.reader_eq]

-- Repeating the command reuses the public source and policy. Each
-- position opens its own independent tape and its own proof handle.
theorem repeated (n : Nat) :
    Implements (List.replicate n (link c))
      (List.replicate n (command c request entropy file)) (pack ∘ request) := by
  constructor
  · simp [links,command]
  · intro history cmd hit
    rw [List.getElem?_replicate] at hit
    split at hit <;> cases hit
    rfl

theorem populated (n : Nat) (hit : c.Eligible q) :
    Issued (List.replicate n (link c)) (List.replicate n (pack q)) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact .cons ((ready c).mpr hit) ih

-- Every reached request must prepare. The policy may still choose
-- invalid requests on histories absent from this finite population.
theorem allowed_iff (n : Nat) (pre : Program B) (caller : Caller B A)
    (support : NativeRaw.Support) (horizon : Nat) :
    Allowed (List.replicate n (link c)) pre caller support horizon (pack ∘ request) ↔
      none ∉ observations (List.replicate n (command c request entropy file))
        pre caller support horizon := by
  apply Stream.allowed_iff (repeated c request entropy file n)
  intro cmd mem
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
  exact fun past h job ok => (command_ready_iff c request entropy file past h).mpr ⟨job,ok⟩

-- Including the public source and plan in every delivered view
-- neither hides an execution error nor turns a refusal into one.
theorem disclosed_iff (n : Nat) (pre : Program B) (caller : Caller B A)
    (support : NativeRaw.Support) (horizon : Nat) :
    let cs := List.replicate n (link c)
    Allowed cs pre caller support horizon (pack ∘ request) ↔
      none ∉ (observations (List.replicate n (command c request entropy file))
        pre caller support horizon).map (Option.map (disclose cs)) := by
  intro cs
  rw [allowed_iff c request entropy file]
  simp [List.mem_map]

#print axioms allowed_iff
#print axioms disclosed_iff

-- The same simulator compares all eligible graph and search policies,
-- including different reliable fragmentations of the two handle streams.
abbrev Guarantee (n : Nat) (pre : Program B) (caller : Caller B A)
    (old : List Bytes) (Q N : Nat) : Prop :=
    let cs := List.replicate n (link c)
    let after := N + n * GoldFinish.perFile 256
    GoldShared.Eventually fun support horizon =>
      let sim := SeriesSimulator.distribution cs support horizon (Q + after) 256 pre
        (strategy cs caller)
      let visible := disclose (A:=A) (B:=B) cs
      let actual := fun request entropy file =>
        (observations (List.replicate n (command c request entropy file))
          pre caller support horizon).map (Option.map visible)
      (∀ r entropy file, none ∉ actual r entropy file →
        LateMask.Close 1 (Adaptive.charge n Q after old.length 256)
          (actual r entropy file) ((sim.map visible).map some)) ∧
      ∀ l r le lf re rf, none ∉ actual l le lf → none ∉ actual r re rf →
        LateMask.Close 1 (2 * Adaptive.error n Q after old.length)
          (actual l le lf) (actual r re rf)

-- Only histories reaching an actual attempt need an eligible request.
-- The fixed successful input supplies the comparison on dormant slots.
theorem release (n : Nat) (pre : Program B) (caller : Caller B A)
    (old : List Bytes) (live : ∃ req, c.Eligible req)
    {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → LinkedBatch.Calls (caller (pre.run h)) n N) :
    Guarantee c n pre caller old Q N := by
  unfold Guarantee
  intro cs after
  have len : cs.length = n := List.length_replicate
  obtain ⟨_,names,width,all⟩ := Stream.audited cs pre caller old early (N:=N) (by rwa [len])
  refine ⟨names,width,?_⟩
  intro support horizon sub room
  obtain ⟨req,hit⟩ := live
  have comparisons := (all sub room).2 ⟨_,populated c n hit⟩
  rw [len] at comparisons
  obtain ⟨one,two⟩ := comparisons
  constructor
  · exact fun r e f ok => one _ (pack ∘ r) (repeated c r e f n)
      ((disclosed_iff c r e f n pre caller support horizon).mpr ok)
  · exact fun l r le lf re rf lo ro => two _ _ (pack ∘ l) (pack ∘ r)
      (repeated c l le lf n) (repeated c r re rf n)
      ((disclosed_iff c l le lf n pre caller support horizon).mpr lo)
      ((disclosed_iff c r re rf n pre caller support horizon).mpr ro)

-- A job on the actual dispatch suffices to fix one case for the entire
-- schedule. All later requests may differ from the one witnessing this.
theorem release_of_job {s : GoldLFAdmission.Source} {h : Suite} {job : GoldWriterInput.Job}
    (hit : writeSource s q h = .ok job) (n : Nat) (pre : Program B) (caller : Caller B A)
    (old : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ hash, NativeJoint.Xof hash → LinkedBatch.Calls (caller (pre.run hash)) n N) :
    ∃ d : Case, d.source = s ∧ (∀ e : Case, e.source = s → e = d) ∧
      Guarantee d n pre caller old Q N := by
  obtain ⟨d,rfl,ok⟩ := (Case.jobs_iff s q h).mp ⟨job,hit⟩
  exact ⟨d,rfl,fun _ same => Case.unique h same,
    release d n pre caller old ⟨q,ok⟩ early later⟩

#print axioms release_of_job
#print axioms verified
#print axioms repeated
#print axioms populated
#print axioms release
end
end No.Series.Adaptive.Stream.Dispatch
