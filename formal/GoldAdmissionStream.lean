import BoundedRead
import GoldAdmissionBatch
import GoldAdmissionBytes

/- The projection driver's two handle loops on an admitted padded
   statement. The file handle presents precisely the bytes delivered
   by the writer. Filesystem success and the primitive read laws are
   external. No read schedule or unused entropy appears in the view. -/
namespace No.GoldAdmissionStream
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program Entry)
open GoldWriterInput (Job)
open GoldVerifierInput (Read)
open LinkedBatch (Link)
open SimulationVerify (View after)
open NativeWorld (hashes Tape)

-- Preparation succeeds before any randomness on every eligible
-- input. Equality of optional bytes alone would allow preparation
-- errors or a short entropy supply to masquerade as refusals.
structure Prepared (c : Link) (v : ByteArray) (writer : Suite → Except String Job)
    (reader : Suite → Except String Read) : Prop where
  eligible : c.ready v
  write : ∀ h, ∃ p,
    writer h = .ok (.padded (GoldPaddedStream.limit c.P) p) ∧
    ∀ t, GoldWriterInput.run (.padded (GoldPaddedStream.limit c.P) p) t = c.issue v h t
  read : ∀ h, reader h = .ok (GoldVerifierInput.reader h 256 .padded c.text)

-- The two original CLI preparations, including unmarked natural and
-- signed relations. The native route permits any accepted spelling.
theorem arithmetic (d : GoldAdmissionBatch.Case) {v : ByteArray} (ok : d.source.ready v) :
    Prepared d.source.link v
      (fun h => GoldAdmission.prepareWriter h 256 .padded d.plan v)
      (fun h => GoldAdmission.prepareVerifier h 256 .padded d.plan d.relation) := by
  refine ⟨ok,?_,?_⟩
  · intro h
    obtain ⟨ys,projected,_,_⟩ := d.source.link.writer ok
    obtain ⟨xs,parsed,mapped⟩ := d.project_iff.mp projected
    have ready := GoldAdmission.Crossing.prepared d.selected mapped h
    have same : GoldAdmission.prepareWriter h 256 .padded d.plan v =
        GoldAdmission.prepareWriter h 256 .padded d.text.toUTF8 v := by
      rcases d.spelling with native | spelling
      · rw [GoldAdmission.writer_native d.bounded d.selected native,
          GoldAdmission.writer_native (GoldWire.canonical d.route.parsed).1 d.selected native,
          GoldWriterInput.prepare,GoldWriterInput.prepare,parsed,mapped.parsed]
      · rw [spelling]
    refine ⟨_,same.trans ready,?_⟩
    intro tape
    change _ = GoldAdmission.issue h .padded d.plan v tape
    rw [GoldAdmission.issue,same,ready]
    rfl
  · intro h
    simp only [GoldAdmission.prepareVerifier,GoldVerifierInput.decode_iff.mpr d.bounded,
      GoldVerifierInput.query_iff.mpr d.decoded,(GoldAdmission.linked d.route.parsed).mpr d.agrees,
      GoldAdmission.routeBytes,d.selected,Option.bind_eq_bind,Option.bind_some,guard,
      if_pos d.spelling,if_true]
    rfl

variable {c : Link} {v : ByteArray} {writer : Suite → Except String Job}
    {reader : Suite → Except String Read}

-- Pointwise form for already open handles. No choice of handles for
-- other files is required. On refusal the verifier has no file to open.
theorem streamed {ε σ δ τ : Type}
    {pull : BoundedRead.Pull ε σ} {random : σ → Bytes → Prop} {i : σ}
    {get : BoundedRead.Pull δ τ} {stored : τ → Bytes → Prop}
    (ready : Prepared c v writer reader)
    {h : Suite} (law : NativeJoint.Xof h) {tape tail : Bytes}
    (full : tape.length = GoldPaddedStream.limit c.P)
    (reads : BoundedRead.Reliable pull random) (start : random i (tape ++ tail))
    (files : BoundedRead.Reliable get stored) :
    let out := c.issue v h tape
    (∃ job j rest, writer h = .ok job ∧
      BoundedRead.issue pull job i = .ok (.ok out) j ∧
      BoundedRead.leftover job (tape ++ tail) = some rest ∧ random j rest) ∧
    ∀ proof, out = some proof → ∀ u, stored u proof →
      ∃ r w, reader h = .ok r ∧ BoundedRead.stream get r u = .ok true w ∧ stored w [] := by
  intro out
  constructor
  · obtain ⟨p,prepared,same⟩ := ready.write h
    rw [← full] at prepared same
    obtain ⟨j,rest,done,eq,after⟩ := BoundedRead.padded_full reads start p
    rw [same] at done
    exact ⟨_,_,_,prepared,done,eq,after⟩
  · intro proof sent u opened
    obtain ⟨_,_,_,written⟩ := LinkedBatch.written c ready.eligible
    have pass := GoldWriterBatch.success law ((written h tape (Nat.le_of_eq full)).symm.trans sent)
    rw [c.src.property.1,c.src.property.2] at pass
    obtain ⟨w,done,_⟩ := BoundedRead.stream_total files opened
      (GoldVerifierInput.reader h 256 .padded c.text)
    rw [GoldVerifierInput.reader_eq,pass] at done
    exact ⟨_,_,ready.read h,done,BoundedRead.accepted_end files.law opened done⟩

-- The initial cursor may encode a different fragmentation schedule
-- on every tape or file. Neither the error type nor the handle state
-- needs to agree between issuance and verification.
structure Input where
  Error : Type
  State : Type
  pull : BoundedRead.Pull Error State
  cursor : State → Bytes → Prop
  start : Bytes → State
  opened : ∀ bs, cursor (start bs) bs
  reliable : BoundedRead.Reliable pull cursor

variable (entropy file : Input)

-- Outer none means failure to prepare or read. Inner none is a
-- normal sampler refusal after all requested reads succeeded.
def issue (prepare : Except String Job) (bs : Bytes) : Option (Option Bytes) := do
  let job ← prepare.toOption
  let answer ← (BoundedRead.issue entropy.pull job).run' (entropy.start bs)
  answer.toOption

def verify (prepare : Except String Read) (bs : Bytes) : Option Bool := do
  let r ← prepare.toOption
  (BoundedRead.stream file.pull r).run' (file.start bs)

theorem issued (ready : Prepared c v writer reader) (h : Suite) {tape : Bytes}
    (full : tape.length = GoldPaddedStream.limit c.P) (tail : Bytes) :
    issue entropy (writer h) (tape ++ tail) = some (c.issue v h tape) := by
  obtain ⟨p,prepared,same⟩ := ready.write h
  rw [← full] at prepared same
  obtain ⟨t,_,done,_⟩ := BoundedRead.padded_full entropy.reliable
    (entropy.opened (tape ++ tail)) p
  simp only [issue,prepared,Except.toOption,Option.bind_eq_bind,Option.bind_some,
    EStateM.run',EStateM.run,done,same]

theorem verified (ready : Prepared c v writer reader) (h : Suite) (proof : Bytes) :
    verify file (reader h) proof = some (c.read h proof) := by
  rw [verify,ready.read,c.reader]
  obtain ⟨t,done,_⟩ := BoundedRead.stream_total file.reliable (file.opened proof)
    (GoldVerifierInput.reader h 256 .padded c.text)
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind_some,EStateM.run',EStateM.run,
    done,GoldVerifierInput.reader_eq]

noncomputable section
variable {A B : Type} (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A)

-- Keep the exact population order and multiplicities. The post-release
-- observer runs on refusals too. As in GoldProjection.Observations,
-- the audit comes from the existing verifier program, while the last
-- bit here is obtained from the actual handle loop.
def observations (c : Link) (writer : Suite → Except String Job)
    (reader : Suite → Except String Read) (space : SingleRelease.Space c.P)
    (tail : Tape × Bytes → Bytes) : List (Option (View B A)) :=
  (GoldPaddedRate.population c.P space.suites).map fun z => do
    let h := hashes z.1
    let first := before.run h
    let out ← issue entropy (writer h) (z.2 ++ tail z)
    let log := (after c.src.val probe first out).run h
    let accepted ← match out with
      | none => some false
      | some proof => verify file (reader h) proof
    return (first,out,log.1,log.2.1,accepted)

theorem observations_eq (ready : Prepared c v writer reader) (space : SingleRelease.Space c.P)
    (tail : Tape × Bytes → Bytes) :
    observations entropy file before probe c writer reader space tail =
      (GoldAdmissionBytes.actual c before probe space v).map some := by
  rw [observations,GoldAdmissionBytes.actual,GoldProjection.Observations,List.map_map]
  apply List.map_congr_left
  intro z hit
  obtain ⟨x,_,inTape⟩ := List.mem_flatMap.mp hit
  obtain ⟨tape,mem,rfl⟩ := List.mem_map.mp inTape
  simp only [Function.comp_apply,issued entropy ready _ (LateMask.draw_length mem),
    Option.bind_eq_bind,Option.bind_some]
  cases c.issue v (hashes x) tape
  · rfl
  · dsimp only
    rw [verified file ready]
    rfl

-- No conditioning on successful draws or IO traces. One simulator
-- works for all eligible records and all reliable fragmentation
-- choices. The original theorem also gives the refusal rate and
-- acceptance of every emitted proof via the exact equality above.
theorem release (c : Link)
    (history : List Bytes) {Q N : Nat} (early : NativeIdeal.Budget before Q)
    (later : SimulationVerify.ProbeBudget before probe N) :
    let f := SimulationVerify.profile c.src.val before probe early later
    GoldShared.Eventually fun support horizon =>
      ∃ s : SingleRelease.Space c.P, s.support = support ∧ s.blocks = horizon ∧
        GoldAdmissionBytes.Bound c before probe f history s ∧
        ∀ v writer reader, Prepared c v writer reader → ∀ entropy file tail,
          let showAll := GoldAdmissionBytes.visible (A:=A) (B:=B) c
          let sim := SimulationBytes.distribution c.src.val s f.N 256 before (after c.src.val probe)
          let out := observations entropy file before probe c writer reader s tail
          LateMask.Close 1 (SimulationBytes.error history f 256)
            (out.map (Option.map showAll)) ((sim.map showAll).map some) := by
  intro f
  obtain ⟨base,n,enough⟩ := GoldAdmissionBytes.release c before probe history early later
  refine ⟨base,n,?_⟩
  intro support horizon sub room
  obtain ⟨s,rfl,rfl,bound⟩ := enough sub room
  refine ⟨s,rfl,rfl,bound,?_⟩
  intro v writer reader ready entropy file tail showAll sim out
  have close := (bound.2.2.2 v ready.eligible).2.2.2.2.1
  unfold out
  rw [observations_eq entropy file before probe ready s tail]
  simpa only [List.map_map,Function.comp_def,Option.map_some] using close.map some
end

#print axioms arithmetic
#print axioms streamed
#print axioms issued
#print axioms verified
#print axioms observations_eq
#print axioms release
end No.GoldAdmissionStream
