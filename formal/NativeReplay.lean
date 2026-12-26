import NativeFile
import NativeJoint
import NativeRelation

/- A replay reads only existing journal replies. It neither calls a
   hash function nor inserts a root declaration or group retroactively. -/
namespace No.NativeReplay
open NativeJoint NativeCalls NativeFile Encoding
open NativeAddress (Address)
open NativeRetry (Attempt)
open ResidualSweep (Mode)

private def digestAt (msg : Bytes) : Action → Option PriorFixation.Pin
  | .digest input value => if input = msg then some value else none
  | _ => none

private def counterAt (msg : Bytes) : Action → Option PriorFixation.Pin
  | .candidate pin i value =>
    if PriorFixation.projection pin i = msg then some value else none
  | _ => none

private def observed (msg : Bytes) (n : Nat) : Action → Option Bytes
  | .observe .blake input k bs => if input = msg ∧ k = n ∧ bs.length = n then some bs else none
  | _ => none

-- For a valid fold or terminal frame, a bare digest in the journal
-- cannot substitute for the group exposure before the first reply.
private def permitted (j : Journal) (msg : Bytes) : Bool :=
  match NativeOwnership.parse .blake msg with
  | some (.fri ..) => j.any fun
    | .group a => a.bytes == msg
    | _ => false
  | _ => true

def lookup (j : Journal) : Request → Option Bytes
  | ⟨.shake,msg,n⟩ => do
    guard (n = 32)
    return (← j.findSome? (counterAt msg)).val
  | ⟨.blake,msg,n⟩ => do
    guard (permitted j msg)
    let digest ← j.findSome? (digestAt msg)
    if n = 32 then return digest.val
    j.findSome? (observed msg n)

def run {A : Type} (j : Journal) : Program A → Option A
  | .done x => some x
  | .ask q next => match lookup j q with
    | none => none
    | some bs => run j (next bs)

def verify (j : Journal) (source : String) (m : Mode) (file : Attempt) : Option Bool :=
  run j (program source m file)

variable {j : Journal} {msg bs : Bytes} {n : Nat} {hash : NativeFri.Suite}

private theorem digest_seen {d} (hit : j.findSome? (digestAt msg) = some d) :
    Answer j .blake msg 32 d.val ∧ Readable j .blake msg := by
  obtain ⟨e,mem,eq⟩ := List.exists_of_findSome?_eq_some hit
  cases e <;> simp [digestAt] at eq
  rename_i m val
  obtain ⟨rfl,rfl⟩ := eq
  refine ⟨⟨_,mem,rfl,rfl,rfl,rfl⟩,val,?_⟩
  clear hit
  induction j with
  | nil => contradiction
  | cons a j ih => cases a <;> simp [raw] at mem ⊢ <;> grind

private theorem candidate_seen {d} (hit : j.findSome? (counterAt msg) = some d) :
    Answer j .shake msg 32 d.val ∧ Readable j .shake msg := by
  obtain ⟨e,mem,eq⟩ := List.exists_of_findSome?_eq_some hit
  cases e <;> simp [counterAt] at eq
  rename_i pin i a
  obtain ⟨rfl,rfl⟩ := eq
  refine ⟨⟨_,mem,rfl,rfl,rfl,rfl⟩,?_⟩
  intro other k same
  obtain ⟨rfl,rfl⟩ := PriorFixation.distinct same
  refine ⟨a,?_⟩
  clear hit
  induction j with
  | nil => contradiction
  | cons e j ih => cases e <;> simp [raw] at mem ⊢ <;> grind

private theorem observed_seen (hit : j.findSome? (observed msg n) = some bs) :
    Answer j .blake msg n bs := by
  obtain ⟨e,mem,eq⟩ := List.exists_of_findSome?_eq_some hit
  cases e <;> try contradiction
  rename_i alg input k value
  cases alg <;> simp [observed] at eq
  obtain ⟨⟨rfl,rfl,_⟩,rfl⟩ := eq
  exact ⟨_,mem,rfl,rfl,rfl,rfl⟩

private theorem issued {sc c ps z} (ok : NativeOwnership.Admitted (.fri sc c ps z))
    (legal : permitted j (Address.fri sc c ps z).bytes = true) :
    NativeExposure.Issued (NativeJoint.groups j) (Address.fri sc c ps z).bytes := by
  rw [permitted,(NativeOwnership.parse_iff (alg:=.blake) (a:=.fri sc c ps z)).mpr
    ⟨ok,rfl,rfl⟩] at legal
  induction j with
  | nil => contradiction
  | cons e j ih =>
    rw [List.any_cons,Bool.or_eq_true] at legal
    rcases legal with head|tail
    · cases e <;> try contradiction
      exact ⟨_,List.mem_cons_self,eq_of_beq head⟩
    · obtain ⟨x,hx,eq⟩ := ih tail
      exact ⟨x,by cases e <;> first | exact hx | exact List.mem_cons_of_mem _ hx,eq⟩

private theorem lookup_seen {q : Request} (got : lookup j q = some bs) :
    Answer j q.engine q.input q.width bs ∧ Readable j q.engine q.input := by
  obtain ⟨alg,msg,n⟩ := q
  cases alg with
  | shake =>
    rw [lookup] at got
    obtain ⟨_,width,rest⟩ := Option.bind_eq_some_iff.mp got
    have eq : n = 32 := by simpa [guard] using width
    subst n
    obtain ⟨d,found,h⟩ := Option.bind_eq_some_iff.mp rest
    cases h
    exact candidate_seen found
  | blake =>
    rw [lookup] at got
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨val,found,branch⟩ := Option.bind_eq_some_iff.mp rest
    split at branch
    · rename_i eq
      subst n
      cases branch
      exact digest_seen found
    · exact ⟨observed_seen branch,(digest_seen found).2⟩

private theorem permitted_read
    (got : lookup j ⟨.blake,msg,n⟩ = some bs) : permitted j msg = true := by
  rw [lookup] at got
  obtain ⟨_,hit,_⟩ := Option.bind_eq_some_iff.mp got
  simpa [guard] using hit

private theorem grouped {q : Request} (got : lookup j q = some bs)
    {sc c ps z k} (ok : NativeOwnership.Admitted (.fri sc c ps z))
    (key : q = ⟨.blake,(Address.fri sc c ps z).bytes,k⟩) :
    NativeExposure.Issued (NativeJoint.groups j) (Address.fri sc c ps z).bytes := by
  rw [key] at got
  exact issued ok (permitted_read got)

theorem run_ok {A : Type} {p : Program A} {x : A}
    (sync : Consistent hash j) (finished : run j p = some x) :
    (p.run hash).2 = x ∧ Served j (p.run hash).1 ∧ Authorized j (p.run hash).1 := by
  induction p with
  | done y =>
    cases finished
    refine ⟨rfl,by simp [Served,Program.run],?_⟩
    rintro _ _ _ _ _ _ _ _ _ ⟨_,mem,_⟩
    contradiction
  | ask q k ih =>
    rw [run] at finished
    split at finished
    · contradiction
    rename_i reply asked
    obtain ⟨done,trace,allowed⟩ := ih reply finished
    have seen := lookup_seen asked
    have answer : q.answer hash = reply := sync.answer seen.1
    rw [Program.run,answer]
    refine ⟨done,List.forall_mem_cons.mpr ⟨seen,trace⟩,?_⟩
    rintro n size sc c ps z width eq valid ⟨e,mem,key⟩
    rcases List.mem_cons.mp mem with head|more
    · subst e
      exact grouped asked ⟨valid,by change NativeOwnership.Size sc.size; rw [eq]; exact size⟩ key
    · exact allowed n size sc c ps z width eq valid ⟨e,more,key⟩

theorem verdict {source m file ok} (valid : NativeMerkle.Proper hash)
    (sync : Consistent hash j) (finished : verify j source m file = some ok) :
    NativeProjection.verify hash file.fuel source file.opening file.nonce file.pin m
      file.statement file.proof = ok :=
  (NativeFile.erase valid ..).symm.trans (run_ok sync finished).1

-- Characterize completion separately from the verdict. A completed
-- rejection has all the replies it needed up to its actual stopping point.
theorem run_iff {A : Type} (p : Program A) (sync : Consistent hash j) (x : A) :
    run j p = some x ↔ (p.run hash).2 = x ∧
      ∀ e ∈ (p.run hash).1, lookup j e.query = some e.reply := by
  induction p with
  | done => simp [run,Program.run]
  | ask q k ih =>
    rw [run,Program.run]
    cases got : lookup j q with
    | none =>
      constructor
      · intro fail; contradiction
      · intro ok
        exact absurd (ok.2 _ List.mem_cons_self) (by change ¬lookup j q = _; rw [got]; simp)
    | some reply =>
      have answer : q.answer hash = reply := sync.answer (lookup_seen got).1
      rw [answer]
      exact (ih _).trans (by simp only [List.forall_mem_cons,got,true_and])

variable {source : String} {m : Mode} {file : Attempt} {p : Record.Plan}

theorem verify_iff (valid : NativeMerkle.Proper hash) (sync : Consistent hash j) (ok : Bool) :
    verify j source m file = some ok ↔
      NativeProjection.verify hash file.fuel source file.opening file.nonce file.pin m
        file.statement file.proof = ok ∧
      ∀ e ∈ (collect hash source m file).1, lookup j e.query = some e.reply := by
  rw [← NativeFile.erase valid]
  exact run_iff _ sync _

theorem coverage (parsed : TextRecord.decodePlan source = some p)
    (valid : NativeMerkle.Proper hash) (sync : Consistent hash j)
    (passed : verify j source m file = some true) :
    NativePrior.Reads source p file hash (raw j) ∧
    NativeExposure.Reads valid file.fuel (tree j) (NativeJoint.groups j) file := by
  obtain ⟨yes,served,guarded⟩ := run_ok sync passed
  exact NativeFile.coverageAt parsed valid sync guarded served yes

-- All attempted files can depend on the tape. A check belongs to this
-- execution if it ran at the common fuel and returned a verdict.
def completed (j : Journal) (source : String) (m : Mode) (fuel : Nat)
    (files : List Attempt) :=
  files.filter fun file => file.fuel == fuel && (verify j source m file).isSome

private def accepted (j : Journal) (source : String) (m : Mode) (fuel : Nat)
    (files : List Attempt) :=
  files.filter fun file => file.fuel == fuel && verify j source m file == some true

variable {Ω : Type} {tapes : List Ω} {files : Ω → List Attempt}
    {hashes : Ω → NativeFri.Suite} {law : ∀ ω, Xof (hashes ω)}
    {result : Ω → Journal} {fuel D R : Nat} {z : Retry.Limits}

theorem sound (room : 0 < Retry.points (NativeRetry.rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (execution : Execution m p fuel law result tapes D R z) :
    let n := NativeRetry.rows m p
    let b := SingleRun.standard (NativeProjection.plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      NativePrior.FalseFile p source m (hashes ω)
        (completed (result ω) source m fuel (files ω))) ≤
      (2^256 * z.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (D*z.candidates + D*(D-1)/2))) * tapes.length := by
  intro n b
  let kept := fun ω => accepted (result ω) source m fuel (files ω)
  have sync := (projections execution).2.2.2
  have paid (ω) (mem : ω ∈ tapes) (file) (selected : file ∈ kept ω) :
      NativePrior.Reads source p file (hashes ω) (raw (result ω)) ∧
        NativeExposure.Reads (proper law ω) fuel (tree (result ω)) (NativeJoint.groups (result ω)) file := by
    have test := Bool.and_eq_true_iff.mp (List.mem_filter.mp selected).2
    have eq : file.fuel = fuel := eq_of_beq test.1
    have pass : verify (result ω) source m file = some true := eq_of_beq test.2
    rw [← eq]
    exact coverage parsed (proper law ω) (sync ω mem) pass
  have cost := NativeJoint.sound (files:=kept) room parsed execution
    (fun ω mem f selected => (paid ω mem f selected).1)
    (fun ω mem _ f selected => (paid ω mem f selected).2)
  apply Nat.le_trans _ cost
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω mem ⟨f,finished,yes,bad⟩
  obtain ⟨member,done⟩ := List.mem_filter.mp finished
  obtain ⟨width,available⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp available
  have same := (verdict (proper law ω) (sync ω mem) hit).symm.trans yes
  exact ⟨f,List.mem_filter.mpr ⟨member,Bool.and_eq_true_iff.mpr
    ⟨width,by simp [hit,same]⟩⟩,yes,bad⟩

/-- The source-level event quantifies over grounded answers from
    completed file checks. Files without replies are outside this bound. -/
theorem relation (room : 0 < Retry.points (NativeRetry.rows m p))
    (parsed : TextRecord.decodePlan source = some p)
    (execution : Execution m p fuel law result tapes D R z) :
    let n := NativeRetry.rows m p
    let b := SingleRun.standard (NativeProjection.plan m p) n room
    (2^256 * b.N) * Distance.count tapes (fun ω =>
      NativeRelation.FalseAnswer p source m (hashes ω)
        (completed (result ω) source m fuel (files ω))) ≤
      (2^256 * z.total b n +
        b.N * (D*R + 3*(D*(D-1)/2) + (D*z.candidates + D*(D-1)/2))) * tapes.length :=
  NativeRelation.transfer parsed (sound room parsed execution)

#print axioms run_ok
#print axioms verify_iff
#print axioms coverage
#print axioms sound
#print axioms relation
end No.NativeReplay
