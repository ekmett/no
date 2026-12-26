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

private def otherShake (msg : Bytes) (n : Nat) : Action → Option Bytes
  | .observe .shake input k bs => if input = msg ∧ k = n ∧ bs.length = n then some bs else none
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
  | ⟨.shake,msg,n⟩ =>
    match j.findSome? (counterAt msg) with
    | some d => if n = 32 then some d.val else j.findSome? (otherShake msg n)
    | none => if (NativeOwnership.owner .shake msg).isNone then
        j.findSome? (otherShake msg n) else none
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

private theorem other_seen (hit : j.findSome? (otherShake msg n) = some bs) :
    Answer j .shake msg n bs := by
  obtain ⟨e,mem,eq⟩ := List.exists_of_findSome?_eq_some hit
  cases e <;> try contradiction
  rename_i alg input k value
  cases alg <;> simp [otherShake] at eq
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
    split at got
    · rename_i d found
      split at got
      · subst n; cases got; exact candidate_seen found
      · exact ⟨other_seen got,(candidate_seen found).2⟩
    · split at got
      · rename_i unowned
        exact ⟨other_seen got,NativeOwnership.ordinary_shake (Option.isNone_iff_eq_none.mp unowned)⟩
      · contradiction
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

private theorem find {A : Type} {f : Action → Option A} {a : Action} {x : A}
    (hit : a ∈ j) (ok : f a = some x) : ∃ y, j.findSome? f = some y := by
  cases got : j.findSome? f with
  | some y => exact ⟨y,rfl⟩
  | none => rw [List.findSome?_eq_none_iff.mp got _ hit] at ok; contradiction

private def action (q : PriorFixation.Query) (d : PriorFixation.Pin) : Action :=
  match q with
  | .digest m => .digest m d
  | .candidate pin i => .candidate pin i d

private theorem query_present {q d} (seen : (q,d) ∈ raw j) : action q d ∈ j := by
  induction j with
  | nil => contradiction
  | cons e j ih =>
    cases e
    all_goals first | exact List.mem_cons_of_mem _ (ih seen) | skip
    all_goals
      rcases List.mem_cons.mp seen with eq|old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih old)

private theorem issued_action {e : NativeExposure.Event} (mem : e ∈ NativeJoint.groups j)
    {sc c ps z} (eq : e.addr = .fri sc c ps z) : Action.group e.addr ∈ j := by
  induction j with
  | nil => contradiction
  | cons y j ih =>
    cases y
    all_goals first | exact List.mem_cons_of_mem _ (ih mem) | skip
    all_goals
      rcases List.mem_cons.mp mem with rfl|old
      · first | contradiction | exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih old)

private theorem permitted_of_complete (sync : Consistent hash j)
    (complete : NativeOwnership.Complete j) (read : Readable j .blake msg) :
    permitted j msg = true := by
  unfold permitted
  cases parsed : NativeOwnership.parse .blake msg with
  | none => rfl
  | some a =>
    cases a with
    | fri sc c ps z =>
      obtain ⟨admitted,_,rfl⟩ := NativeOwnership.parse_iff.mp parsed
      obtain ⟨e,mem,key⟩ := (complete _ admitted).mp read
      have same := (NativeAddress.key_eq admitted.1 (sync.order.valid e mem)).mp key
      have eq : e.addr = .fri sc c ps z := by
        change Address.fri sc c ps z = e.addr.group at same
        generalize e.addr = other at *
        cases other <;> simp [Address.group] at same ⊢
        grind
      exact List.any_eq_true.mpr ⟨_,issued_action mem eq,by simp [eq]⟩
    | _ => rfl

private theorem shake_available (read : Readable j .shake msg) :
    (NativeOwnership.owner .shake msg).isNone = true ∨
      ∃ d, j.findSome? (counterAt msg) = some d := by
  cases own : NativeOwnership.owner .shake msg with
  | none => exact .inl rfl
  | some a =>
    obtain ⟨b,_,alg,rfl,rfl⟩ := NativeOwnership.owner_iff.mp own
    cases b with
    | candidate pin i =>
      obtain ⟨d,mem⟩ := read pin i rfl
      exact .inr (find (query_present mem) (x:=d) (by simp [action,counterAt,Address.bytes]))
    | _ => contradiction

private theorem present {alg} (proper : Xof hash) (sync : Consistent hash j)
    (complete : NativeOwnership.Complete j) (seen : Answer j alg msg n bs)
    (read : Readable j alg msg) : ∃ b, lookup j ⟨alg,msg,n⟩ = some b := by
  have size : bs.length = n := by rw [← sync.answer seen,proper.size]
  obtain ⟨e,mem,eq⟩ := seen
  cases alg with
  | shake =>
    rw [lookup]
    have either := shake_available read
    cases found : j.findSome? (counterAt msg) with
    | some d =>
      by_cases width : n = 32
      · exact ⟨d.val,by simp [width]⟩
      · simp only [if_neg width]
        cases e <;> simp [Action.answers,width] at eq
        obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
        exact find mem (x:=bs) (by simp [otherShake,size])
    | none =>
      rw [found] at either
      have absent : (NativeOwnership.owner .shake msg).isNone = true := by simpa using either
      rw [if_pos absent]
      cases e <;> simp [Action.answers] at eq
      · rename_i pin i d
        obtain ⟨rfl,_,_⟩ := eq
        obtain ⟨_,hit⟩ := find mem (f:=counterAt (PriorFixation.projection pin i)) (x:=d)
          (by simp [counterAt])
        rw [found] at hit
        contradiction
      · obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
        exact find mem (x:=bs) (by simp [otherShake,size])
  | blake =>
    have allowed := permitted_of_complete sync complete read
    obtain ⟨d,digest⟩ := read
    obtain ⟨x,found⟩ := find (query_present digest) (f:=digestAt msg) (x:=d) (by simp [action,digestAt])
    rw [lookup,guard,if_pos allowed,found]
    by_cases width : n = 32
    · exact ⟨x.val,by simp [width]⟩
    · cases e <;> simp [Action.answers,width] at eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      obtain ⟨b,answer⟩ := find mem (f:=observed msg n) (x:=bs) (by simp [observed,size])
      exact ⟨b,by simp [answer,width]⟩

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

-- Once a complete journal has served every chronological call, replay
-- is total. Later disclosures do not change any of the answers.
theorem served {A : Type} (p : Program A) (proper : Xof hash)
    (sync : Consistent hash j) (complete : NativeOwnership.Complete j)
    (ready : Served j (p.run hash).1) :
    run j p = some (p.run hash).2 := by
  refine (run_iff p sync _).mpr ⟨rfl,?_⟩
  intro e mem
  obtain ⟨observed,available⟩ := ready e mem
  obtain ⟨reply,hit⟩ := present proper sync complete observed available
  have same := (sync.answer (lookup_seen hit).1).symm.trans (sync.answer observed)
  exact hit.trans (congrArg some same)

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
#print axioms served
#print axioms verify_iff
#print axioms coverage
#print axioms sound
#print axioms relation
end No.NativeReplay
