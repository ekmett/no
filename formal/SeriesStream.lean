import GoldBatchStream
import SeriesOnline

/- Each scheduled command chooses its original input from public
   history. The client receives only optional proof bytes and the
   result of the handle reader. The proof uses the existing public
   verifier log to extend the next request's history. -/
namespace No.Series.Adaptive.Stream
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program Entry)
open NativeWorld (hashes pool)
open BatchAdaptive (Event Prelude)
open LinkedBatch (Link Client Caller View released accepts)
open GoldWriterBatch (play execute)
open GoldAdmissionStream (Prepared issued)
open GoldBatchStream (schedule verdict)

variable {A B : Type}

structure Command (B : Type) extends GoldBatchStream.Slot B where
  input : Choice B
  prepared : ∀ past, link.ready (input past) → Prepared link (input past) (writer past) reader

def links (cs : List (Command B)) := cs.map (·.link)

def choose (cs : List (Command B)) : Choice B :=
  fun past => (cs[(released past.2).length]?).elim ByteArray.empty (fun c => c.input past)

def run (cs : List (Command B)) (pre : Program B) (caller : Caller B A) (h : Suite)
    (ts : List Bytes) : Option (View B A) :=
  let first := pre.run h
  (schedule h first (caller first) [] (cs.map Command.toSlot) ts []).map (first,·)

noncomputable def observations (cs : List (Command B)) (pre : Program B) (caller : Caller B A)
    (support : NativeRaw.Support) (horizon : Nat) :=
  (pool support horizon).flatMap fun x =>
    (tapes (links cs)).map (run cs pre caller (hashes x))

variable {first : Prelude B} {cs : List (Command B)} {ts : List Bytes}
    {es past : List Event} {h : Suite} {policy : Choice B}

-- Only attempts advance the schedule. The caller's other reads and
-- the audit must still appear in the history passed to the policy.
def Aligned (policy : Choice B) (past : List Event) (cs : List (Command B)) :=
  ∀ i c, cs[i]? = some c → ∀ history,
    (released history.2).length = (released past).length + i → policy history = c.input history

theorem start (cs : List (Command B)) : Aligned (choose cs) [] cs := by
  intro i c atSlot history index
  rw [choose,index,show (released []).length = 0 from rfl,Nat.zero_add,atSlot]
  rfl

private theorem shift (ok : Aligned policy past cs) (e : Entry) :
    Aligned policy (past ++ [.read e]) cs := by
  simpa [Aligned,released,List.filterMap_append,List.filterMap_cons] using ok

private theorem advance {c : Command B} (ok : Aligned policy past (c::cs))
    (out : Option Bytes) (log : List Entry) :
    Aligned policy (past ++ .release out :: log.map Event.read) cs := by
  intro i d hit history index
  apply ok (i+1) d hit
  have split (l r : List Event) : released (l ++ r) = released l ++ released r :=
    List.filterMap_append
  rw [split] at index
  change (released history.2).length =
    (released past ++ out :: released (log.map Event.read)).length + i at index
  rw [LinkedBatch.read_only,List.length_append,List.length_cons,List.length_nil] at index
  omega

private theorem afterReads {ls : List Link} {log : List Entry} :
    Needs policy first (log.map Event.read ++ es) ls past ↔
    Needs policy first es ls (past ++ log.map Event.read) := by
  induction log generalizing past with
  | nil => simp
  | cons e log ih =>
    rw [List.map_cons,List.cons_append,Needs,ih]
    simp only [List.append_assoc,List.singleton_append]

-- Stop and cap branches inspect no tape. If an attempt is scheduled
-- but its tape is absent the pure interpreter also has no result.
def Full (cs : List (Command B)) (ts : List Bytes) :=
  ∀ p ∈ cs.zip ts, p.2.length = GoldPaddedStream.limit p.1.link.P

-- The converse only needs successful preparations to justify their
-- actual inputs. Command.prepared supplies the forward implication.
def Command.Exact (c : Command B) : Prop :=
  ∀ past h job, c.writer past h = .ok job → c.link.ready (c.input past)

private theorem slot {c : Command B} {t : Bytes}
    (aligned : Aligned policy past (c::cs))
    (room : t.length = GoldPaddedStream.limit c.link.P)
    (ok : c.link.ready (policy (first,past))) :
    let out := c.link.issue (policy (first,past)) h t
    GoldAdmissionStream.issue c.entropy (c.writer (first,past) h) t = some out ∧
      verdict c.reader c.file h out = some (accepts c.link h out) := by
  have ready : Prepared c.link (policy (first,past)) (c.writer (first,past)) c.reader := by
    have same := aligned 0 c rfl (first,past) rfl
    rw [same]
    exact c.prepared _ (same ▸ ok)
  refine ⟨by simpa only [List.append_nil] using issued c.entropy ready h room [],?_⟩
  cases c.link.issue (policy (first,past)) h t with
  | none => rfl
  | some b => exact GoldAdmissionStream.verified c.file ready h b

theorem schedule_eq (law : NativeJoint.Xof h) (client : Client A) (rev : List Bool)
    (aligned : Aligned policy past cs) (full : Full cs ts)
    (ok : Needs policy first
      (play h first (audit client (links cs) rev) past (actions (links cs) policy h ts)).1
        (links cs) past) :
    schedule h first client past (cs.map Command.toSlot) ts rev =
      some (play h first (audit client (links cs) rev) past (actions (links cs) policy h ts)) := by
  induction client generalizing cs ts past rev with
  | stop => rfl
  | ask q next ih =>
    rw [audit,play] at ok
    rw [schedule,audit,play,ih _ _ (shift aligned _) full ok]
    rfl
  | attempt next ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      cases ts with
      | nil => rfl
      | cons t ts =>
        obtain ⟨room,tail⟩ := List.forall_mem_cons.mp full
        let out := c.link.issue (policy (first,past)) h t
        let log := ((SimulationVerify.check c.link.src.val out).run h).1
        let passed := accepts c.link h out
        simp only [links,List.map_cons,actions,List.zip_cons_cons,audit,play,
          LinkedBatch.inspect_eq,LinkedBatch.verdict _ law,GoldWriterBatch.prepend,
          LinkedBatch.attempt,Needs,List.append_assoc,List.singleton_append] at ok
        obtain ⟨written,read⟩ := slot (h:=h) aligned room ok.1
        have ready := (afterReads (log:=log)).mp ok.2
        rw [List.append_assoc,List.singleton_append] at ready
        have rest := ih out passed (passed::rev) (advance aligned out log) tail ready
        rw [List.map_cons,schedule]
        simp only [written,read,Option.bind_eq_bind,Option.bind_some]
        rw [rest]
        simp only [links,List.map_cons,actions,List.zip_cons_cons,audit,play,
          LinkedBatch.inspect_eq,LinkedBatch.verdict _ law,GoldWriterBatch.prepend,
          LinkedBatch.attempt,List.append_assoc,List.singleton_append]
        rfl

-- Follow the actual handle execution, including the public verifier
-- log after each release. Neither a stop nor the cap asks for a job.
-- A sampler refusal delivers no file and continues with a false verdict.
private theorem schedule_needs (law : NativeJoint.Xof h) (client : Client A) (rev : List Bool)
    (aligned : Aligned policy past cs) (room : Full cs ts)
    (exactJobs : ∀ c ∈ cs, c.Exact)
    (done : (schedule h first client past (cs.map Command.toSlot) ts rev).isSome) :
    Needs policy first
      (play h first (audit client (links cs) rev) past (actions (links cs) policy h ts)).1
        (links cs) past := by
  induction client generalizing cs ts past rev with
  | stop => exact True.intro
  | ask q next ih =>
    rw [schedule,Option.isSome_map] at done
    rw [audit,play]
    exact ih _ _ (shift aligned _) room exactJobs done
  | attempt next ih =>
    cases cs with
    | nil => exact True.intro
    | cons c cs =>
      cases ts with
      | nil => exact True.intro
      | cons t ts =>
        obtain ⟨exactJob,rest⟩ := List.forall_mem_cons.mp exactJobs
        obtain ⟨full,tail⟩ := List.forall_mem_cons.mp room
        rw [List.map_cons,schedule] at done
        have valid : c.link.ready (policy (first,past)) := by
          rw [aligned 0 c rfl (first,past) rfl]
          cases prep : c.writer (first,past) h with
          | ok job => exact exactJob _ _ job prep
          | error why => simp [prep,GoldAdmissionStream.issue,Except.toOption] at done
        let out := c.link.issue (policy (first,past)) h t
        let log := ((SimulationVerify.check c.link.src.val out).run h).1
        let passed := accepts c.link h out
        obtain ⟨written,read⟩ := slot (h:=h) aligned full valid
        simp only [written,read,Option.bind_eq_bind,Option.bind_some] at done
        obtain ⟨_,result⟩ := Option.isSome_iff_exists.mp done
        obtain ⟨_,resume,_⟩ := Option.bind_eq_some_iff.mp result
        have ready := ih out passed (passed::rev) (advance aligned out log) tail rest
          (Option.isSome_iff_exists.mpr ⟨_,resume⟩)
        simp only [links,List.map_cons,actions,List.zip_cons_cons,audit,play,
          LinkedBatch.inspect_eq,LinkedBatch.verdict _ law,GoldWriterBatch.prepend,
          LinkedBatch.attempt,Needs,List.append_assoc,List.singleton_append]
        refine ⟨valid,?_⟩
        rw [afterReads (log:=log),List.append_assoc,List.singleton_append]
        exact ready

theorem full (hit : ts ∈ tapes (links cs)) : Full cs ts := by
  induction cs generalizing ts with
  | nil => simp [Full]
  | cons c cs ih =>
    obtain ⟨t,member,ts,tail,rfl⟩ := tapes_cons hit
    exact List.forall_mem_cons.mpr ⟨LateMask.draw_length member,ih tail⟩

variable {pre : Program B} {caller : Caller B A} {support : NativeRaw.Support} {horizon : Nat}

theorem run_eq (law : NativeJoint.Xof h) (aligned : Aligned policy [] cs) (room : Full cs ts)
    (ok : Needs policy (pre.run h)
      (execute pre (strategy (links cs) caller) h (actions (links cs) policy h ts)).2.1
        (links cs) []) :
    run cs pre caller h ts =
      some (execute pre (strategy (links cs) caller) h (actions (links cs) policy h ts)) := by
  rw [run,schedule_eq law _ _ aligned room ok]
  rfl

private theorem aligned_by
    (eq : ∀ (past : BatchPolicy.History B) c, cs[(released past.2).length]? = some c →
      c.input past = policy past) : Aligned policy [] cs := by
  intro i c slot history index
  apply Eq.symm
  exact eq history c (by rw [index,show (released []).length = 0 from rfl,Nat.zero_add,slot])

theorem observations_by
    (eq : ∀ (past : BatchPolicy.History B) c, cs[(released past.2).length]? = some c →
      c.input past = policy past)
    (ok : Allowed (links cs) pre caller support horizon policy) :
    observations cs pre caller support horizon =
      (publication (links cs) pre caller support horizon policy).map some := by
  have aligned := aligned_by eq
  rw [observations,publication,List.map_flatMap,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  rw [List.map_map]
  apply List.map_congr_left
  intro ts ht
  have reached := ok (execute pre (strategy (links cs) caller) (hashes x)
    (actions (links cs) policy (hashes x) ts))
    (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨ts,ht,rfl⟩⟩)
  exact run_eq (NativeWorld.xof x) aligned (full ht) reached

-- Agreement is needed only on the domain of the schedule. This
-- permits reusing an existing policy with a different default.
def Implements (cs : List Link) (cmds : List (Command B)) (policy : Choice B) :=
  links cmds = cs ∧ ∀ (past : BatchPolicy.History B) c,
    cmds[(released past.2).length]? = some c → c.input past = policy past

-- Both populations use the same finite suite and full tape lists.
-- Test the outer option only: a refused draw is a delivered event.
theorem allowed_iff {ls : List Link} (uses : Implements ls cs policy)
    (exactJobs : ∀ c ∈ cs, c.Exact) :
    Allowed ls pre caller support horizon policy ↔
      none ∉ observations cs pre caller support horizon := by
  obtain ⟨rfl,eq⟩ := uses
  constructor
  · intro ok
    rw [observations_by eq ok]
    simp
  · intro clean out mem
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp inside
    have done : (run cs pre caller (hashes x) ts).isSome := by
      cases hit : run cs pre caller (hashes x) ts with
      | none => exact (clean (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨ts,ht,hit⟩⟩)).elim
      | some => rfl
    rw [run,Option.isSome_map] at done
    exact schedule_needs (NativeWorld.xof x) _ _ (aligned_by eq) (full ht) exactJobs done

#print axioms allowed_iff

theorem implements (cmds : List (Command B)) :
    Implements (links cmds) cmds (choose cmds) := by
  refine ⟨rfl,?_⟩
  intro past c slot
  rw [choose,slot]
  rfl

theorem observations_eq (ok : Allowed (links cs) pre caller support horizon (choose cs)) :
    observations cs pre caller support horizon =
      (publication (links cs) pre caller support horizon (choose cs)).map some :=
  observations_by (implements cs).2 ok

-- A charged tape is the whole allowance for this position. The
-- primitive entropy loop may leave a suffix, which is discarded.
-- Only delivery of proof bytes causes the file reader to run.
def Delivered (c : Command B) (history : BatchPolicy.History B) (h : Suite)
    (t : Bytes) (out : Option Bytes) :=
  c.link.ready (c.input history) ∧ t.length = GoldPaddedStream.limit c.link.P ∧
  (∃ job j rest, c.writer history h = .ok job ∧
    BoundedRead.issue c.entropy.pull job (c.entropy.start t) = .ok (.ok out) j ∧
    BoundedRead.leftover job t = some rest ∧ c.entropy.cursor j rest) ∧
  ∀ proof, out = some proof →
    ∃ r w, c.reader h = .ok r ∧
      BoundedRead.stream c.file.pull r (c.file.start proof) = .ok true w ∧ c.file.cursor w []

theorem journal (law : NativeJoint.Xof h)
    (entries : Journal h (choose cs) first (links cs) ts [] es) :
    ∀ left f right, es = left ++ .release f :: right →
      ∃ c t, cs[(released left).length]? = some c ∧ ts[(released left).length]? = some t ∧
        Delivered c (first,left) h t f := by
  intro left f right eq
  obtain ⟨l,t,atLink,atTape,ready,member,sent,_⟩ := entries left f right eq
  rw [links,List.getElem?_map] at atLink
  obtain ⟨c,slot,rfl⟩ := Option.map_eq_some_iff.mp atLink
  simp only [List.nil_append,choose,slot,Option.elim_some] at ready sent
  have room := LateMask.draw_length member
  refine ⟨c,t,slot,atTape,ready,room,?_⟩
  rw [sent]
  obtain ⟨written,read⟩ := GoldAdmissionStream.streamed (c.prepared (first,left) ready)
    law room c.entropy.reliable (i:=c.entropy.start t) (tail:=[])
      (by simpa only [List.append_nil] using c.entropy.opened t) c.file.reliable
  exact ⟨by simpa only [List.append_nil] using written,
    fun proof ok => read proof ok _ (c.file.opened proof)⟩

theorem recorded (ok : Allowed (links cs) pre caller support horizon (choose cs))
    {view : Option (View B A)} (hit : view ∈ observations cs pre caller support horizon) :
    ∃ out, view = some out ∧ Honest (links cs) pre caller support horizon (choose cs) out ∧
    ∃ x ∈ pool support horizon, ∃ ts ∈ tapes (links cs),
      run cs pre caller (hashes x) ts = some out ∧
      (ts.take (released out.2.1).length).flatten.length =
        (((links cs).take (released out.2.1).length).map (fun c => GoldPaddedStream.limit c.P)).sum ∧
      ∀ left f right, out.2.1 = left ++ .release f :: right →
        ∃ c t, cs[(released left).length]? = some c ∧ ts[(released left).length]? = some t ∧
          Delivered c (out.1,left) (hashes x) t f := by
  rw [observations_eq ok] at hit
  obtain ⟨out,mem,rfl⟩ := List.mem_map.mp hit
  have honest := Adaptive.recorded ok mem
  refine ⟨out,rfl,honest,?_⟩
  obtain ⟨x,hx,ts,tape,eq,seen,_,budget,_⟩ := honest
  refine ⟨x,hx,ts,tape,?_,budget,journal (NativeWorld.xof x) seen⟩
  rw [eq] at mem ⊢
  exact run_eq (NativeWorld.xof x) (start cs) (full tape) (ok _ mem)

#print axioms schedule_eq
#print axioms run_eq
#print axioms observations_by
#print axioms observations_eq
#print axioms journal
#print axioms recorded
end No.Series.Adaptive.Stream
