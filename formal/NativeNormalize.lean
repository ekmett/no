import NativeCalls
import NativeOwnership
import NativeJoint

/- Deterministic first-use expansion of chronological observer calls.
   Preparations use the current request, earlier journal and fresh
   answers only. No future file, acceptance test or probability law. -/
namespace No.NativeNormalize
open Encoding NativeAddress NativeOwnership NativeJoint NativeExposure
open NativeCalls (Program Request Entry)
open NativeFri (Suite)
open PriorFixation (Pin Counter Query)

private def same : Query → Query → Bool
  | .digest x,.digest y => x == y
  | .candidate p i,.candidate q j => p == q && i == j
  | _,_ => false

def seen (h : Journal) (q : Query) := (raw h).any fun e => same q e.1

theorem seen_iff {h : Journal} {q : Query} :
    seen h q ↔ ∃ d, (q,d) ∈ raw h := by
  have eq (x y : Query) : same x y = true ↔ x = y := by
    cases x <;> cases y <;> simp [same,Subtype.ext_iff]
  simp only [seen,List.any_eq_true,eq]
  constructor
  · rintro ⟨⟨a,d⟩,mem,rfl⟩
    exact ⟨_,mem⟩
  · rintro ⟨d,mem⟩
    exact ⟨⟨q,d⟩,mem,rfl⟩

def prefix32 (hash : Suite) (alg : Engine) (msg : Bytes) :=
  NativeMerkle.pin (stream hash alg msg 32)

def candidate (hash : Suite) (h : Journal) (pin : Pin) (i : Counter) :=
  if seen h (.candidate pin i) then h
  else Action.candidate pin i (prefix32 hash .shake (PriorFixation.projection pin i)) :: h

-- The same counter order, stop condition and exhaustion as field
-- selection. Revisit earlier counters without making another issue.
def scan (hash : Suite) (pin : Pin) : Nat → Nat → Journal → Journal
  | 0, _, h => h
  | fuel+1, i, h =>
    let next := candidate hash h pin (Fin.ofNat _ i)
    match NativeProjection.candidate hash pin.val i with
    | none => next
    | some (k,a) =>
      if (PrimeCheck.test k a).isSome then next else scan hash pin fuel (i+1) next

def roots : Address → List Pin
  | .candidate .. => []
  | .outside sc _ | .weight sc .. => [NativeMerkle.pin sc.table]
  | .fri sc _ _ (.root d) => [NativeMerkle.pin sc.table,NativeMerkle.pin d]
  | .fri sc _ ps (.terminal _) =>
    NativeMerkle.pin sc.table :: ps.map (fun p => NativeMerkle.pin p.1)

def register (h : Journal) (ds : List Pin) :=
  ds.foldl (fun j d => Action.declare d :: j) h

def reserve (hash : Suite) (h : Journal) (msgs : List Bytes) :=
  msgs.foldl (fun j m => Action.digest m (prefix32 hash .blake m) :: j) h

def issue (hash : Suite) (h : Journal) (a : Address) :=
  if seen h (.digest a.bytes) then h
  else reserve hash (.group a::h) (blocks a)

def field (hash : Suite) (h : Journal) (a : Address) :=
  if seen h (.digest a.bytes) then h
  else
    let checked := scan hash (NativeMerkle.pin (root a)) NativeProjection.limit 0 h
    (forced a).foldl (issue hash) (register checked (roots a))

def prepare (hash : Suite) (h : Journal) (q : Request) : Journal :=
  match owner q.engine q.input with
  | some (.candidate pin i) => candidate hash h pin i
  | some a => field hash h a
  | none =>
    match q.engine with
    | .shake => h
    | .blake =>
      if seen h (.digest q.input) then h
      else .digest q.input (prefix32 hash .blake q.input)::h

variable {A : Type} {hash : Suite} {h j k : Journal} {pin : Pin} {i : Counter}
  {a b : Address} {q : Request}

def observation (hash : Suite) (q : Request) :=
  Action.observe q.engine q.input q.width (q.answer hash)

def execute (hash : Suite) : Journal → Program A → Journal × A
  | h,.done x => (h,x)
  | h,.ask q next =>
    execute hash (observation hash q :: prepare hash h q) (next (q.answer hash))

def erase : Journal → List Entry
  | [] => []
  | .observe alg msg n bs :: h => erase h ++ [⟨⟨alg,msg,n⟩,bs⟩]
  | _::h => erase h

-- A certificate for all internal actions. Each group is followed by
-- exactly its ordered digest reservations, with the observed answers.
inductive Internal (hash : Suite) : Journal → Journal → Prop where
  | refl {h} : Internal hash h h
  | trans {h j k} : Internal hash h j → Internal hash j k → Internal hash h k
  | declare {h} (d) : Internal hash h (.declare d::h)
  | candidate {h pin i} (fresh : ¬Present (groups h) (.candidate pin i)) :
      Internal hash h (.candidate pin i (prefix32 hash .shake (PriorFixation.projection pin i))::h)
  | digest {h m} (free : owner .blake m = none) (fresh : ∀ d, (Query.digest m,d) ∉ raw h) :
      Internal hash h (.digest m (prefix32 hash .blake m)::h)
  | group {h a} (complete : Complete h) (ok : Admitted a) (alg : engine a = .blake)
      (now : Issue hash h a) :
      Internal hash h (reserve hash (.group a::h) (blocks a))

inductive History (hash : Suite) : Journal → List Entry → Journal → Prop where
  | done {h} : History hash h [] h
  | ask {h j q rest k} (internal : Internal hash h j)
      (ready : Readable j q.engine q.input)
      (next : History hash (observation hash q::j) rest k) :
      History hash h (⟨q,q.answer hash⟩::rest) k

-- Monotonicity for the relevant projections of a newest-first journal.
def Extends (h j : Journal) := ∃ later, j = later ++ h

theorem Extends.trans (x : Extends h j) (y : Extends j k) : Extends h k := by
  obtain ⟨s,rfl⟩ := x
  obtain ⟨t,rfl⟩ := y
  exact ⟨t ++ s,(List.append_assoc ..).symm⟩

private theorem Extends.raw_mem (more : Extends h j) {x} (hit : x ∈ raw h) : x ∈ raw j := by
  obtain ⟨s,rfl⟩ := more
  induction s with
  | nil => exact hit
  | cons e s ih => cases e <;> first | exact ih | exact List.mem_cons_of_mem _ ih

private theorem Extends.tree_mem (more : Extends h j) {x} (hit : x ∈ tree h) : x ∈ tree j := by
  obtain ⟨s,rfl⟩ := more
  induction s with
  | nil => exact hit
  | cons e s ih => cases e <;> first | exact ih | exact List.mem_cons_of_mem _ ih

private theorem Extends.present (more : Extends h j) (hit : Present (groups h) a) :
    Present (groups j) a := by
  obtain ⟨e,mem,eq⟩ := hit
  refine ⟨e,?_,eq⟩
  obtain ⟨s,rfl⟩ := more
  induction s with
  | nil => exact mem
  | cons e s ih => cases e <;> first | exact ih | exact List.mem_cons_of_mem _ ih

theorem Extends.readable (more : Extends h j) {alg msg} (read : Readable h alg msg) :
    Readable j alg msg := by
  cases alg with
  | blake =>
    obtain ⟨d,hit⟩ := read
    exact ⟨d,more.raw_mem hit⟩
  | shake =>
    intro p k eq
    obtain ⟨d,hit⟩ := read _ _ eq
    exact ⟨d,more.raw_mem hit⟩

theorem reserved (hash : Suite) (h : Journal) (ms : List Bytes) :
    Reserved h ms (reserve hash h ms) := by
  induction ms generalizing h with
  | nil => exact .done
  | cons m ms ih => exact .next (ih _)

theorem reserved_effect {ms} (r : Reserved h ms j) :
    Extends h j ∧ erase j = erase h ∧ digests j = digests h + ms.length ∧
      declarations j = declarations h := by
  induction r with
  | done => exact ⟨⟨[],rfl⟩,rfl,rfl,rfl⟩
  | next _ ih =>
    obtain ⟨old,eq,cost,decl⟩ := ih
    exact ⟨Extends.trans ⟨[_],rfl⟩ old,eq,by rw [cost,digests,List.length_cons]; omega,decl⟩

theorem Internal.effect (steps : Internal hash h j) : Extends h j ∧ erase j = erase h := by
  induction steps with
  | refl => exact ⟨⟨[],rfl⟩,rfl⟩
  | trans _ _ left right => exact ⟨left.1.trans right.1,right.2.trans left.2⟩
  | group _ _ _ _ =>
    obtain ⟨ext,eq,_⟩ := reserved_effect (reserved hash (.group _::_) _)
    exact ⟨Extends.trans ⟨[_],rfl⟩ ext,eq⟩
  | _ => exact ⟨⟨[_],rfl⟩,rfl⟩

theorem Internal.complete (steps : Internal hash h j) (c : Complete h) : Complete j := by
  induction steps with
  | refl => exact c
  | trans _ _ left right => exact right (left c)
  | declare => exact c.declare _
  | candidate => exact c.candidate _
  | digest free _ => exact c.digest free _
  | group _ ok alg _ => exact c.group ok alg (reserved ..)

private theorem value (law : Xof hash) (alg msg) :
    stream hash alg msg 32 = (prefix32 hash alg msg).val := by
  simp [prefix32,NativeMerkle.pin,law.size]

private theorem reserve_ok (law : Xof hash) (sync : Consistent hash h) (ms : List Bytes)
    (nd : ms.Nodup) (fresh : ∀ m ∈ ms, ∀ d, (Query.digest m,d) ∉ raw h) :
    Consistent hash (reserve hash h ms) := by
  induction ms generalizing h with
  | nil => exact sync
  | cons m ms ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    apply ih (sync.digest (value law .blake m) (fresh m List.mem_cons_self)) nd
    intro x hx d
    have ne : x ≠ m := by rintro rfl; contradiction
    simpa [raw,ne] using fresh x (List.mem_cons_of_mem _ hx) d

theorem Internal.consistent (steps : Internal hash h j) (law : Xof hash)
    (sync : Consistent hash h) : Consistent hash j := by
  induction steps with
  | refl => exact sync
  | trans _ _ left right => exact right (left sync)
  | declare => exact sync.declare _
  | candidate fresh => exact sync.candidate fresh (value law .shake _)
  | digest _ fresh => exact sync.digest (value law .blake _) fresh
  | group complete ok _ now =>
    exact reserve_ok law (sync.group now) _ (nodup ok.1)
      (fun _ hit => complete.fresh ok now.fresh hit)

def Has (h : Journal) (p : Pin) (i : Counter) := ∃ d, (Query.candidate p i,d) ∈ raw h

private theorem has_ext (more : Extends h j) (ok : Has h pin i) : Has j pin i := by
  obtain ⟨d,mem⟩ := ok
  exact ⟨d,more.raw_mem mem⟩

private theorem candidate_ok (hash : Suite) (c : Complete h) (p : Pin) (i : Counter) :
    Internal hash h (candidate hash h p i) ∧ Has (candidate hash h p i) p i := by
  rw [candidate]
  split
  · rename_i old
    exact ⟨.refl,seen_iff.mp old⟩
  · rename_i fresh
    refine ⟨.candidate ?_,⟨_,List.mem_cons_self⟩⟩
    intro present
    have read := (c (.candidate p i) ⟨trivial,trivial⟩).mpr present
    exact fresh (seen_iff.mpr (read p i rfl))

theorem scan_internal (hash : Suite) (pin : Pin) (fuel start : Nat) (c : Complete h) :
    Internal hash h (scan hash pin fuel start h) := by
  induction fuel generalizing h start with
  | zero => exact .refl
  | succ n ih =>
    have step := (candidate_ok hash c pin (Fin.ofNat _ start)).1
    rw [scan]
    split
    · exact step
    · split
      · exact step
      · exact step.trans (ih _ (step.complete c))

private theorem scan_read (c : Complete h) {start fuel : Nat}
    (low : start ≤ i.val) (high : i.val < start+fuel)
    (before : ∀ j < i.val, ∃ k a, NativeProjection.candidate hash pin.val j = some (k,a) ∧
      PrimeCheck.test k a = none) :
    Has (scan hash pin fuel start h) pin i := by
  induction fuel generalizing h start with
  | zero => omega
  | succ n ih =>
    obtain ⟨step,hit⟩ := candidate_ok hash c pin (Fin.ofNat _ start)
    rw [scan]
    by_cases eq : start = i.val
    · have same : Fin.ofNat (256^4) start = i := Fin.ext (by rw [eq]; exact Nat.mod_eq_of_lt i.isLt)
      rw [same] at hit
      split
      · rwa [same]
      · split
        · rwa [same]
        · apply has_ext (scan_internal hash pin _ _ (step.complete c)).effect.1
          rwa [same]
    · obtain ⟨k,a,draw,test⟩ := before start (by omega)
      rw [draw]
      simp only [test,Option.isSome_none,Bool.false_eq_true,if_false]
      exact ih (step.complete c) (by omega) (by omega)

def Scanned (hash : Suite) (h : Journal) (pin : Pin) :=
  PriorFixation.Requested (raw h) pin ∧
  ∀ s, NativeProjection.select hash pin.val = some s → ∀ i : Counter, i.val ≤ s.counter →
    Has h pin i

private theorem Scanned.extend (ok : Scanned hash h pin) (more : Extends h j) :
    Scanned hash j pin := by
  obtain ⟨⟨i,d,mem⟩,all⟩ := ok
  exact ⟨⟨i,d,more.raw_mem mem⟩,fun s sel k le => has_ext more (all s sel k le)⟩

theorem scanned (hash : Suite) (pin : Pin) (c : Complete h) :
    Scanned hash (scan hash pin NativeProjection.limit 0 h) pin := by
  constructor
  · exact ⟨⟨0,by decide⟩,scan_read c (by decide) (by decide) (by intro; simp)⟩
  · intro s chosen i le
    obtain ⟨lt,_,before⟩ := NativeProjection.first chosen
    exact scan_read c (Nat.zero_le _) (by rw [Nat.zero_add]; omega)
      (fun j hj => before j (by omega))

private theorem failed_prefix (law : Xof hash) (pin : Pin) {fuel start : Nat}
    (failed : NativeProjection.search (NativeProjection.candidate hash pin.val) fuel start = none)
    {j : Nat} (lo : start ≤ j) (hi : j < start + fuel) :
    ∃ k a, NativeProjection.candidate hash pin.val j = some (k,a) ∧
      PrimeCheck.test k a = none := by
  induction fuel generalizing start with
  | zero => omega
  | succ n ih =>
    have good (m : Bytes) : (hash.shake m 32).length = 32 := law.size .shake _ _
    rw [NativeProjection.search] at failed
    split at failed
    · rename_i bad
      simp [NativeProjection.candidate,good,guard] at bad
    rename_i k a read
    split at failed
    · contradiction
    rename_i test
    by_cases eq : start = j
    · exact ⟨k,a,eq ▸ read,test⟩
    exact ih failed (by omega) (by omega)

-- An exhausted search has also registered every candidate it tried.
theorem exhausted (law : Xof hash) (c : Complete h)
    (failed : NativeProjection.select hash pin.val = none) (lt : i.val < NativeProjection.limit) :
    Has (scan hash pin NativeProjection.limit 0 h) pin i :=
  scan_read c (Nat.zero_le _) (by rw [Nat.zero_add]; exact lt)
    (fun _ earlier => failed_prefix law pin failed (Nat.zero_le _) (by omega))

private theorem registered (hash : Suite) (h : Journal) (ds : List Pin) :
    Internal hash h (register h ds) ∧
    ∀ d ∈ ds, MerklePrefix.Event.declare d ∈ tree (register h ds) := by
  induction ds generalizing h with
  | nil => exact ⟨.refl,by simp⟩
  | cons d ds ih =>
    obtain ⟨step,all⟩ := ih (.declare d::h)
    exact ⟨(Internal.declare d).trans step,List.forall_mem_cons.mpr
      ⟨step.effect.1.tree_mem List.mem_cons_self,all⟩⟩

private def Announced (h : Journal) (a : Address) :=
  ∀ d ∈ roots a, MerklePrefix.Event.declare d ∈ tree h

private theorem Announced.extend (ok : Announced h a) (more : Extends h j) :
    Announced j a := fun _ hd => more.tree_mem (ok _ hd)

private theorem dependency (hit : b ∈ forced a) :
    root b = root a ∧ engine b = .blake ∧ ∀ d ∈ roots b, d ∈ roots a := by
  cases a
  case' fri sc c ps z => cases z
  all_goals
    simp [forced,Address.group] at hit <;> grind [root,engine,roots]

private theorem Announced.ready (ok : Announced h a) : Ready (tree h) a := by
  cases a with
  | candidate => trivial
  | outside | weight => exact ok _ List.mem_cons_self
  | fri sc c ps z =>
    cases z with
    | root => exact ⟨ok _ List.mem_cons_self,ok _ (by simp [roots])⟩
    | terminal =>
      exact ⟨ok _ List.mem_cons_self,fun e mem =>
        ok _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,mem,rfl⟩))⟩

private theorem present_iff {a : Address} (ok : Admitted a) (alg : engine a = .blake)
    (c : Complete h) : seen h (.digest a.bytes) ↔ Present (groups h) a := by
  rw [seen_iff,← c a ok,alg]
  rfl

private theorem issue_ok (c : Complete h) (ok : Admitted a) (alg : engine a = .blake)
    (fixed : Announced h a) (scanOk : Scanned hash h (NativeMerkle.pin (root a)))
    (prior : Prerequisite h a) :
    Internal hash h (issue hash h a) ∧ Present (groups (issue hash h a)) a := by
  rw [issue]
  split
  · rename_i hit
    exact ⟨.refl,(present_iff ok alg c).mp hit⟩
  · rename_i new
    have same (p : Pin) (eq : p.val = root a) : NativeMerkle.pin (root a) = p := by
      rw [← eq]; simp [NativeMerkle.pin,p.property]
    have now : Issue hash h a := by
      refine ⟨?_,ok.1,fun mem => new ((present_iff ok alg c).mpr mem),fixed.ready,?_,?_,prior⟩
      · cases a with
        | candidate => contradiction
        | fri _ _ _ z => cases z <;> simp [Address.stage]
        | _ => simp [Address.stage]
      · intro p eq
        rw [← same p eq]
        exact scanOk.1
      · intro p s eq
        rw [← same p eq]
        exact scanOk.2 s
    refine ⟨.group c ok alg now,?_⟩
    rw [(reserved hash (.group a::h) (blocks a)).groups_eq]
    exact ⟨_,List.mem_cons_self,rfl⟩

private theorem visit {earlier todo : List Address} (c : Complete h) (ok : Admitted a)
    (fixed : Announced h a) (scanOk : Scanned hash h (NativeMerkle.pin (root a)))
    (order : forced a = earlier ++ todo)
    (old : ∀ x ∈ earlier, Present (groups h) x) :
    let out := todo.foldl (issue hash) h
    Internal hash h out ∧ ∀ x ∈ forced a, Present (groups out) x := by
  induction todo generalizing h earlier with
  | nil => exact ⟨.refl,by simpa [order] using old⟩
  | cons b bs ih =>
    have mem : b ∈ forced a := by rw [order]; simp
    obtain ⟨same,alg,sub⟩ := dependency mem
    obtain ⟨step,now⟩ := issue_ok c (forced_admitted ok mem) alg
      (fun _ m => fixed _ (sub _ m)) (by rw [same]; exact scanOk)
      (prerequisite order old)
    have more := step.effect.1
    obtain ⟨rest,all⟩ := ih (earlier:=earlier ++ [b]) (step.complete c)
      (fixed.extend more) (scanOk.extend more)
      (by rw [order,List.append_assoc,List.singleton_append]) (by
        intro x hx
        rcases List.mem_append.mp hx with seen|tail
        · exact more.present (old _ seen)
        · obtain rfl := List.mem_singleton.mp tail
          exact now)
    exact ⟨step.trans rest,all⟩

theorem field_ok (hash : Suite) (c : Complete h) (ok : Admitted a) (alg : engine a = .blake) :
    Internal hash h (field hash h a) ∧ Present (groups (field hash h a)) a := by
  rw [field]
  split
  · rename_i hit
    exact ⟨.refl,(present_iff ok alg c).mp hit⟩
  · let pin := NativeMerkle.pin (root a)
    have start := scan_internal hash pin NativeProjection.limit 0 c
    obtain ⟨reg,ready⟩ := registered hash (scan hash pin NativeProjection.limit 0 h) (roots a)
    obtain ⟨done,all⟩ := visit (a:=a) (earlier:=[]) (reg.complete (start.complete c))
      ok ready ((scanned hash pin c).extend reg.effect.1) rfl (by simp)
    have hasA : a.group ∈ forced a := by
      cases a with
      | candidate => contradiction
      | fri _ _ _ z => cases z <;> simp [forced,Address.group]
      | _ => simp [forced,Address.group]
    have doneA := all _ hasA
    have same : a.group.key = a.key := by cases a <;> rfl
    exact ⟨(start.trans reg).trans done,by simpa only [Present,same] using doneA⟩

theorem prepare_ok (hash : Suite) (c : Complete h) (q : Request) :
    Internal hash h (prepare hash h q) ∧ Readable (prepare hash h q) q.engine q.input := by
  obtain ⟨alg,msg,n⟩ := q
  simp only [prepare]
  cases own : owner alg msg with
  | none =>
    cases alg with
    | shake => exact ⟨.refl,ordinary_shake own⟩
    | blake =>
      simp only
      split
      · rename_i hit
        exact ⟨.refl,seen_iff.mp hit⟩
      · rename_i fresh
        exact ⟨.digest own (fun d mem => fresh (seen_iff.mpr ⟨d,mem⟩)),⟨_,List.mem_cons_self⟩⟩
  | some a =>
    obtain ⟨ok,rfl,_⟩ := canonical own
    cases a with
    | candidate p i =>
      obtain ⟨step,hit⟩ := candidate_ok hash c p i
      refine ⟨step,?_⟩
      rw [shake_iff.mp own]
      intro pin j eq
      obtain ⟨rfl,rfl⟩ := PriorFixation.distinct eq
      exact hit
    | outside | weight | fri =>
      obtain ⟨step,now⟩ := field_ok hash c ok rfl
      exact ⟨step,((step.complete c).readable own).mpr now⟩

variable {calls : List Entry}

theorem History.extends_log (trace : History hash h calls j) : Extends h j := by
  induction trace with
  | done => exact ⟨[],rfl⟩
  | ask step _ _ ih => exact (step.effect.1.trans ⟨[_],rfl⟩).trans ih

theorem History.erase_eq (trace : History hash h calls j) : erase j = erase h ++ calls := by
  induction trace with
  | done => simp
  | ask step _ _ ih =>
    rw [ih,observation,erase,step.effect.2,List.append_assoc,List.singleton_append]

theorem History.invariant (trace : History hash h calls j) (law : Xof hash)
    (c : Complete h) (sync : Consistent hash h) : Complete j ∧ Consistent hash j := by
  induction trace with
  | done => exact ⟨c,sync⟩
  | ask step _ _ ih =>
    exact ih ((step.complete c).observe _ _ _ _) ((step.consistent law sync).observe rfl)

theorem served (trace : History hash h calls j) :
    ∀ e ∈ calls, Answer j e.query.engine e.query.input e.query.width e.reply ∧
      Readable j e.query.engine e.query.input := by
  induction trace with
  | done => simp
  | @ask h u q es j step ready next ih =>
    rw [List.forall_mem_cons]
    refine ⟨⟨?_,(Extends.trans ⟨[_],rfl⟩ next.extends_log).readable ready⟩,ih⟩
    obtain ⟨later,rfl⟩ := next.extends_log
    exact ⟨observation hash q,List.mem_append_right _ List.mem_cons_self,rfl,rfl,rfl,rfl⟩

theorem executed (hash : Suite) (program : Program A) (c : Complete h) :
    History hash h (Program.run hash program).1 (execute hash h program).1 ∧
      (execute hash h program).2 = (Program.run hash program).2 := by
  induction program generalizing h with
  | done => exact ⟨.done,rfl⟩
  | ask q next ih =>
    obtain ⟨step,ready⟩ := prepare_ok hash c q
    obtain ⟨tail,value⟩ := ih (q.answer hash)
      ((step.complete c).observe q.engine q.input q.width (q.answer hash))
    exact ⟨.ask step ready tail,value⟩

def normalize (hash : Suite) (program : Program A) := execute hash [] program

/-- Erasure recovers exactly the original observer's chronological
    calls and return value. Neither success nor a schedule is assumed. -/
theorem run (law : Xof hash) (program : Program A) :
    let (out,x) := normalize hash program
    History hash [] (Program.run hash program).1 out ∧
    (erase out,x) = Program.run hash program ∧ Complete out ∧ Consistent hash out := by
  obtain ⟨trace,same⟩ := executed hash program NativeOwnership.empty
  exact ⟨trace,Prod.ext trace.erase_eq same,trace.invariant law NativeOwnership.empty
    (NativeJoint.empty hash)⟩

-- Count actual actions. These are upper bounds on the normalization
-- cost of existing calls, never extra acceptance conditions.
inductive Metric where
  | digest
  | declare
  | stage (s : Retry.Stage)
  | actions

namespace Metric

noncomputable def used : Metric → Journal → Nat
  | .digest,h => digests h
  | .declare,h => declarations h
  | .stage s,h => NativeSearch.issues (groups h) s
  | .actions,h => h.length

private def trial : Metric → Nat
  | .stage .candidate | .actions => 1
  | _ => 0

private def announce : Metric → Nat
  | .declare | .actions => 1
  | _ => 0

private def issueCost (a : Address) : Metric → Nat
  | .digest => (blocks a).length
  | .declare => 0
  | .stage s => if a.stage = s then 1 else 0
  | .actions => (blocks a).length + 1

private def prep : Metric → Nat
  | .digest => 144
  | .declare => 17
  | .stage .candidate => NativeProjection.limit
  | .stage _ => 1
  | .actions => NativeProjection.limit + 17 + 3 + 144

def cap : Metric → Nat
  | .actions => NativeProjection.limit + 17 + 3 + 144 + 1
  | m => prep m

variable (m : Metric)

private theorem candidate_le (hash : Suite) (h : Journal) (p : Pin) (i : Counter) :
    m.used (candidate hash h p i) ≤ m.used h + m.trial := by
  rw [candidate]
  split
  · exact Nat.le_add_right _ _
  · cases m with
    | stage s => cases s <;> simp [used,groups,NativeSearch.issues,event,Address.stage,trial]
    | _ => exact Nat.le_refl _

private theorem scan_le (hash : Suite) (pin : Pin) (fuel start : Nat) (h : Journal) :
    m.used (scan hash pin fuel start h) ≤ m.used h + fuel*m.trial := by
  induction fuel generalizing start h with
  | zero => simp [scan]
  | succ n ih =>
    have one := m.candidate_le hash h pin (Fin.ofNat _ start)
    rw [scan,Nat.succ_mul]
    split
    · omega
    · split
      · omega
      · exact Nat.le_trans (ih _ _) (by omega)

private theorem register_le (h : Journal) (ds : List Pin) :
    m.used (register h ds) ≤ m.used h + ds.length*m.announce := by
  induction ds generalizing h with
  | nil => simp [register]
  | cons d ds ih =>
    have eq : m.used (.declare d::h) = m.used h + m.announce := by cases m <;> rfl
    apply Nat.le_trans (ih (.declare d::h))
    rw [eq,List.length_cons,Nat.succ_mul]
    omega

private theorem issue_le (hash : Suite) (h : Journal) (a : Address) :
    m.used (issue hash h a) ≤ m.used h + issueCost a m := by
  rw [issue]
  split
  · exact Nat.le_add_right _ _
  · have r := reserved hash (.group a::h) (blocks a)
    obtain ⟨_,_,digestCost,declCost⟩ := reserved_effect r
    cases m with
    | digest => exact Nat.le_of_eq digestCost
    | declare => exact Nat.le_of_eq declCost
    | stage s =>
      simp only [used,r.groups_eq,groups,NativeSearch.issues,event,List.map_cons,issueCost]
      generalize a.stage = k
      cases k <;> cases s <;> simp
    | actions =>
      have len {j k ms} (act : Reserved j ms k) : k.length = j.length + ms.length := by
        induction act with
        | done => rfl
        | next _ ih => simp only [ih,List.length_cons]; omega
      simp only [used,issueCost,len r,List.length_cons]
      omega

private theorem visit_le (hash : Suite) (h : Journal) (as : List Address) :
    m.used (as.foldl (issue hash) h) ≤
      m.used h + (as.map (fun a => issueCost a m)).sum := by
  induction as generalizing h with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons]
    exact Nat.le_trans (ih _) (by have := m.issue_le hash h a; omega)

private theorem root_cap (ok : Admitted a) : (roots a).length ≤ 17 := by
  cases a with
  | fri sc c ps z =>
    cases z with
    | root => simp [roots]
    | terminal =>
      have eq : ps.length = sc.size.log2-1 := ok.1.2.2.2.2
      simp [roots,eq,depth ok.2]
  | _ => simp [roots]

private theorem total_le (a : Address) :
    NativeProjection.limit*m.trial + 17*m.announce +
      ((forced a).map (fun b => issueCost b m)).sum ≤ m.prep := by
  cases a
  case' fri sc c ps z => cases z
  all_goals
    cases m
    case' stage s => cases s
    all_goals simp [trial,announce,prep,forced,issueCost,Address.group,Address.stage,blocks,
      NativeProjection.limit]

private theorem field_le (hash : Suite) (h : Journal) (ok : Admitted a) :
    m.used (field hash h a) ≤ m.used h + m.prep := by
  rw [field]
  split
  · exact Nat.le_add_right _ _
  · let p := NativeMerkle.pin (root a)
    let checked := scan hash p NativeProjection.limit 0 h
    have scanned : m.used checked ≤ m.used h + NativeProjection.limit*m.trial := m.scan_le ..
    have added := m.register_le checked (roots a)
    have le := Nat.mul_le_mul_right m.announce (root_cap ok)
    apply Nat.le_trans (m.visit_le hash (register checked (roots a)) (forced a))
    have := m.total_le a
    omega

private theorem single_le (h : Journal) (msg : Bytes) (d : Pin) :
    m.used (.digest msg d::h) ≤ m.used h + m.prep := by
  have delta : m.used (.digest msg d::h) = m.used h +
      (match m with | .digest | .actions => 1 | _ => 0) := by cases m <;> rfl
  rw [delta]
  apply Nat.add_le_add_left
  cases m
  case' stage s => cases s
  all_goals simp [prep,NativeProjection.limit]

private theorem trial_le : m.trial ≤ m.prep := by
  cases m
  case' stage s => cases s
  all_goals simp [trial,prep,NativeProjection.limit]

theorem prepare_le (hash : Suite) (h : Journal) (q : Request) :
    m.used (prepare hash h q) ≤ m.used h + m.prep := by
  obtain ⟨alg,msg,n⟩ := q
  simp only [prepare]
  cases own : owner alg msg with
  | none =>
    cases alg with
    | shake => exact Nat.le_add_right _ _
    | blake =>
      simp only
      split
      · exact Nat.le_add_right _ _
      · exact m.single_le _ _ _
  | some a =>
    have ok := (canonical own).1
    cases a with
    | candidate p i =>
      apply Nat.le_trans (m.candidate_le hash h p i)
      exact Nat.add_le_add_left m.trial_le _
    | _ => exact m.field_le hash h ok

theorem step_le (hash : Suite) (h : Journal) (q : Request) :
    m.used (observation hash q::prepare hash h q) ≤ m.used h + m.cap := by
  have le := m.prepare_le hash h q
  cases m with
  | actions => exact Nat.succ_le_succ le
  | _ => exact le

theorem execution (hash : Suite) (program : Program A) (h : Journal) :
    m.used (execute hash h program).1 ≤ m.used h + (Program.run hash program).1.length*m.cap := by
  induction program generalizing h with
  | done => simp [execute,Program.run]
  | ask q next ih =>
    have cost := m.step_le hash h q
    rw [execute,Program.run]
    simp only [List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (ih (q.answer hash) _)
    omega

theorem budget (hash : Suite) (program : Program A) :
    m.used (normalize hash program).1 ≤ (Program.run hash program).1.length*m.cap := by
  have zero : m.used [] = 0 := by cases m <;> rfl
  simpa only [normalize,zero,Nat.zero_add] using m.execution hash program []

end Metric

-- The Readable discipline is established at each original observation,
-- even if the next observation asks for a longer or shorter prefix.
def Ordered (h : Journal) :=
  ∀ alg msg later n bs past, h = later ++ .observe alg msg n bs::past →
    Readable past alg msg

private theorem Ordered.push (order : Ordered h) {e}
    (allowed : ∀ alg msg n bs, e = .observe alg msg n bs → Readable h alg msg) :
    Ordered (e::h) := by
  intro alg msg later n bs past eq
  cases later with
  | nil =>
    obtain ⟨head,rfl⟩ := List.cons.inj eq
    exact allowed _ _ _ _ head
  | cons x xs => exact order _ _ xs n bs _ (List.cons.inj eq).2

theorem Internal.ordered (steps : Internal hash h j) (order : Ordered h) : Ordered j := by
  induction steps with
  | refl => exact order
  | trans _ _ l r => exact r (l order)
  | group _ _ _ _ =>
    have reserve_order {h j ms} (r : Reserved h ms j) (ok : Ordered h) : Ordered j := by
      induction r with
      | done => exact ok
      | next _ ih => exact ih (ok.push (by simp))
    exact reserve_order (reserved ..) (order.push (by simp))
  | _ => exact order.push (by simp)

theorem History.ordered (trace : History hash h calls j) (order : Ordered h) : Ordered j := by
  induction trace with
  | done => exact order
  | ask step ready _ ih =>
    apply ih
    apply (step.ordered order).push
    intro alg msg n bs eq
    cases eq
    exact ready

theorem unseen (law : Xof hash) (program : Program A) {alg msg}
    (own : owner alg msg = some a)
    (new : ¬Present (groups (normalize hash program).1) a) (n : Nat) (bs : Bytes) :
    Action.observe alg msg n bs ∉ (normalize hash program).1 := by
  obtain ⟨trace,_,c,_⟩ := run law program
  exact c.unseen own new (trace.ordered (by simp [Ordered]) alg msg) n bs

-- Explicit per-execution caps. To budget in advance, use a prior
-- upper bound on q for every tape, including refusals.
theorem bounds (hash : Suite) (program : Program A) :
    let out := (normalize hash program).1
    let q := (Program.run hash program).1.length
    digests out ≤ q*144 ∧ declarations out ≤ q*17 ∧
      NativeSearch.issues (groups out) .candidate ≤ q*NativeProjection.limit ∧
      (∀ s, s ≠ .candidate → NativeSearch.issues (groups out) s ≤ q) ∧
      out.length ≤ q*100165 := by
  refine ⟨Metric.budget .digest hash program,Metric.budget .declare hash program,
    Metric.budget (.stage .candidate) hash program,?_,Metric.budget .actions hash program⟩
  intro s field
  have le := Metric.budget (.stage s) hash program
  have eq : Metric.cap (.stage s) = 1 := by cases s <;> first | contradiction | rfl
  rw [eq,Nat.mul_one] at le
  exact le

#print axioms scanned
#print axioms exhausted
#print axioms prepare_ok
#print axioms served
#print axioms run
#print axioms unseen
#print axioms bounds
end No.NativeNormalize
