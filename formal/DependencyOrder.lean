import DependencyRegistration

/- Process each supply edge once. A stalled suffix includes both cycles
   and any jobs that still depend on them. -/
namespace No.DependencyOrder
open Std

structure Plan where
  ready : List Nat
  blocked : List Nat
  deriving BEq, Repr

private structure State where
  wait : HashMap Nat Nat
  queue : Queue Nat

private def start (roots : List Nat) (wait : HashMap Nat Nat) : State :=
  ⟨wait, { dList := roots.filter fun j => wait.getD j 0 == 0 }⟩

private def notify (s : State) (job : Nat) : State :=
  let n := s.wait.getD job 0
  ⟨s.wait.insert job (n-1), if n == 1 then s.queue.enqueue job else s.queue⟩

private def finish (roots done : List Nat) (s : State) : Plan :=
  ⟨done.reverse, roots.filter fun j => s.wait.getD j 0 != 0⟩

-- Each iteration consumes a different root. The bound is sufficient
-- even when no jobs start blocked.
private def run (roots : List Nat) (back : Registry) (done : List Nat) (s : State) : Nat → Plan
  | 0 => finish roots done s
  | fuel+1 =>
    match s.queue.dequeue? with
    | none => finish roots done s
    | some (src,q) =>
      run roots back (src::done) ((back.readers src).foldl notify ⟨s.wait,q⟩) fuel

def ofRegistry (roots : List Nat) (r : Registry) : Plan :=
  run roots r [] (start roots r.wait) roots.length

def schedule (roots : List Nat) (suppliers : Nat → List Nat) : Plan :=
  ofRegistry roots (register roots suppliers)

variable {roots : List Nat} {suppliers needs : Nat → List Nat} {job src : Nat} {r : Registry}

private def contents (q : Queue Nat) := q.dList ++ q.eList.reverse

private theorem popped {q q' : Queue Nat} (h : q.dequeue? = some (src,q')) :
    contents q = src :: contents q' := by
  unfold Queue.dequeue? at h
  split at h
  · cases h; simp [contents, *]
  · split at h
    · contradiction
    · cases h; simp [contents, *]

private theorem stopped {q : Queue Nat} (h : q.dequeue? = none) : contents q = [] := by
  unfold Queue.dequeue? at h
  split at h
  · contradiction
  · split at h
    · simp only [contents, *, List.nil_append]
    · contradiction

private theorem notified {jobs : List Nat} (nd : jobs.Nodup) (s : State) :
    let t := jobs.foldl notify s
    (∀ j, t.wait.getD j 0 =
      if j ∈ jobs then s.wait.getD j 0 - 1 else s.wait.getD j 0) ∧
    contents t.queue = contents s.queue ++ jobs.filter (fun j => s.wait.getD j 0 == 1) := by
  induction jobs generalizing s with
  | nil => simp
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨dec,push⟩ := ih tail (notify s j)
    simp only [List.foldl_cons]
    constructor
    · intro i
      rw [dec]
      by_cases e : j = i
      · subst i; simp [notify, fresh]
      · simp [notify,HashMap.getD_insert,e,Ne.symm e]
    · rw [push]
      have other : js.filter (fun k => (notify s j).wait.getD k 0 == 1) =
          js.filter (fun k => s.wait.getD k 0 == 1) := by
        apply List.filter_congr
        intro k hk
        have different : j ≠ k := fun e => fresh (e ▸ hk)
        simp [notify,HashMap.getD_insert,different]
      rw [other]
      by_cases eq : s.wait.getD j 0 = 1 <;>
        simp [notify,contents,Queue.enqueue,eq]

-- The reference counts and list views below are only used by the proof.
private def unmet (deps done : List Nat) := deps.filter (fun i => decide (i ∉ done))

private theorem unmet_zero {deps done : List Nat} :
    (unmet deps done).length = 0 ↔ ∀ i ∈ deps, i ∈ done := by
  simp [unmet, List.filter_eq_nil_iff]

private theorem debit {deps done : List Nat} (nd : deps.Nodup) (fresh : src ∉ done) :
    (unmet deps (src :: done)).length =
      if src ∈ deps then (unmet deps done).length - 1 else (unmet deps done).length := by
  have step : unmet deps (src :: done) = (unmet deps done).erase src := by
    unfold unmet
    rw [List.Nodup.erase_eq_filter (nd.filter _), List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases h : i = src <;> simp [h]
  rw [step]
  by_cases appears : src ∈ deps
  · rw [if_pos appears,List.length_erase_of_mem (by simp [unmet,appears,fresh])]
  · rw [if_neg appears,List.erase_of_not_mem (by simp [unmet,appears])]

private inductive Ordered (needs : Nat → List Nat) : List Nat → Prop where
  | nil : Ordered needs []
  | step {done j} : Ordered needs done → (∀ i ∈ needs j, i ∈ done) → Ordered needs (j::done)

private def reached (done : List Nat) (s : State) := done.reverse ++ contents s.queue

-- Reached jobs are exactly those with zero outstanding edges. Each
-- occurs once, in either the emitted prefix or the live FIFO.
private structure Valid (roots : List Nat) (needs : Nat → List Nat)
    (done : List Nat) (s : State) : Prop where
  count : ∀ j ∈ roots, s.wait.getD j 0 = (unmet (needs j) done).length
  once : (reached done s).Nodup
  mem : ∀ j, j ∈ reached done s ↔ j ∈ roots ∧ s.wait.getD j 0 = 0
  order : Ordered needs done

variable {done : List Nat} {s : State}

private theorem initial (nd : roots.Nodup) (edges : Registered roots needs r) :
    Valid roots needs [] (start roots r.wait) := by
  constructor
  · intro j h
    have allInputs : unmet (needs j) [] = needs j :=
      List.filter_eq_self.mpr (by simp)
    rw [allInputs]
    exact edges.counts j h
  · simpa [reached,contents,start] using
      nd.filter (fun j => r.wait.getD j 0 == 0)
  · intro j; simp [reached,contents,start]
  · exact .nil

private theorem partition (nd : roots.Nodup) (ok : Valid roots needs done s) :
    (reached done s ++ (finish roots done s).blocked).Perm roots := by
  have blocked (j : Nat) : j ∈ (finish roots done s).blocked ↔
      j ∈ roots ∧ s.wait.getD j 0 ≠ 0 := by simp [finish]
  have once : (reached done s ++ (finish roots done s).blocked).Nodup := by
    refine List.nodup_append.mpr ⟨ok.once,nd.filter _,?_⟩
    intro j zero i pos e
    subst i
    exact (blocked j |>.mp pos).2 ((ok.mem j).mp zero).2
  rw [List.perm_iff_count]
  intro i
  have same : i ∈ reached done s ++ (finish roots done s).blocked ↔ i ∈ roots := by
    rw [List.mem_append,ok.mem,blocked]
    grind
  rw [once.count,nd.count]
  simp only [same]

private theorem advance (nd : roots.Nodup) (edges : Registered roots needs r)
    (uniq : ∀ j, (needs j).Nodup)
    (ok : Valid roots needs done s) {q : Queue Nat}
    (pop : s.queue.dequeue? = some (src,q)) :
    Valid roots needs (src :: done)
      ((r.readers src).foldl notify ⟨s.wait,q⟩) := by
  have queue := popped pop
  have active : src ∈ roots ∧ s.wait.getD src 0 = 0 := by
    apply (ok.mem src).mp
    simp [reached,queue]
  have fresh : src ∉ done := by
    intro mem
    have separate := (List.nodup_append.mp ok.once).2.2
    exact separate src (List.mem_reverse.mpr mem) src (by simp [queue]) rfl
  rw [edges.readers]
  let jobs := roots.filter (fun j => decide (src ∈ needs j))
  let newJobs := jobs.filter (fun j => s.wait.getD j 0 == 1)
  let t := jobs.foldl notify ⟨s.wait,q⟩
  have jobsND : jobs.Nodup := nd.filter _
  have member (j) : j ∈ jobs ↔ j ∈ roots ∧ src ∈ needs j := by simp [jobs]
  have admitted (j) : j ∈ newJobs ↔ j ∈ jobs ∧ s.wait.getD j 0 = 1 := by
    simp [newJobs]
  obtain ⟨decr, push⟩ := notified jobsND ⟨s.wait,q⟩
  change ∀ j, t.wait.getD j 0 =
    if j ∈ jobs then s.wait.getD j 0 - 1 else s.wait.getD j 0 at decr
  change contents t.queue = contents q ++ newJobs at push
  have append : reached (src::done) t = reached done s ++ newJobs := by
    simp [reached,queue,push]
  change Valid roots needs (src::done) t
  constructor
  · intro j root
    rw [decr,ok.count j root,debit (uniq j) fresh]
    simp [member,root]
  · rw [append]
    refine List.nodup_append.mpr ⟨ok.once,jobsND.filter _,?_⟩
    intro j old i new e
    subst i
    have h := ((ok.mem j).mp old).2
    have k := ((admitted j).mp new).2
    omega
  · intro j
    rw [append,List.mem_append,ok.mem,admitted,decr]
    by_cases hit : j ∈ jobs
    · simp [hit,((member j).mp hit).1]
      omega
    · simp [hit]
  · exact .step ok.order (unmet_zero.mp ((ok.count src active.1).symm.trans active.2))

private structure Complete (roots : List Nat) (needs : Nat → List Nat) (p : Plan) : Prop where
  cover : (p.ready ++ p.blocked).Perm roots
  order : Ordered needs p.ready.reverse
  stable : p.blocked.Sublist roots
  stuck : ∀ j ∈ p.blocked, ∃ i ∈ needs j, i ∈ p.blocked

private theorem terminal (nd : roots.Nodup) (scope : ∀ j i, i ∈ needs j → i ∈ roots)
    (ok : Valid roots needs done s) (empty : contents s.queue = []) :
    Complete roots needs (finish roots done s) := by
  have perm := partition nd ok
  have seen : reached done s = done.reverse := by simp [reached,empty]
  rw [seen] at perm
  refine ⟨perm,by simpa [finish] using ok.order,List.filter_sublist,?_⟩
  intro j blocked
  have root := (List.mem_filter.mp blocked).1
  have pos : s.wait.getD j 0 ≠ 0 := by
    simpa using (List.mem_filter.mp blocked).2
  rw [ok.count j root,Ne,unmet_zero] at pos
  simp only [Classical.not_forall] at pos
  obtain ⟨i,dep,fresh⟩ := pos
  have member := perm.mem_iff.mpr (scope j i dep)
  exact ⟨i,dep,(List.mem_append.mp member).resolve_left (by simpa using fresh)⟩

private theorem complete (nd : roots.Nodup) (edges : Registered roots needs r)
    (uniq : ∀ j, (needs j).Nodup)
    (scope : ∀ j i, i ∈ needs j → i ∈ roots) {fuel : Nat}
    (bound : done.length + fuel = roots.length) (ok : Valid roots needs done s) :
    Complete roots needs (run roots r done s fuel) := by
  induction fuel generalizing done s with
  | zero =>
    have size := (partition nd ok).length_eq
    simp only [reached,List.length_append,List.length_reverse] at size
    exact terminal nd scope ok (List.length_eq_zero_iff.mp (by omega))
  | succ n ih =>
    rw [run]
    split
    · rename_i h
      exact terminal nd scope ok (stopped h)
    · rename_i src q h
      apply ih _ (advance nd edges uniq ok h)
      simp only [List.length_cons]
      omega

private theorem result (nd : roots.Nodup) :
    Complete roots (inputs (HashSet.ofList roots) suppliers) (schedule roots suppliers) := by
  apply complete nd (registered nd) (inputs_nodup _ _)
  · exact fun _ _ h => (inputs_iff.mp h).1
  · simp
  · exact initial nd (registered nd)

theorem covers (nd : roots.Nodup) :
    ((schedule roots suppliers).ready ++ (schedule roots suppliers).blocked).Perm roots :=
  (result nd).cover

private theorem before {earlier later : List Nat}
    (order : Ordered needs (later ++ job :: earlier)) :
    ∀ i ∈ needs job, i ∈ earlier := by
  induction later with
  | nil => cases order; assumption
  | cons x xs ih => cases order; exact ih (by assumption)

-- Every published bound was computed after all in-domain suppliers
-- of that job, independently of their numeric order.
theorem ready_before (nd : roots.Nodup) {earlier later : List Nat}
    (atJob : (schedule roots suppliers).ready = earlier ++ job :: later)
    (dep : Depends roots suppliers job src) : src ∈ earlier := by
  have order := (result (suppliers := suppliers) nd).order
  simp only [atJob,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at order
  exact List.mem_reverse.mp (before order src (inputs_iff.mpr dep))

theorem blocked_sublist (nd : roots.Nodup) :
    (schedule roots suppliers).blocked.Sublist roots :=
  (result nd).stable

private theorem excluded {group : List Nat} (order : Ordered needs done)
    (closed : ∀ j ∈ group, ∃ i ∈ needs j, i ∈ group) :
    ∀ j ∈ done, j ∉ group := by
  induction order with
  | nil => simp
  | @step done j _ earlier ih =>
    intro k mem hit
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨src,dep,member⟩ := closed k hit
      exact ih src (earlier src dep) member
    · exact ih k tail hit

-- A finite obstruction certifies exactly the cycles and the jobs that
-- wait on them. Every member has an internal supplier in the group, so
-- no member could be the first to run in any dependency-respecting order.
theorem blocked_iff (nd : roots.Nodup) :
    job ∈ (schedule roots suppliers).blocked ↔
      ∃ group : List Nat, job ∈ group ∧ group ⊆ roots ∧
        ∀ j ∈ group, ∃ i ∈ group, Depends roots suppliers j i := by
  have ok := result (suppliers := suppliers) nd
  constructor
  · intro hit
    refine ⟨_,hit,ok.stable.subset,?_⟩
    intro j h
    obtain ⟨i,dep,blocked⟩ := ok.stuck j h
    exact ⟨i,blocked,inputs_iff.mp dep⟩
  · rintro ⟨group,member,sub,closed⟩
    have disjoint := excluded (group := group) ok.order (by
      intro j h
      obtain ⟨i,waiting,dep⟩ := closed j h
      exact ⟨i,inputs_iff.mpr dep,waiting⟩)
    exact (List.mem_append.mp (ok.cover.mem_iff.mpr (sub member))).resolve_left
      (fun h => disjoint job (List.mem_reverse.mpr h) member)

-- A producer releases one pending dependency in every registered
-- reader. This count is independent of the per-root numerical budget.
def pending (roots : List Nat) (suppliers : Nat → List Nat) (done : List Nat) (job : Nat) :=
  (unmet (inputs (HashSet.ofList roots) suppliers job) done).length

theorem pending_start (nd : roots.Nodup) (member : job ∈ roots) :
    (register roots suppliers).wait.getD job 0 = pending roots suppliers [] job := by
  rw [(registered nd).counts _ member]
  exact congrArg List.length (List.filter_eq_self.mpr (by simp)).symm

theorem pending_zero :
    pending roots suppliers done job = 0 ↔
    ∀ src, Depends roots suppliers job src → src ∈ done := by
  simp only [pending,unmet_zero,inputs_iff]

theorem released (nd : roots.Nodup) (fresh : src ∉ done)
    (reader : job ∈ (register roots suppliers).readers src) :
    pending roots suppliers (src::done) job + 1 = pending roots suppliers done job := by
  rw [(registered nd).readers,List.mem_filter,decide_eq_true_eq] at reader
  have nonempty : pending roots suppliers done job ≠ 0 :=
    fun empty => fresh (pending_zero.mp empty src (inputs_iff.mp reader.2))
  unfold pending at *
  rw [debit (inputs_nodup ..) fresh,if_pos reader.2]
  omega

theorem still_waiting (nd : roots.Nodup) (member : job ∈ roots) :
    job ∈ (schedule roots suppliers).blocked ↔
    pending roots suppliers (schedule roots suppliers).ready job ≠ 0 := by
  constructor
  · intro stuck empty
    obtain ⟨src,dep,blocked⟩ := (result nd).stuck job stuck
    have seen := pending_zero.mp empty src (inputs_iff.mp dep)
    have nd' := (covers (suppliers:=suppliers) nd).symm.nodup nd
    exact (List.nodup_append.mp nd').2.2 src seen src blocked rfl
  · intro waiting
    rcases List.mem_append.mp ((covers (suppliers:=suppliers) nd).mem_iff.mpr member) with ready | stuck
    · obtain ⟨beforeJobs,rest,eq⟩ := List.append_of_mem ready
      apply False.elim
      apply waiting
      rw [pending_zero]
      intro i dep
      rw [eq]
      exact List.mem_append_left _ (ready_before nd eq dep)
    · exact stuck

#print axioms pending_start
#print axioms released
#print axioms still_waiting

-- A leaf contributes its final proposal without storing a temporary
-- supplier interval. Even a reader in the blocked suffix needs to see
-- an acyclic supplier. No blocked job publishes to a later reader.
def dispatch (roots : List Nat) (suppliers : Nat → List Nat) :=
  let r := register roots suppliers
  let order := ofRegistry roots r
  order.ready.map (fun i => (i,r.used i)) ++ order.blocked.map (fun i => (i,false))

theorem dispatch_order (roots suppliers) :
    (dispatch roots suppliers).map Prod.fst =
      (schedule roots suppliers).ready ++ (schedule roots suppliers).blocked := by
  simp [dispatch,schedule,List.map_map,Function.comp_def]

theorem publishes_iff (nd : roots.Nodup) :
    (src,true) ∈ dispatch roots suppliers ↔
      src ∈ (schedule roots suppliers).ready ∧ ∃ j ∈ roots, Depends roots suppliers j src := by
  simp [dispatch,schedule,used_iff nd]
  grind

-- The repeated edge is separated by unrelated reads. Root 8 is
-- published for a blocked reader only. Self and stale ports are inert.
#guard Id.run do
  let sources := fun
    | 2 => [8,4,9,8,2]
    | 4 => [2,2]
    | 6 => [6,9]
    | _ => []
  let roots := [2,4,6,8]
  let r := register roots sources
  return r.readers 8 == [2] && r.wait.getD 2 0 == 2 &&
    dispatch roots sources == [(6,false),(8,true),(2,false),(4,false)]

#print axioms dispatch_order
#print axioms publishes_iff

-- Two sources ready at the start. Releasing the first appends its
-- readers behind the second, in root order. Repeated and stale ports
-- leave both the queue and the cycle obstruction unchanged.
#guard schedule [0,1,2,3,4,5,6,7,8] (fun
  | 0 => [4,4,9]
  | 1 => [2,4]
  | 2 => [4,2]
  | 3 => [1,5]
  | 4 => [4,9]
  | 6 => [7]
  | 7 => [6,5]
  | 8 => [0,6]
  | _ => []) == ⟨[4,5,0,2,1,3],[6,7,8]⟩

#print axioms covers
#print axioms ready_before
#print axioms blocked_sublist
#print axioms blocked_iff
end No.DependencyOrder
