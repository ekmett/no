import FrontierRelease

/- Finite progress for the watchdog in decoder::scheduled. The frontier
   remains the one used for coverage. A parked subtree need not be a
   single terminal path and can meet already removed regions. -/
namespace No.FrontierCut.Retry
open DyadicExposure Exposure BitTape

structure Clock where
  quantum : Nat
  retry : Option Nat

-- Only additional decisions advance the slice. A late round can start
-- above the ceiling and never shrinks back to it.
def advance (cap q : Nat) : Nat → Nat
  | 0 => q
  | n+1 => let x := advance cap q n
           if x < cap then min (2*x) cap else x

theorem earned (cap q n) : q ≤ advance cap q n ∧ advance cap q n ≤ max cap q := by
  induction n with
  | zero => rw [advance]; omega
  | succ n ih => rw [advance]; split <;> omega

-- Saturation is at the host's largest step count, independently
-- of the smaller ceiling used for rewards within a round.
def park (cap host slice : Nat) (clock : Clock) : Clock :=
  let next := min host (2*slice)
  ⟨max clock.quantum (min next cap),some next⟩

-- The global debit includes the deterministic prefix and charges at
-- least one step even on a pure checkpoint hit.
structure Meter where
  decisions : Nat
  left : Nat
  reserve : Nat

def charge (budget : Nat) (p : Meter) := max 1 (budget - p.left - p.reserve)

structure Paid (budget cost : Nat) (p : Meter) : Prop where
  available : p.left + p.reserve ≤ budget
  limited : charge budget p ≤ cost

-- At the last resume, available includes any earlier reserve. Effort
-- since the first decision includes skipped work on a cache hit.
def reserved (available slice effort : Nat) := available - (slice - effort)

theorem resume (available slice effort used : Nat)
    (fit : used ≤ available - reserved available slice effort) :
    let reserve := reserved available slice effort
    let left := available - reserve - used
    left + reserve + used = available ∧
      (effort + (available-reserve)) - left = effort + used := by
  unfold reserved at *
  dsimp only
  omega

-- A strict bound for unfinished work must hold both for actual charges
-- and for logical effort. With no reserve the global budget ran out.
def Expired (budget slice cost : Nat) (p : Meter) :=
  p.left = 0 ∧ budget - p.reserve < cost ∧
    (0 < p.reserve → ∃ available effort, available ≤ budget ∧
      p.reserve = reserved available slice effort ∧ effort + (available-p.reserve) < cost)

theorem timed {budget slice cost p} (funded : cost ≤ budget)
    (stopped : Expired budget slice cost p) : slice < cost := by
  obtain ⟨_,small,paid⟩ := stopped
  obtain ⟨_,_,_,eq,bound⟩ := paid (by omega)
  unfold reserved at eq
  omega

-- k further restarts suffice to reach the bound. Keep enough
-- information about the last timeout to justify overwriting retry.
private structure Fits (host cost k : Nat) (clock : Clock) : Prop where
  size : clock.quantum ≤ host
  enough : cost ≤ clock.quantum * 2^k
  pending : ∀ next, clock.retry = some next →
    next ≤ min host (2*clock.quantum) ∧ 0 < k ∧ cost ≤ next * 2^(k-1)

variable {host cost cap k : Nat} {clock : Clock}

theorem largest (fits : clock.quantum ≤ host) (limit : cap ≤ host) (n : Nat) :
    let slice := advance cap clock.quantum n
    let next := park cap host slice clock
    slice ≤ next.quantum ∧ next.quantum ≤ host ∧
      ∀ old ≤ min host (2*clock.quantum), old ≤ min host (2*slice) := by
  have := earned cap clock.quantum n
  unfold park
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  intro old h
  omega

private theorem Fits.timeout (ok : Fits host cost k clock) (limit : cap ≤ host)
    (room : cost ≤ host) {n} (short : advance cap clock.quantum n < cost) :
    Fits host cost k (park cap host (advance cap clock.quantum n) clock) := by
  have ⟨grow,_⟩ := earned cap clock.quantum n
  have ⟨next,inside,_⟩ := largest ok.size limit n
  refine ⟨inside, Nat.le_trans ok.enough (Nat.mul_le_mul_right _ (Nat.le_trans grow next)),?_⟩
  intro x hit
  cases hit
  have enough := ok.enough
  cases k with
  | zero => simp at enough; omega
  | succ k =>
    refine ⟨by simp only [park]; omega,by omega,?_⟩
    simp only [Nat.succ_sub_one]
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_right_comm,Nat.mul_comm clock.quantum] at enough
    rcases Nat.le_total host (2 * advance cap clock.quantum n) with h|h
    · rw [Nat.min_eq_left h]
      exact Nat.le_trans room (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.min_eq_right h]
      exact Nat.le_trans enough (Nat.mul_le_mul_right _ (by omega))

-- A finite partition on one common grid. The potential counts paths
-- with any active completion. No particular representative needs to be
-- picked again. This is a proof measure, never a grid allocated by Rust.
structure Tree (α : Type) where
  depth : Nat
  paths : List (Path α)
  full : closed depth paths
  host : Nat
  cap : Nat
  limit : cap ≤ host
  cost : Nat
  positive : 0 < cost
  room : cost ≤ host

variable {α : Type} {tree : Tree α} {p : Path α} {ks : Leaves} {e : Observation α}

def live (d : Nat) (keys : Leaves) (path : Path α) :=
  (cells path).any fun i => decide (0 < visits (encode d i) keys)

def count (tree : Tree α) (keys : Leaves) := tree.paths.countP (live tree.depth keys)

theorem cut (fits : digits e ≤ tree.depth) (mem : p ∈ tree.paths)
    (whole : ∀ i ∈ cells p, owns i (aligned tree.depth e)) :
    ∀ i ∈ cells p, visits (encode tree.depth i) (debit ks e) = 0 := by
  intro i hi
  have inside : i < 2^tree.depth :=
    Nat.lt_of_lt_of_le (of_decide_eq_true (mem_cells.mp hi)).2 (bounds tree.full mem).2
  have depth : digits e ≤ (encode tree.depth i).length := by rwa [encode_length]
  obtain ⟨lo,ht⟩ := Nat.max_le.mp depth
  rw [debit,removed lo ht,owned depth,encode_length,decode inside,if_pos (whole i hi)]

theorem decreases (fits : digits e ≤ tree.depth) (mem : p ∈ tree.paths)
    (hit : live tree.depth ks p) (whole : ∀ i ∈ cells p, owns i (aligned tree.depth e)) :
    count tree (debit ks e) < count tree ks := by
  have miss : ¬live tree.depth (debit ks e) p := by
    intro liveNow
    obtain ⟨i,hi,pos⟩ := List.any_eq_true.mp liveNow
    rw [cut fits mem whole i hi] at pos
    contradiction
  have less (ps : List (Path α)) :
      ps.countP (live tree.depth (debit ks e)) ≤ ps.countP (live tree.depth ks) := by
    apply List.countP_mono_left
    intro q _ yes
    obtain ⟨i,hi,pos⟩ := List.any_eq_true.mp yes
    exact List.any_eq_true.mpr ⟨i,hi,decide_eq_true
      (Nat.lt_of_lt_of_le (of_decide_eq_true pos) (removed_le ..))⟩
  obtain ⟨l,r,eq⟩ := List.append_of_mem mem
  have a := less l
  have b := less r
  simp only [count,eq,List.countP_append,List.countP_cons,hit,if_pos,if_neg miss]
  omega

structure State (α : Type) where
  watch : Watch Leaves
  done : List (Observation α)
  clock : Clock
  budget : Nat

def paid (tree : Tree α) (s : State α) := s.done.map (aligned tree.depth)

private structure Safe (tree : Tree α) (s : State α) (k : Nat) : Prop where
  frontier : s.watch.Valid s.done
  sizes : precision s.done ≤ tree.depth
  authentic : paid tree s ⊆ tree.paths
  unique : (paid tree s).Nodup
  fresh : s.clock.retry = none → s.watch.active = s.watch.persistent
  fits : Fits tree.host tree.cost k s.clock

variable {s : State α}

-- Every cell in a terminal region has the same persistent status,
-- even after unrelated parks. Only a matching committed path erases it.
private theorem Safe.resident (ok : Safe tree s k) (mem : p ∈ tree.paths) (i)
    (cell : i ∈ cells p) :
    0 < visits (encode tree.depth i) s.watch.persistent ↔ p ∉ paid tree s := by
  have lt := Nat.lt_of_lt_of_le (of_decide_eq_true (mem_cells.mp cell)).2
    (bounds tree.full mem).2
  have ready : precision s.done ≤ (encode tree.depth i).length := by
    rw [encode_length]
    exact ok.sizes
  have found : (paid tree s).any (owns i) ↔ p ∈ paid tree s := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨q,hq,here⟩
      have eq := receipt tree.full mem (mem_cells.mp cell)
      have same : q ∈ tree.paths.filter (owns i) := List.mem_filter.mpr ⟨ok.authentic hq,here⟩
      rw [eq,List.mem_singleton] at same
      exact same ▸ hq
    · exact fun h => ⟨_,h,mem_cells.mp cell⟩
  rw [visits,ok.frontier.1.countP_eq,←visits,live_at ready,encode_length,decode lt]
  change 0 < (if (paid tree s).any (owns i) then 0 else 1) ↔ _
  split <;> simp_all

private theorem Safe.complete (ok : Safe tree s k)
    (no : count tree s.watch.persistent = 0) : (paid tree s).Perm tree.paths := by
  classical
  have all : tree.paths ⊆ paid tree s := by
    intro q mem
    have cell : q.lo ∈ cells q := mem_cells.mpr (by simp [owns,(bounds tree.full mem).1])
    apply Classical.byContradiction
    intro absent
    exact List.countP_eq_zero.mp no q mem (List.any_eq_true.mpr
      ⟨_,cell,decide_eq_true ((ok.resident mem _ cell).mpr absent)⟩)
  have one : tree.paths.Nodup :=
    List.Pairwise.of_map Path.lo (fun _ _ ne eq => ne (congrArg _ eq)) (distinct tree.full)
  rw [List.perm_iff_count]
  intro q
  rw [one.count,ok.unique.count]
  simp only [show q ∈ paid tree s ↔ q ∈ tree.paths from
    ⟨fun h => ok.authentic h,fun h => all h⟩]

private theorem Safe.closed (ok : Safe tree s k) (perm : (paid tree s).Perm tree.paths) :
    closed (precision s.done) (normalize s.done) := by
  have full := permuted tree.full perm
  rw [paid,resized ok.sizes] at full
  have exactGrid := scale_closed (precision s.done) (tree.depth-precision s.done) (normalize s.done)
  rw [Nat.add_sub_of_le ok.sizes] at exactGrid
  rwa [← exactGrid]

private theorem Safe.empty (ok : Safe tree s k) (no : count tree s.watch.persistent = 0) :
    s.watch.persistent = [] :=
  (ok.frontier.1.trans (List.Perm.of_eq (spent (ok.closed (ok.complete no))))).eq_nil

def initial (α : Type) (first budget : Nat) : State α :=
  ⟨Watch.initial,[],⟨first,none⟩,budget⟩

def finish (s : State α) (p : Meter) (e : Observation α) : State α :=
  ⟨s.watch.finish e,s.done ++ [e],s.clock,s.budget - charge s.budget p⟩

def timeout (tree : Tree α) (s : State α) (p : Meter) (e : Observation α) : State α :=
  ⟨s.watch.park e.low e.high,s.done,
   park tree.cap tree.host (advance tree.cap s.clock.quantum p.decisions) s.clock,
   s.budget - charge s.budget p⟩

def restart (s : State α) (next : Nat) : State α :=
  ⟨s.watch.retry,s.done,⟨next,none⟩,s.budget⟩

-- Prefixes of an all-path walk at sufficient precision. A timeout can
-- park a larger cylinder but it must include the selected terminal
-- interval in full. A pending bit, unresolved census, resource limit
-- or early first success is a different exit from this contract.
inductive Trace (tree : Tree α) (first budget : Nat) : State α → Nat → Nat → Prop
  | start : Trace tree first budget (initial α first budget) 0 0
  | terminal {n r s} (before : Trace tree first budget s n r) (meter : Meter)
      (e : Observation α) (chargeOK : Paid s.budget tree.cost meter)
      (resolution : digits e ≤ tree.depth)
      (known : aligned tree.depth e ∈ tree.paths)
      (hit : live tree.depth s.watch.active (aligned tree.depth e)) :
      Trace tree first budget (finish s meter e) (n+1) r
  | park {n r s} (before : Trace tree first budget s n r) (meter : Meter) (e : Observation α)
      (chargeOK : Paid s.budget tree.cost meter)
      (expired : Expired s.budget (advance tree.cap s.clock.quantum meter.decisions) tree.cost meter)
      (resolution : digits e ≤ tree.depth)
      {path : Path α} (known : path ∈ tree.paths) (hit : live tree.depth s.watch.active path)
      (ancestor : ∀ i ∈ cells path, owns i (aligned tree.depth e)) :
      Trace tree first budget (timeout tree s meter e) (n+1) r
  | retry {n r s} (before : Trace tree first budget s n r)
      (empty : s.watch.active = []) {next : Nat} (raised : s.clock.retry = some next) :
      Trace tree first budget (restart s next) n (r+1)

variable {first budget n r : Nat}

private theorem Safe.finish (ok : Safe tree s k) (p : Meter)
    (resolution : digits e ≤ tree.depth) (known : aligned tree.depth e ∈ tree.paths)
    (hit : live tree.depth s.watch.active (aligned tree.depth e)) :
    Safe tree (finish s p e) k := by
  obtain ⟨i,cell,active⟩ := List.any_eq_true.mp hit
  have fresh := (ok.resident known i cell).mp (Nat.lt_of_lt_of_le (of_decide_eq_true active)
    (ok.frontier.2 _))
  refine ⟨ok.frontier.finish e,?_,?_,?_,?_,ok.fits⟩
  · exact (least ..).mpr (by
      simp only [Retry.finish,List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨(least ..).mp ok.sizes,resolution⟩)
  · simp only [paid,Retry.finish,List.map_append,List.map_singleton,List.append_subset]
    exact ⟨ok.authentic,by simpa using known⟩
  · rw [paid,Retry.finish]
    simp only [List.map_append,List.map_singleton,List.nodup_append]
    exact ⟨ok.unique,by simp,by simpa [paid] using fresh⟩
  · intro h
    simp only [Retry.finish,Watch.finish,ok.fresh h]

private theorem Safe.pool (ok : Safe tree s k) (busy : s.watch.persistent ≠ []) :
    0 < k * tree.paths.length + count tree s.watch.active := by
  cases ready : s.clock.retry with
  | none =>
    rw [ok.fresh ready]
    have positive : count tree s.watch.persistent ≠ 0 := fun z => busy (ok.empty z)
    omega
  | some x =>
    have hk := (ok.fits.pending x ready).2.1
    have many : tree.paths ≠ [] := by
      intro none
      have := totals tree.full
      rw [none] at this
      exact Nat.ne_of_gt (Nat.two_pow_pos _) this.symm
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hk (List.length_pos_iff.mpr many)) (Nat.le_add_right ..)

-- Charge a full worst-case probe against the upper bound, even if a
-- cache hit required only one step of actual work.
private theorem invariant {rounds : Nat}
    (fits : first ≤ tree.host) (covers : tree.cost ≤ first * 2^rounds)
    (funded : (rounds+1)*tree.paths.length*tree.cost ≤ budget)
    (run : Trace tree first budget s n r) :
    ∃ k, Safe tree s k ∧ k + r = rounds ∧
      n + (k * tree.paths.length + count tree s.watch.active) ≤ (rounds+1)*tree.paths.length ∧
      (k * tree.paths.length + count tree s.watch.active)*tree.cost ≤ s.budget := by
  induction run with
  | start =>
    refine ⟨rounds,⟨Watch.start,by simp [initial,precision],by simp [initial,paid],
      by simp [initial,paid],fun _ => rfl,⟨fits,covers,by simp [initial]⟩⟩,rfl,?_,?_⟩
    · have small : count tree (initial α first budget).watch.active ≤ tree.paths.length :=
        List.countP_le_length
      rw [Nat.succ_mul]
      omega
    · apply Nat.le_trans _ funded
      apply Nat.mul_le_mul_right
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left List.countP_le_length _
  | @terminal n r s before meter event limited precision member hit ih =>
    obtain ⟨k,ok,round,spent,left⟩ := ih
    have debitBound := limited.limited
    have drop := decreases precision member hit (fun _ h => mem_cells.mp h)
    have work := Nat.mul_le_mul_right tree.cost
      (Nat.add_le_add_left drop (k*tree.paths.length))
    rw [Nat.add_succ,Nat.succ_mul] at work
    refine ⟨k,ok.finish meter precision member hit,round,?_,?_⟩
    all_goals simp only [finish,Watch.finish]; omega
  | @park n r s before meter event limited expired precision path member hit ancestor ih =>
    obtain ⟨k,ok,round,spent,left⟩ := ih
    have debitBound := limited.limited
    have drop := decreases precision member hit ancestor
    have work := Nat.mul_le_mul_right tree.cost
      (Nat.add_le_add_left drop (k*tree.paths.length))
    rw [Nat.add_succ,Nat.succ_mul] at work
    have enough : tree.cost ≤ s.budget := by omega
    have next := ok.fits.timeout tree.limit tree.room (timed enough expired)
    refine ⟨k,⟨ok.frontier.park _ _,ok.sizes,ok.authentic,ok.unique,
      by simp [timeout,Retry.park],next⟩,round,?_,?_⟩
    all_goals simp only [timeout,Watch.park]; unfold debit at drop work; omega
  | @retry n r s before empty next raised ih =>
    obtain ⟨k,ok,round,spent,left⟩ := ih
    obtain ⟨size,pos,large⟩ := ok.fits.pending next raised
    have within : (k-1)*tree.paths.length + count tree s.watch.persistent ≤
        k * tree.paths.length := by
      have cap : count tree s.watch.persistent ≤ tree.paths.length := List.countP_le_length
      have eq := Nat.succ_mul (k-1) tree.paths.length
      rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] at eq
      omega
    refine ⟨k-1,⟨ok.frontier.retry,ok.sizes,ok.authentic,ok.unique,fun _ => rfl,
      ⟨(Nat.le_min.mp size).1,large,by simp [restart]⟩⟩,by omega,?_,?_⟩
    · simp only [restart,Watch.retry]; omega
    · exact Nat.le_trans (Nat.mul_le_mul_right tree.cost (Nat.le_trans within
        (Nat.le_add_right ..))) left

-- At the endpoint depth every extension of one prefix belongs to
-- a single terminal path. An arbitrary shorter CLI bit limit need not
-- suffice, even if the branching factor is small.
theorem resolved (tree : Tree α) {bits : Key} (enough : bits.length = tree.depth) :
    ∃ path ∈ tree.paths, ∀ tail : Key,
      owns (number (bits ++ tail)) (path.scale tail.length) := by
  have fits := (canonical bits).1
  rw [enough] at fits
  have one := coverage tree.full (number bits)
  rw [if_pos fits] at one
  obtain ⟨p,hit⟩ := List.length_eq_one_iff.mp one
  have mem : p ∈ tree.paths.filter (owns (number bits)) := by simp [hit]
  obtain ⟨inside,owner⟩ := List.mem_filter.mp mem
  obtain ⟨lo,hi⟩ := of_decide_eq_true owner
  refine ⟨p,inside,fun tail => ?_⟩
  have min := Nat.mul_le_mul_right (2^tail.length) lo
  have max := Nat.mul_le_mul_right (2^tail.length) hi
  rw [Nat.succ_mul] at max
  have := (canonical tail).1
  simp only [owns,Path.scale,number_append,decide_eq_true_eq]
  omega

structure Enough (tree : Tree α) (first budget rounds : Nat) : Prop where
  start : first ≤ tree.host
  fits : budget ≤ tree.host
  growth : tree.cost ≤ first * 2^rounds
  supply : (rounds+1)*tree.paths.length*tree.cost ≤ budget

variable {rounds : Nat}

-- The last expired slice determines retry even after the immediate
-- sibling reward has stopped growing. Overwriting it cannot reduce
-- the allowance of an earlier parked interval in the current round.
theorem raised (funded : Enough tree first budget rounds)
    (run : Trace tree first budget s n r) {old : Nat} (prior : s.clock.retry = some old)
    (decisions : Nat) :
    old ≤ min tree.host (2 * advance tree.cap s.clock.quantum decisions) := by
  obtain ⟨_,ok,_⟩ := invariant funded.start funded.growth funded.supply run
  exact (largest ok.fits.size tree.limit decisions).2.2 old (ok.fits.pending old prior).1

theorem retained (funded : Enough tree first budget rounds)
    (run : Trace tree first budget s n r) (mem : p ∈ tree.paths) (i) (cell : i ∈ cells p) :
    0 < visits (encode tree.depth i) s.watch.retry.active ↔ p ∉ paid tree s := by
  obtain ⟨_,ok,_⟩ := invariant funded.start funded.growth funded.supply run
  exact ok.resident mem i cell

-- Every admitted nonfinal prefix has room for another full probe or
-- a restart. The sum of both transition counts is bounded independently
-- of how the next live address is selected.
theorem progress (funded : Enough tree first budget rounds)
    (run : Trace tree first budget s n r) :
    r ≤ rounds ∧ n ≤ (rounds+1)*tree.paths.length ∧ s.watch.Valid s.done ∧
      (s.watch.persistent ≠ [] →
        n < (rounds+1)*tree.paths.length ∧ tree.cost ≤ s.budget ∧
        (s.watch.active = [] → ∃ next, s.clock.retry = some next)) := by
  obtain ⟨k,ok,ctr,spent,left⟩ :=
    invariant funded.start funded.growth funded.supply run
  refine ⟨by omega,by omega,ok.frontier,fun more => ?_⟩
  have pos := ok.pool more
  refine ⟨by omega,Nat.le_trans (Nat.le_mul_of_pos_left _ pos) left,?_⟩
  intro parked
  cases ready : s.clock.retry with
  | none => exact False.elim (more ((ok.fresh ready).symm.trans parked))
  | some next => exact ⟨next,rfl⟩

def Stopped (tree : Tree α) (s : State α) :=
  s.watch.persistent = [] ∨ s.budget < tree.cost ∨ s.watch.active = [] ∧ s.clock.retry = none

-- A complete trace recovers each *occurrence*, including paths
-- with the same answer or no answer. No uniform sampling hypothesis.
theorem saturation (funded : Enough tree first budget rounds)
    (run : Trace tree first budget s n r) (stop : Stopped tree s) :
    s.watch.persistent = [] ∧ (paid tree s).Perm tree.paths ∧
      ∀ pick, mass pick (paid tree s) = mass pick tree.paths := by
  have empty : s.watch.persistent = [] := by
    apply Classical.byContradiction
    intro more
    obtain ⟨_,balance,can⟩ := (progress funded run).2.2.2 more
    rcases stop with done|short|⟨none,no⟩
    · contradiction
    · omega
    · obtain ⟨_,hit⟩ := can none
      rw [no] at hit
      contradiction
  obtain ⟨_,ok,_⟩ := invariant funded.start funded.growth funded.supply run
  have perm := ok.complete (by simp [count,empty,live,visits])
  exact ⟨empty,perm,fun pick =>
    (perm.map (fun p : Path α => if pick p.answer then p.width else 0)).sum_nat⟩

-- The existing callback check can now discharge the mass condition.
-- Authorization of the proof associated with a row is still separate.
theorem released (funded : Enough tree first budget rounds)
    (run : Trace tree first budget s n r) (stop : Stopped tree s)
    {cs : List (PathMass.Callback α)} (same : s.done = PathMass.frames cs)
    (valid : ∀ c ∈ cs, c.ok) :
    s.watch.ready (PathMass.collect (fun _ => true) cs) := by
  obtain ⟨_,ok,_⟩ := invariant funded.start funded.growth funded.supply run
  apply (release_iff (s:=s.watch) (same ▸ ok.frontier) valid).mpr
  rw [← same]
  exact ok.closed (saturation funded run stop).2.1

-- Deleting only the first cell of a terminal path would leave the
-- path active. A whole-region park empties this round, not the tree.
#guard Id.run do
  let path : Path Unit := ⟨0,4,none⟩
  let one := Watch.initial.park (some []) (some [false,true])
  let all := Watch.initial.park (some []) none
  return live 2 one.active path && !live 2 all.active path &&
    live 2 all.retry.active path && live 2 all.persistent path

#print axioms earned
#print axioms resume
#print axioms timed
#print axioms largest
#print axioms cut
#print axioms decreases
#print axioms resolved
#print axioms raised
#print axioms retained
#print axioms progress
#print axioms saturation
#print axioms released
end No.FrontierCut.Retry
