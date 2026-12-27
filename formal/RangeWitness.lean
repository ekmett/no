import RangeTraversal

/- One finite replay can be reached while unrelated probes time out
   indefinitely. Count live grid cells for a finite number of rounds.
   No complete list of terminal paths is required. -/
namespace No.RangeBound.Witness
set_option autoImplicit false
open DyadicExposure Exposure BitTape FrontierCut
open FrontierCut.Retry (Meter Paid)

variable {α : Type} {d i : Nat} {ks : Leaves} {e : Observation α}

private theorem upper {a : Endpoint} (size : places a ≤ d) : units d a ≤ 2^d := by
  cases a with
  | none => simp [units,places]
  | some bs =>
    change bs.length ≤ d at size
    have le := Nat.mul_le_mul_right (2^(d-bs.length)) (Nat.le_of_lt (canonical bs).1)
    rw [← Nat.pow_add,Nat.add_sub_of_le size] at le
    exact le

private theorem bound (size : digits e ≤ d) (owned : owns i (aligned d e)) : i < 2^d :=
  Nat.lt_of_lt_of_le (of_decide_eq_true owned).2 (upper (Nat.max_le.mp size).2)

-- The finite grid is a proof measure only. Each actual debit must
-- remove at least one cell live in this round.
def remaining (d : Nat) (ks : Leaves) :=
  (List.range (2^d)).countP (fun j => decide (0 < visits (encode d j) ks))

theorem decreases (size : digits e ≤ d) (hit : Retry.live d ks (aligned d e)) :
    remaining d (debit ks e) < remaining d ks := by
  obtain ⟨i,cell,active⟩ := List.any_eq_true.mp hit
  have atCell := mem_cells.mp cell
  have small := bound size atCell
  have deep : digits e ≤ (encode d i).length := by rwa [encode_length]
  obtain ⟨l,r⟩ := Nat.max_le.mp deep
  have gone : visits (encode d i) (debit ks e) = 0 := by
    rw [debit,removed l r,owned deep,encode_length,decode small,if_pos atCell]
  have sub (xs : List Nat) :
      xs.countP (fun j => decide (0 < visits (encode d j) (debit ks e))) ≤
        xs.countP (fun j => decide (0 < visits (encode d j) ks)) := by
    apply List.countP_mono_left
    intro j _ yes
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true yes) (removed_le ..))
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem (List.mem_range.mpr small)
  have a := sub xs
  have b := sub ys
  simp only [remaining,eq,List.countP_append,List.countP_cons,gone,active,if_true,
    Nat.lt_irrefl,decide_false,Bool.false_eq_true,if_false]
  omega

private theorem outside (size : digits e ≤ d) (lt : i < 2^d)
    (miss : ¬ owns i (aligned d e)) :
    visits (encode d i) (debit ks e) = visits (encode d i) ks := by
  have deep : digits e ≤ (encode d i).length := by rwa [encode_length]
  obtain ⟨l,r⟩ := Nat.max_le.mp deep
  rw [debit,removed l r,owned deep,encode_length,decode lt,if_neg miss]

-- The witness is a single checked value with a finite decoder replay.
-- The connection between the value and the underlying source is
-- supplied by the caller's check and the local consistency laws below.
structure Goal (α : Type) where
  accepts : α → Bool
  checked : α → Prop
  value : α
  valid : checked value
  wanted : accepts value
  key : Window.Bits
  path : List Request
  cursor : Cursor
  replayed : replay key path = some cursor
  depth : Nat
  precision : digits (cursor.receipt (some value)).observation ≤ depth
  cost : Nat
  perProbe : Nat
  host : Nat
  first : Nat
  rounds : Nat
  room : cost ≤ host
  cap : cost ≤ perProbe
  growth : cost ≤ first * 2^rounds

variable {g : Goal α}

def Goal.target (g : Goal α) :=
  aligned g.depth (g.cursor.receipt (some g.value)).observation

theorem Goal.nonempty (g : Goal α) : owns g.target.lo g.target := by
  have ok := (RangeBound.replayed g.replayed).range.bounds
  have h := mass (lo:=g.cursor.window.low) (hi:=g.cursor.window.high)
    (by omega) ok.2.2.2 (g.cursor.used.take g.cursor.window.emitted)
    g.cursor.window.deferred (some g.value) g.precision
  have pos : 0 < g.target.width * 2^(32+(g.cursor.used.take g.cursor.window.emitted).length+
      g.cursor.window.deferred) := by
    rw [Goal.target]
    exact h.symm ▸ Nat.mul_pos (Nat.sub_pos_of_lt (by omega)) (Nat.two_pow_pos g.depth)
  have wide := Nat.pos_of_mul_pos_right pos
  rw [owns,decide_eq_true_eq]
  unfold Path.width at wide
  omega


def Goal.limit (g : Goal α) := 2 * ((g.rounds+1) * 2^g.depth)

def touches (g : Goal α) (e : Observation α) :=
  ∃ i, owns i g.target ∧ owns i (aligned g.depth e)

-- Only the witness region has a timeout obligation: any delay
-- covering it must genuinely run short of its finite cost.
inductive Reply (α : Type) where
  | terminal (bonus : Bool) (meter : Meter) (e : Observation α)
  | park (bonus : Bool) (meter : Meter) (e : Observation α) (grant : Nat)
  | cutoff

-- A paid standard attempt can enable at most one bonus probe before
-- more active work. We need no bound on the exact debt threshold.
structure State (α : Type) extends Retry.State α where
  credit : Bool

def start (g : Goal α) (fuel : Nat) : State α :=
  ⟨Retry.initial α g.first fuel,false⟩

def restart (s : State α) (next : Nat) : State α :=
  ⟨Retry.restart s.toState next,false⟩

variable {bonus : Bool} {s : State α} {m : Meter} {grant fuel n r k : Nat}
  {probe : State α → Reply α}

-- A bonus uses credit instead of a second active key. This suffices
-- for liveness. Exact-once reporting additionally needs a persistent
-- live hit, even on bonus attempts.
structure Probe (g : Goal α) (s : State α) (m : Meter) (e : Observation α) (bonus : Bool := false) : Prop where
  paid : Paid s.budget g.perProbe m
  size : digits e ≤ g.depth
  live : if bonus then s.credit = true else Retry.live g.depth s.watch.active (aligned g.depth e)

def Legal (g : Goal α) (s : State α) : Reply α → Prop
  | .terminal bonus m e => Probe g s m e bonus ∧
      (∀ a, e.answer = some a → g.checked a) ∧ (touches g e → e.answer = some g.value)
  | .park bonus m e grant => Probe g s m e bonus ∧ s.clock.quantum ≤ grant ∧
      (touches g e → Retry.Expired s.budget grant g.cost m)
  | .cutoff => False

-- Ordered probes can increase their own grant. Retain the largest
-- saturated double for the next round, never charging it in advance.
private def activeAfter (s : State α) (e : Observation α) (bonus : Bool) :=
  if bonus then s.watch.active else debit s.watch.active e

def finish (s : State α) (m : Meter) (e : Observation α) (bonus : Bool) : State α :=
  ⟨Retry.finish s.toState m e,!bonus⟩

def park (g : Goal α) (s : State α) (m : Meter) (e : Observation α) (grant : Nat) (bonus : Bool) : State α :=
  let next := max (s.clock.retry.getD 0) (min g.host (2*grant))
  ⟨⟨⟨s.watch.persistent,activeAfter s e bonus⟩,s.done,⟨s.clock.quantum,some next⟩,
    s.budget - Retry.charge s.budget m⟩,!bonus⟩

-- Prefixes of the actual probe function before its first accepted
-- answer. Rejected terminals and timeouts affect different frontiers.
inductive Run (g : Goal α) (fuel : Nat) (probe : State α → Reply α) :
    State α → Nat → Nat → Prop where
  | start : Run g fuel probe (start g fuel) 0 0
  | reject {s n r bonus m e} (prior : Run g fuel probe s n r)
      (reply : probe s = .terminal bonus m e) (ok : Legal g s (.terminal bonus m e))
      (miss : ¬e.answer.any g.accepts) :
      Run g fuel probe (finish s m e bonus) (n+1) r
  | pause {s n r bonus m e grant} (prior : Run g fuel probe s n r)
      (reply : probe s = .park bonus m e grant) (ok : Legal g s (.park bonus m e grant)) :
      Run g fuel probe (park g s m e grant bonus) (n+1) r
  | retry {s n r next} (prior : Run g fuel probe s n r)
      (empty : s.watch.active = []) (saved : s.clock.retry = some next) :
      Run g fuel probe (restart s next) n (r+1)

def Resident (g : Goal α) (ks : Leaves) :=
  ∀ i, owns i g.target → 0 < visits (encode g.depth i) ks

private theorem Resident.outside (here : Resident g ks)
    (size : digits e ≤ g.depth) (skip : ¬ touches g e) : Resident g (debit ks e) := by
  intro i cell
  rw [Witness.outside size (bound g.precision cell) (fun yes => skip ⟨i,cell,yes⟩)]
  exact here i cell

private theorem Resident.positive (here : Resident g ks) : 0 < remaining g.depth ks :=
  List.countP_pos_iff.mpr ⟨_,List.mem_range.mpr (bound g.precision g.nonempty),
    decide_eq_true (here _ g.nonempty)⟩

private structure Safe (g : Goal α) (s : State α) (k : Nat) : Prop where
  retained : Resident g s.watch.persistent
  fresh : s.clock.retry = none → Resident g s.watch.active
  last : k = 0 → Resident g s.watch.active
  grant : g.cost ≤ s.clock.quantum * 2^k
  restart : ∀ next, s.clock.retry = some next → 0 < k → g.cost ≤ next * 2^(k-1)


private theorem Safe.reject (safe : Safe g s k) (ok : Legal g s (.terminal bonus m e))
    (miss : ¬e.answer.any g.accepts) : Safe g (finish s m e bonus) k := by
  have skip : ¬ touches g e := by
    intro yes
    apply miss
    simp [ok.2.2 yes,g.wanted]
  exact ⟨safe.retained.outside ok.1.size skip,
    fun h => (safe.fresh h).outside ok.1.size skip,
    fun h => (safe.last h).outside ok.1.size skip,safe.grant,safe.restart⟩

private theorem Safe.pause (safe : Safe g s k) (funded : g.cost ≤ s.budget)
    (ok : Legal g s (.park bonus m e grant)) : Safe g (park g s m e grant bonus) k := by
  obtain ⟨probe,large,expired⟩ := ok
  refine ⟨safe.retained,by simp [park],?_,safe.grant,?_⟩
  · intro eq
    change Resident g (activeAfter s e bonus)
    unfold activeAfter
    split
    · exact safe.last eq
    apply (safe.last eq).outside probe.size
    intro touched
    have short := Retry.timed funded (expired touched)
    have := safe.grant
    rw [eq,Nat.pow_zero,Nat.mul_one] at this
    omega
  · intro next saved pos
    cases saved
    have rise : g.cost ≤ min g.host (2*grant) * 2^(k-1) := by
      rcases Nat.le_total g.host (2*grant) with cap|room
      · rw [Nat.min_eq_left cap]
        exact Nat.le_trans g.room (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      rw [Nat.min_eq_right room,Nat.mul_assoc,Nat.mul_left_comm,← Nat.pow_succ',
        Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
      exact Nat.le_trans safe.grant (Nat.mul_le_mul_right _ large)
    exact Nat.le_trans rise (Nat.mul_le_mul_right _ (Nat.le_max_right ..))

private theorem Safe.more (safe : Safe g s k) :
    0 < k * 2^g.depth + remaining g.depth s.watch.active := by
  cases k with
  | zero => simpa using (safe.last rfl).positive
  | succ k => exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)) _

private theorem Safe.retry (safe : Safe g s k) (empty : s.watch.active = []) {next : Nat}
    (saved : s.clock.retry = some next) :
    0 < k ∧ Safe g (Witness.restart s next) (k-1) := by
  have pos : 0 < k := by
    have := safe.more
    simp [empty,remaining,visits] at this
    cases k <;> simp_all
  exact ⟨pos,safe.retained,fun _ => safe.retained,fun _ => safe.retained,
    safe.restart next saved pos,by simp [Witness.restart,Retry.restart]⟩

private def left (g : Goal α) (s : State α) (k : Nat) :=
  2*(k * 2^g.depth + remaining g.depth s.watch.active) + s.credit.toNat

private theorem enough (safe : Safe g s k) (paid : left g s k * g.perProbe ≤ s.budget) :
    g.perProbe ≤ s.budget :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by unfold left; have := safe.more; omega)) paid

private theorem monotone (d : Nat) (ks : Leaves) (e : Observation α) :
    remaining d (debit ks e) ≤ remaining d ks := by
  apply List.countP_mono_left
  intro j _ hit
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hit) (removed_le ..))

private theorem spend {s' : State α} (p : Probe g s m e bonus)
    (debit : s'.budget = s.budget - Retry.charge s.budget m)
    (active : s'.watch.active = FrontierCut.debit s.watch.active e ∨ s'.watch.active = activeAfter s e bonus)
    (credit : s'.credit = !bonus)
    (used : n + left g s k ≤ g.limit) (paid : left g s k * g.perProbe ≤ s.budget) :
    n+1 + left g s' k ≤ g.limit ∧ left g s' k * g.perProbe ≤ s'.budget := by
  have drop : left g s' k + 1 ≤ left g s k := by
    unfold left
    rw [credit]
    have live := p.live
    cases bonus with
    | true =>
      have decrease : remaining g.depth s'.watch.active ≤ remaining g.depth s.watch.active := by
        rcases active with h|h
        · rw [h]; apply monotone
        simp [h,activeAfter]
      simp [show s.credit = true from live]; omega
    | false =>
      have := decreases p.size live
      simp [activeAfter] at active
      simp [active]; omega
  have cost := Nat.mul_le_mul_right g.perProbe drop
  rw [Nat.succ_mul] at cost
  have := p.paid.limited
  omega


private theorem initial_live (g : Goal α) : Resident g [[]] := by
  intro i _
  simp [visits]

private theorem maximum (d : Nat) (ks : Leaves) : remaining d ks ≤ 2^d :=
  Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)

private theorem invariant (funded : g.limit*g.perProbe ≤ fuel)
    (run : Run g fuel probe s n r) :
    ∃ k, Safe g s k ∧ k + r = g.rounds ∧ n + left g s k ≤ g.limit ∧
      left g s k * g.perProbe ≤ s.budget := by
  induction run with
  | start =>
    have bound : left g (start g fuel) g.rounds ≤ g.limit := by
      rw [left,Goal.limit,Nat.succ_mul g.rounds]
      have := maximum g.depth (start g fuel).watch.active
      rw [show (start g fuel).credit = false from rfl]; simp; omega
    exact ⟨g.rounds,⟨initial_live g,fun _ => initial_live g,fun _ => initial_live g,
      g.growth,by simp [start,Retry.initial]⟩,rfl,by simpa using bound,
      Nat.le_trans (Nat.mul_le_mul_right _ bound) funded⟩
  | reject _ _ ok miss ih =>
    obtain ⟨k,safe,round,used,paid⟩ := ih
    exact ⟨k,safe.reject ok miss,round,spend ok.1 rfl (.inl rfl) rfl used paid⟩
  | pause _ _ ok ih =>
    obtain ⟨k,safe,round,used,paid⟩ := ih
    exact ⟨k,safe.pause (Nat.le_trans g.cap (enough safe paid)) ok,round,
      spend ok.1 rfl (.inr rfl) rfl used paid⟩
  | @retry s n r next _ empty saved ih =>
    obtain ⟨k,safe,round,used,paid⟩ := ih
    obtain ⟨pos,again⟩ := safe.retry empty saved
    have le : left g (restart s next) (k-1) ≤ left g s k := by
      have bound := maximum g.depth (restart s next).watch.active
      have shift := Nat.succ_mul (k-1) (2^g.depth)
      rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pos] at shift
      unfold left
      rw [show (restart s next).credit = false from rfl]
      simp; omega
    exact ⟨k-1,again,by omega,by omega,Nat.le_trans (Nat.mul_le_mul_right _ le) paid⟩

-- No prefix before success can exhaust the witness, the allotted
-- probes or the retry count. A completely parked round can restart.
theorem progress (funded : g.limit*g.perProbe ≤ fuel)
    (run : Run g fuel probe s n r) :
    Resident g s.watch.persistent ∧ n < g.limit ∧ r ≤ g.rounds ∧
    g.perProbe ≤ s.budget ∧
    (s.watch.active = [] → ∃ next, s.clock.retry = some next) ∧
    (r = g.rounds → Resident g s.watch.active) := by
  obtain ⟨k,safe,round,used,paid⟩ := invariant funded run
  have pos : 0 < left g s k := by unfold left; have := safe.more; omega
  refine ⟨safe.retained,by omega,by omega,enough safe paid,?_,fun _ => safe.last (by omega)⟩
  intro empty
  cases saved : s.clock.retry with
  | none =>
    have := (safe.fresh saved).positive
    simp [empty,remaining,visits] at this
  | some next => exact ⟨_,rfl⟩

-- The contract asks for one finite watchdog reply whenever the
-- active round has a live key and there is room for a full attempt.
-- In particular it excludes an unmetered divergent deterministic
-- prefix, a host cutoff, or an unsupported fanout.
def Responsive (g : Goal α) (fuel : Nat) (probe : State α → Reply α) :=
  ∀ s n r, Run g fuel probe s n r → s.watch.active ≠ [] →
    g.perProbe ≤ s.budget → Legal g s (probe s)

theorem eventual (funded : g.limit*g.perProbe ≤ fuel) (responds : Responsive g fuel probe) :
    ∃ s n r bonus m e a, Run g fuel probe s n r ∧ n+1 ≤ g.limit ∧ r ≤ g.rounds ∧
      probe s = .terminal bonus m e ∧ e.answer = some a ∧ g.checked a ∧ g.accepts a := by
  suffices go : ∀ j s n r, Run g fuel probe s n r → g.limit + g.rounds ≤ n + r + j →
      ∃ s n r bonus m e a, Run g fuel probe s n r ∧ n+1 ≤ g.limit ∧ r ≤ g.rounds ∧
        probe s = .terminal bonus m e ∧ e.answer = some a ∧ g.checked a ∧ g.accepts a from
    go (g.limit+g.rounds) _ _ _ .start (by omega)
  intro j
  induction j with
  | zero =>
    intro s n r run bound
    obtain ⟨_,_,_,_⟩ := progress funded run
    omega
  | succ j ih =>
    intro s n r run bound
    obtain ⟨_,lt,le,paid,again,_⟩ := progress funded run
    by_cases empty : s.watch.active = []
    · obtain ⟨next,saved⟩ := again empty
      exact ih _ _ _ (.retry run empty saved) (by omega)
    have reply := responds s n r run empty paid
    cases out : probe s with
    | cutoff => rw [out] at reply; contradiction
    | park bonus m e grant =>
      rw [out] at reply
      exact ih _ _ _ (.pause run out reply) (by omega)
    | terminal bonus m e =>
      rw [out] at reply
      by_cases yes : e.answer.any g.accepts
      · cases hit : e.answer with
        | none => rw [hit] at yes; contradiction
        | some a =>
          rw [hit] at yes
          exact ⟨s,n,r,bonus,m,e,a,run,lt,le,out,hit,reply.2.1 _ hit,yes⟩
      exact ih _ _ _ (.reject run out reply yes) (by omega)


-- Actual decoder evidence supplies the hit premise; a probe need not
-- guess a new grid cell or prove that its interval was wholly live.
theorem Probe.forced {key : Window.Bits} {past : List Request} {c : Cursor}
    (paid : Paid s.budget g.perProbe m) (keyHeld : key ∈ s.watch.active)
    (read : replay key past = some c) (fits : key.length ≤ g.depth)
    (precision : c.window.depth ≤ g.depth) (label : Option α) :
    Probe g s m (c.receipt label).observation := by
  obtain ⟨size,hit⟩ := Traversal.replay_live keyHeld List.prefix_rfl read fits precision label
  exact ⟨paid,size,hit⟩

theorem Probe.ordinary {key : Window.Bits} {past : List Request} {c : Cursor}
    (paid : Paid s.budget g.perProbe m) (keyHeld : key ∈ s.watch.active)
    (read : replay key past = some c) (h : Preference.Hint) (hs : List Preference.Hint)
    (pending : (Preference.unfinished c h.arity).choice = none) (label : Option α) :
    let w := (Preference.unfinished c h.arity).known
    let last := (Preference.follow w (h::hs)).2
    last.depth ≤ g.depth → Probe g s m (last.observe (Preference.written w key (h::hs)) label) := by
  intro w last depth
  have stored := (Preference.recorded read h hs pending).1
  have cover := Preference.completion read h hs pending
  obtain ⟨size,hit⟩ := Traversal.preferred_live keyHeld stored cover depth label
  exact ⟨paid,size,hit⟩


-- In first-only mode every checked success stops the walk, possibly
-- before the witness region is even inspected.
theorem first_answer (funded : g.limit*g.perProbe ≤ fuel) (responds : Responsive g fuel probe)
    (all : ∀ a, g.checked a → g.accepts a) :
    ∃ s n r bonus m e a, Run g fuel probe s n r ∧ n+1 ≤ g.limit ∧ r ≤ g.rounds ∧
      probe s = .terminal bonus m e ∧ e.answer = some a ∧ g.checked a ∧
      ∀ prior ∈ s.done, prior.answer = none := by
  have clean {s n r} (run : Run g fuel probe s n r) : ∀ prior ∈ s.done, prior.answer = none := by
    induction run with
    | start => simp [start,Retry.initial]
    | @reject s n r bonus m e prior reply ok no ih =>
      simp only [finish,Retry.finish,List.forall_mem_append,List.forall_mem_singleton]
      refine ⟨ih,?_⟩
      cases hit : e.answer with
      | none => rfl
      | some a =>
        rw [hit] at no
        exact False.elim (no (all a (ok.2.1 _ hit)))
    | pause _ _ _ ih | retry _ _ _ ih => exact ih
  obtain ⟨v,count,restarts,bonus,m,e,a,run,l,r,out,hit,valid,_⟩ := eventual funded responds
  exact ⟨v,count,restarts,bonus,m,e,a,run,l,r,out,hit,valid,clean run⟩

-- A request for one particular checked value requires a selector
-- distinguishing that value. Shared printed text alone need not do so.
theorem targeted (funded : g.limit*g.perProbe ≤ fuel) (responds : Responsive g fuel probe)
    (unique : ∀ a, g.checked a → g.accepts a → a = g.value) :
    ∃ s n r bonus m e, Run g fuel probe s n r ∧ n+1 ≤ g.limit ∧ r ≤ g.rounds ∧
      probe s = .terminal bonus m e ∧ e.answer = some g.value := by
  obtain ⟨v,count,restarts,bonus,m,e,a,run,l,r,out,hit,valid,want⟩ := eventual funded responds
  exact ⟨v,count,restarts,bonus,m,e,run,l,r,out,hit.trans (congrArg some (unique _ valid want))⟩

#print axioms decreases
#print axioms Goal.nonempty
#print axioms progress
#print axioms eventual
#print axioms Probe.forced
#print axioms Probe.ordinary
#print axioms first_answer
#print axioms targeted
end No.RangeBound.Witness
