import RangeFrontier
import RetrySchedule

/- Feed a completed arithmetic choice to the finite retry schedule.
   The live-cell premise follows from the retained key and the decoder.
   The terminal partition and per-probe work bound remain inputs. -/
namespace No.RangeBound.Traversal
set_option autoImplicit false
open BitTape DyadicExposure Exposure FrontierCut
open Window (Bits)

variable {α : Type} {key input : Bits} {keys : Leaves} {past : List Request}
  {s : Cursor} {d : Nat} {w : Window} {bits : Bits}

-- Also covers a terminal reached before all retained bits were used.
theorem replay_live (retained : key ∈ keys) (pre : key <+: input)
    (read : replay input past = some s)
    (enough : input.length ≤ d) (depth : s.window.depth ≤ d) (answer : Option α) :
    let event := (s.receipt answer).observation
    digits event ≤ d ∧ Retry.live d keys (aligned d event) := by
  let event := (s.receipt answer).observation
  have valid := replayed read
  have shape : digits event ≤ s.window.depth := (valid.range.exact answer).1
  refine ⟨Nat.le_trans shape depth,?_⟩
  let x := input ++ List.replicate (d-input.length) false
  have len : x.length = d := by simp [x]; omega
  have present : 0 < visits x keys :=
    List.countP_pos_iff.mpr ⟨key,retained,List.isPrefixOf_iff_prefix.mpr
      (pre.trans (List.prefix_append ..))⟩
  refine List.any_eq_true.mpr ⟨number x,mem_cells.mpr ?_,decide_eq_true (by
    rw [← len,(canonical x).2]; exact present)⟩
  have lo := valid.range.bounds.1
  have hi := valid.range.bounds.2.2.1
  have exactBounds : aligned s.window.depth event =
      ⟨s.window.origin s.used+s.window.low,s.window.origin s.used+s.window.high,answer⟩ :=
    (valid.range.exact answer).2
  obtain ⟨left,right⟩ := Nat.max_le.mp shape
  have liftL := at_more left (d-s.window.depth)
  have liftR := at_more right (d-s.window.depth)
  rw [Nat.add_sub_of_le depth] at liftL liftR
  have lower : units s.window.depth event.low ≤ number s.used * 2^(s.window.depth-s.used.length) := by
    rw [← valid.range.lower]
    have h := congrArg Path.lo exactBounds
    change units s.window.depth event.low = s.window.origin s.used+s.window.low at h
    omega
  have upper : (number s.used+1) * 2^(s.window.depth-s.used.length) ≤
      units s.window.depth event.high := by
    rw [← valid.range.upper]
    have h := congrArg Path.hi exactBounds
    change units s.window.depth event.high = s.window.origin s.used+s.window.high at h
    omega
  have l := Nat.mul_le_mul_right (2^(d-s.window.depth)) lower
  have r := Nat.mul_le_mul_right (2^(d-s.window.depth)) upper
  have sub : s.used <+: x := List.IsPrefix.trans ⟨s.rest,valid.same.symm⟩ (List.prefix_append ..)
  obtain ⟨tail,eq⟩ := sub
  have size : x.length = s.used.length+tail.length := (congrArg List.length eq.symm).trans List.length_append
  have delta : s.window.depth-s.used.length+(d-s.window.depth) = tail.length := by
    have := valid.range.room
    omega
  rw [← liftL,Nat.mul_assoc (number s.used),← Nat.pow_add,delta] at l
  rw [← liftR,Nat.mul_assoc (number s.used+1),← Nat.pow_add,delta,Nat.add_mul,Nat.one_mul] at r
  change owns (number x) (aligned d event)
  rw [owns,decide_eq_true_eq,← eq,number_append]
  simp only [aligned]
  have := (canonical tail).1
  omega


-- The ordinary buffer may not by itself force the terminal. The
-- covered replay supplies its missing bits and the identical receipt.
theorem preferred_live (retained : key ∈ keys) (stored : Preference.Stored key past w bits)
    (covered : Preference.Covered key past w) (depth : w.depth ≤ d) (answer : Option α) :
    digits (w.observe bits answer) ≤ d ∧ Retry.live d keys (aligned d (w.observe bits answer)) := by
  obtain ⟨x,v,sub,shape,hit,_⟩ := covered.terminal answer
  have enough : v.depth ≤ d := by
    simp only [Window.depth,← shape.2.2.1,← shape.2.2.2]
    exact depth
  have room : x.length ≤ v.depth := (replayed hit).range.room
  have same := stored.display sub hit answer
  simp [receive,hit] at same
  have active := replay_live retained sub hit (Nat.le_trans room enough) enough answer
  dsimp only at active
  rw [same] at active
  exact active

variable {tree : Retry.Tree α} {e : Observation α} {p : Path α}
  {first budget n r rounds : Nat} {state : Retry.State α} {meter : Retry.Meter}

-- Since terminal paths partition the grid, a debit leaves the visit
-- count for every other terminal unchanged, including equal answers.
theorem unchanged (size : digits e ≤ tree.depth)
    (known : aligned tree.depth e ∈ tree.paths) (other : p ∈ tree.paths)
    (different : p ≠ aligned tree.depth e) {i} (cell : i ∈ cells p) (ks : Leaves) :
    visits (encode tree.depth i) (debit ks e) = visits (encode tree.depth i) ks := by
  have ownedBy := mem_cells.mp cell
  have lt : i < 2^tree.depth :=
    Nat.lt_of_lt_of_le (of_decide_eq_true ownedBy).2 (bounds tree.full other).2
  have none : ¬owns i (aligned tree.depth e) := by
    intro inside
    have member := List.mem_filter.mpr ⟨known,inside⟩
    rw [receipt tree.full other ownedBy,List.mem_singleton] at member
    exact different member.symm
  have deep : digits e ≤ (encode tree.depth i).length := by rwa [encode_length]
  obtain ⟨lo,hi⟩ := Nat.max_le.mp deep
  rw [debit,FrontierCut.removed lo hi,owned deep,encode_length,decode lt,if_neg none]

structure Progress (tree : Retry.Tree α) (first budget n r : Nat)
    (state : Retry.State α) (meter : Retry.Meter) (e : Observation α) : Prop where
  trace : Retry.Trace tree first budget (Retry.finish state meter e) (n+1) r
  active : Retry.count tree (debit state.watch.active e) < Retry.count tree state.watch.active
  persistent : Retry.count tree (debit state.watch.persistent e) < Retry.count tree state.watch.persistent
  retained : ∀ q ∈ tree.paths, q ≠ aligned tree.depth e → ∀ i ∈ cells q,
    visits (encode tree.depth i) (debit state.watch.active e) =
      visits (encode tree.depth i) state.watch.active ∧
    visits (encode tree.depth i) (debit state.watch.persistent e) =
      visits (encode tree.depth i) state.watch.persistent

theorem finish (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r)
    (paid : Retry.Paid state.budget tree.cost meter)
    (known : aligned tree.depth e ∈ tree.paths)
    (selected : digits e ≤ tree.depth ∧ Retry.live tree.depth state.watch.active (aligned tree.depth e)) :
    Progress tree first budget n r state meter e := by
  have valid := (Retry.progress funded run).2.2.1
  obtain ⟨size,hit⟩ := selected
  have full : Retry.live tree.depth state.watch.persistent (aligned tree.depth e) := by
    obtain ⟨i,h,yes⟩ := List.any_eq_true.mp hit
    exact List.any_eq_true.mpr ⟨i,h,decide_eq_true
      (Nat.lt_of_lt_of_le (of_decide_eq_true yes) (valid.2 _))⟩
  exact ⟨run.terminal meter e paid size known hit,
    Retry.decreases size known hit (fun _ h => mem_cells.mp h),
    Retry.decreases size known full (fun _ h => mem_cells.mp h),
    fun _ other diff _ cell => ⟨unchanged size known other diff cell _,
      unchanged size known other diff cell _⟩⟩


-- Commit a completed ordinary leaf. The retained key can be shorter
-- than the address required to replay the choices. A failed complete
-- leaf uses answer = none. A parked probe must use Retry.Trace.park.
theorem ordinary (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r)
    (paid : Retry.Paid state.budget tree.cost meter)
    (kept : key ∈ state.watch.active) (start : replay key past = some s)
    (h : Preference.Hint) (hs : List Preference.Hint)
    (wait : (Preference.unfinished s h.arity).choice = none) (answer : Option α) :
    let w := (Preference.unfinished s h.arity).known
    let last := (Preference.follow w (h::hs)).2
    let event := last.observe (Preference.written w key (h::hs)) answer
    last.depth ≤ tree.depth → aligned tree.depth event ∈ tree.paths →
      Progress tree first budget n r state meter event := by
  intro w last event depth known
  obtain ⟨record,_⟩ := Preference.recorded start h hs wait
  have cover := Preference.completion start h hs wait
  exact finish funded run paid known (preferred_live kept record cover depth answer)

theorem forced (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r)
    (paid : Retry.Paid state.budget tree.cost meter)
    (kept : key ∈ state.watch.active) (read : replay key past = some s)
    (enough : key.length ≤ tree.depth) (depth : s.window.depth ≤ tree.depth)
    (answer : Option α)
    (known : aligned tree.depth (s.receipt answer).observation ∈ tree.paths) :
    Progress tree first budget n r state meter (s.receipt answer).observation :=
  finish funded run paid known (replay_live kept List.prefix_rfl read enough depth answer)

-- A park can clear the active round. Every unpaid occurrence remains
-- available in the retry frontier, independent of its answer label.
theorem retry_live (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r) (mem : p ∈ tree.paths) :
    Retry.live tree.depth state.watch.retry.active p ↔ p ∉ Retry.paid tree state := by
  constructor
  · intro live
    obtain ⟨i,h,held⟩ := List.any_eq_true.mp live
    exact (Retry.retained funded run mem i h).mp (of_decide_eq_true held)
  intro fresh
  have cell : p.lo ∈ cells p := mem_cells.mpr (by simp [owns,(bounds tree.full mem).1])
  exact List.any_eq_true.mpr ⟨_,cell,decide_eq_true
    ((Retry.retained funded run mem p.lo cell).mpr fresh)⟩

theorem all_failed (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r) (stop : Retry.Stopped tree state)
    (failed : ∀ e ∈ state.done, e.answer = none) :
    ∀ p ∈ tree.paths, p.answer = none := by
  intro p mem
  have paid := (Retry.saturation funded run stop).2.1.mem_iff.mpr mem
  obtain ⟨e,here,rfl⟩ := List.mem_map.mp paid
  exact failed _ here

-- The same answer can have multiple witnesses at different intervals.
-- Recover separate callback occurrences even when the printed text agrees.
theorem distinct_witnesses (funded : Retry.Enough tree first budget rounds)
    (run : Retry.Trace tree first budget state n r) (stop : Retry.Stopped tree state)
    {q : Path α} (one : p ∈ tree.paths) (two : q ∈ tree.paths) (diff : p ≠ q) :
    ∃ a ∈ state.done, ∃ b ∈ state.done, a ≠ b ∧
      aligned tree.depth a = p ∧ aligned tree.depth b = q := by
  have all := (Retry.saturation funded run stop).2.1
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp (all.mem_iff.mpr one)
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp (all.mem_iff.mpr two)
  exact ⟨a,ha,b,hb,fun ab => diff (ea.symm.trans ((congrArg _ ab).trans eb)),ea,eb⟩

open Preference

-- Two completed leaves print the same text. The first hint chooses
-- the right half, leaving the left key for the second probe.
#guard Id.run do
  let h : Hint := ⟨2,1,by decide,by decide,by decide⟩
  let a := (follow Window.root [h]).2.observe (written Window.root [] [h]) (some "same")
  let next := Watch.initial.finish a
  let [key] := next.active | return false
  let some s := replay key [request 2 0] | return false
  let b := (s.receipt (some "same")).observation
  let last := next.finish b
  return last.persistent.isEmpty && Exposure.closed 33 [DyadicExposure.aligned 33 a,
    DyadicExposure.aligned 33 b]

#print axioms replay_live
#print axioms preferred_live
#print axioms unchanged
#print axioms ordinary
#print axioms forced
#print axioms retry_live
#print axioms all_failed
#print axioms distinct_witnesses
end No.RangeBound.Traversal
