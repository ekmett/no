import RevisionStaging
import RevisionGenerated

/- Read the ordered observer against the last available proposal.
   This includes the proposal discarded by a rejection. -/
namespace No.TapeRevision
open Record

-- Return the proposal just before rejection. An early token failure
-- has no gate events. A gate failure discards the candidate, so the
-- observer inspects the successful prefix just before this gate.
def lastProposal (m : Memory) (p : Plan) (text : String) (initial : Overlay) (r : Trace) :=
  match r.output with
  | some published => published
  | none =>
    if r.events.size = 0 then initial else
      (m.gatePrefix p text (r.events.size-1)).output.getD initial

variable {p : Plan} {text source : String} {h : Snapshot} {m : Memory}
  {a b : Overlay} {num delayed extra : List (Nat × Nat)}

theorem StageOrder.extend (old : StageOrder m a num delayed) (safe : BoundedPrefix p m a)
    (ordered : extra.map Prod.snd = List.range' a.index.entries.size extra.length)
    (size : b.index.entries.size = a.index.entries.size + extra.length)
    (queued : b.deferred = a.deferred)
    (kept : ∀ i, a.index.slot i ≠ 65535 → b.index.slot i = a.index.slot i)
    (later : ∀ e ∈ extra, b.index.slot e.1 = e.2) :
    StageOrder m b (num ++ extra) delayed := by
  refine ⟨?_,?_,by rw [queued,old.queue]⟩
  · rw [List.map_append,old.slots,ordered,size,List.range_eq_range',List.range_eq_range']
    simpa using List.range'_append (s:=0) (m:=a.index.entries.size) (n:=extra.length) (step:=1)
  intro e hit
  rcases List.mem_append.mp hit with left|right
  · have entry := old.labels e left
    have size := safe.capacity
    have max := safe.prior.declared
    have inside : e.2 < a.index.entries.size :=
      List.mem_range.mp (old.slots ▸ List.mem_map_of_mem left)
    exact (kept e.1 (by omega)).trans entry
  · exact later _ right

theorem Retained.chronology (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (text : String) :
    let input := (m.intake p text).state
    let trial := m.attempt p text
    let supplied := (observed m p text).state.events.reverse
    let numbers := supplied.filterMap Stage.numeric ++ generatedSlots trial.events
    let queue := supplied.filterMap Stage.delayed
    let last := lastProposal m p text input trial
    BoundedPrefix p m last ∧ StageOrder m last numbers queue ∧
      supplied.map Stage.id = suppliedChanges (m.read (p.width/16)) (m.recorded p text).state ∧
      (numbers.map Prod.fst ++ queue.map Prod.fst).Nodup ∧ (queue.map Prod.snd).Nodup := by
  intro input trial supplied numbers queue last
  obtain ⟨_,_,_,_,count,_⟩ := TextRecord.decoded_layout plan
  have safe := saved.intake_bounds count (layout_of_plan plan).bound text
  obtain ⟨ordered,ids⟩ := saved.supplied_order plan text
  suffices reached : BoundedPrefix p m last ∧ StageOrder m last numbers queue from
    ⟨reached.1,reached.2,ids,reached.2.unique reached.1,reached.2.destinations reached.1 saved⟩
  by_cases stopped : trial.output = none ∧ trial.events.size = 0
  · have empty := Array.eq_empty_of_size_eq_zero stopped.2
    have initial : last = input := by simp [last,lastProposal,stopped.1,empty]
    simp only [initial,numbers,empty,generatedSlots,Array.toList_empty,List.filterMap_nil,List.append_nil]
    exact ⟨safe,ordered⟩
  have admitted : (m.intake p text).reason = .complete := by
    apply Classical.byContradiction
    intro refused
    obtain ⟨empty,rejected,_⟩ := Memory.intake_rejected refused (fun _ _ => false)
    exact stopped ⟨rejected,by simp [trial,empty]⟩
  have begin_ : (m.gatePrefix p text 0).output = some input := by
    rw [begin_walk,Intake.accepted,if_pos admitted]
  have done {k} {s} (ok : (m.gatePrefix p text k).output = some s)
      (extra : generatedSlots trial.events = generatedSlots (m.gatePrefix p text k).events)
      (end_ : last = s) : BoundedPrefix p m last ∧ StageOrder m last numbers queue := by
    obtain ⟨slots,size,waits,kept,assigned⟩ := saved.generated plan begin_ ok
    unfold numbers
    rw [extra,end_]
    exact ⟨saved.gate_bounds plan ok,ordered.extend safe slots size waits kept assigned⟩
  cases outcome : trial.output with
  | some s =>
    exact done (k:=p.gates.length) (s:=s) (by rw [gate_end];exact outcome)
      (by rw [gate_end]) (by simp [last,lastProposal,outcome])
  | none =>
    have live : 0 < trial.events.size := Nat.pos_of_ne_zero (fun z => stopped ⟨outcome,z⟩)
    obtain ⟨j,s,e,_,ok,_,len,_,failure,steps⟩ := saved.gate_failure plan live outcome
    apply done ok
    · unfold trial
      rw [steps]
      rcases failure with rfl|rfl <;> simp [generatedSlots,generatedSlot]
    · have n : trial.events.size - 1 = j := by
        unfold trial
        rw [steps,Array.size_push,len];omega
      unfold last lastProposal
      simp [outcome,Nat.ne_of_gt live,n,ok]
#print axioms Retained.chronology
end No.TapeRevision
