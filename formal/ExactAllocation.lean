import ExactPeak
import FreeList
import PlanSchedule

/- Replay's allocator in proof/src/tape/boundary.rs. A declaration visit
   is an observation just like a gate read. In the interleaved schedule a
   wire retires at whichever observation comes last. Reserve a destination
   before returning any of the operands to the LIFO free list. -/
namespace No.ExactAllocation
open ExactSweep SlotPeak
open SlotSweep (Colors)

open AffineTape Boundary

def allocate (p : Record.Plan) : Colors :=
  FreeList.allocate Event.writes Event.reads p.slots.length (events p)

abbrev closing := FreeList.closing Event.reads
abbrev demand := FreeList.demand Event.writes Event.reads

private abbrev live := FreeList.live Event.reads
private abbrev Spans := FreeList.Spans Event.writes Event.reads

private theorem generated (p : Record.Plan) :
    (events p).flatMap Event.writes = (definitions .opening p).map Def.z := by
  rw [writes_eq,(traversal p).1]

private theorem onceOnly (p : Record.Plan) : ((events p).flatMap Event.writes).Nodup := by
  rw [generated]
  exact (ordered .opening p).nodup

private theorem allocated (p : Record.Plan) :
    let c := allocate p
    c.slots.size = p.slots.length ∧ c.peak ≤ p.slots.length ∧
    (∀ i, if i ∈ (definitions .opening p).map Def.z then c.slot i < c.peak else c.slot i = c.peak) ∧
    Spans [] (events p) c.slot c.peak ∧ c.peak = demand [] (events p) := by
  have room : ∀ i ∈ (events p).flatMap Event.writes, i < p.slots.length := by
    intro i hi
    rw [generated] at hi
    exact (List.getElem?_eq_some_iff.mp (private_slot .opening p i hi)).choose
  have touch : ∀ e ∈ events p, ∀ i ∈ e.writes, i ∈ e.reads := by
    intro e _
    cases e with
    | emit | test => simp [Event.writes,Event.definition]
    | define d =>
      cases op : d.op <;> simp [Event.reads,Event.writes,Event.definition,Def.gate,op,Gate.reads]
  rw [← generated]
  exact FreeList.allocated _ _ _ _ (onceOnly p) room touch

theorem peak (p : Record.Plan) : (allocate p).peak = demand [] (events p) :=
  (allocated p).2.2.2.2

theorem minimum_for (p : Record.Plan) {d} (alt : ExactSweep.validate p d = true) :
    (allocate p).peak ≤ d.peak := by
  rw [peak]
  exact FreeList.lower (ExactPeak.fits alt) (onceOnly p)

private theorem observed {e : Event} {i} (hi : i ∈ e.inputs) : i ∈ e.reads := by
  cases e with
  | emit | test => exact hi
  | define d =>
    cases op : d.op <;> simp [Event.inputs,Event.reads,Def.gate,op,Gate.reads] at hi ⊢ <;> grind

private theorem mem_live {i prior es} :
    i ∈ live prior es ↔ i ∈ prior ∧ i ∈ es.flatMap Event.reads := by
  simp [live,FreeList.live]

private def Holds (c : Colors) (o : SlotSweep.Owners) (prior : List Nat) (es : List Event) :=
  ∀ i ∈ live prior es, o[c.slot i]? = some (some i)

-- After a write, only the newly defined wire can have acquired its
-- address. This argument also covers test-only and publication events.
private theorem claimable {p c before e es o}
    (order : events p = before ++ e :: es)
    (role : ∀ i, if i ∈ (definitions .opening p).map Def.z then
      Colors.slot c i < c.peak else c.slot i = c.peak)
    (size : Array.size o = c.peak)
    (current : Holds c o (before.flatMap Event.writes) (e::es))
    (fits : Fits c.slot c.peak
      (fun i => i ∈ live (before.flatMap Event.writes ++ e.writes) (e::es))) :
    ∃ next, claim c o e = some next ∧ next.size = c.peak ∧
      Holds c next (before.flatMap Event.writes ++ e.writes) es := by
  let prior := before.flatMap Event.writes
  have need (i) (hi : i ∈ e.inputs) :
      c.slot i = c.peak ∨ i ∈ live prior (e::es) := by
    have tag := role i
    split at tag
    · rename_i hidden
      exact .inr (mem_live.mpr ⟨scheduled_inputs p before e es order i hi hidden,
        List.mem_append_left _ (observed hi)⟩)
    · exact .inl tag
  have good (i) (hi : i ∈ e.inputs) : ready c o i = true := by
    rcases need i hi with durable|used
    · simp [ready,durable]
    · simp [ready,current i used]
  have keep : Holds c o prior es := by
    intro i hi
    obtain ⟨earlier,later⟩ := mem_live.mp hi
    exact current i (mem_live.mpr ⟨earlier,List.mem_append_right _ later⟩)
  cases e with
  | test g =>
    have valid := List.all_eq_true.mpr good
    refine ⟨o,?_,size,?_⟩
    · simpa [claim,Event.inputs] using valid
    · simpa [Event.writes,Event.definition] using keep
  | emit i =>
    have valid := good i (by simp [Event.inputs])
    refine ⟨o,by simp [claim,valid],size,?_⟩
    simpa [Event.writes,Event.definition] using keep
  | define d =>
    have unique := onceOnly p
    rw [order,List.flatMap_append,List.flatMap_cons] at unique
    have fresh : d.z ∉ prior := fun h =>
      (List.nodup_append.mp unique).2.2 _ h _ (by simp [Event.writes,Event.definition]) rfl
    have target : d.z ∈ live (prior ++ [d.z]) (.define d::es) := by
      rw [mem_live]
      refine ⟨by simp,List.mem_append_left _ ?_⟩
      cases op : d.op <;> simp [Event.reads,Def.gate,op,Gate.reads]
    have inside : c.slot d.z < o.size := by rw [size]; exact (fits d.z target).1
    have source : [d.x,d.y].all (fun i => ready c o i &&
        (c.slot i == c.peak || c.slot i != c.slot d.z)) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      rw [good i hi,Bool.true_and,Bool.or_eq_true_iff,beq_iff_eq,bne_iff_ne]
      rcases need i hi with fixed|liveNow
      · exact .inl fixed
      · obtain ⟨old,use⟩ := mem_live.mp liveNow
        have active : i ∈ live (prior ++ [d.z]) (.define d::es) :=
          mem_live.mpr ⟨List.mem_append_left _ old,use⟩
        exact .inr fun eq => fresh ((fits i active).2 _ target eq ▸ old)
    refine ⟨store c o d.z (some d.z),by simp only [claim,guard,inside,source,↓reduceIte]; rfl,
      by simp [store,size],?_⟩
    intro i hi
    obtain ⟨old,later⟩ := mem_live.mp hi
    by_cases eq : d.z = i
    · subst i
      simp [store,inside]
    · have earlier : i ∈ prior :=
        (List.mem_append.mp old).resolve_right (by simp [Event.writes,Event.definition,Ne.symm eq])
      have active : i ∈ live (prior ++ [d.z]) (.define d::es) :=
        mem_live.mpr ⟨List.mem_append_left _ earlier,List.mem_append_right _ later⟩
      have diff : c.slot d.z ≠ c.slot i := fun alias => eq ((fits _ target).2 _ active alias)
      rw [store,Array.getElem?_setIfInBounds,if_neg diff]
      exact keep i (mem_live.mpr ⟨earlier,later⟩)

private theorem claims {p c before es o}
    (order : events p = before ++ es)
    (role : ∀ i, if i ∈ (definitions .opening p).map Def.z then
      Colors.slot c i < c.peak else c.slot i = c.peak)
    (size : Array.size o = c.peak)
    (current : Holds c o (before.flatMap Event.writes) es)
    (fits : Spans (before.flatMap Event.writes) es c.slot c.peak) :
    ∃ final, es.foldlM (claim c) o = some final := by
  induction es generalizing before o with
  | nil => exact ⟨o,rfl⟩
  | cons e es ih =>
    obtain ⟨here,rest⟩ := FreeList.spans_cons.mp fits
    obtain ⟨next,act,room,liveNow⟩ := claimable order role size current here
    have step : events p = (before++[e]) ++ es := by simpa using order
    obtain ⟨final,done⟩ := ih step room (by simpa using liveNow) (by simpa using rest)
    exact ⟨final,by simp [List.foldlM_cons,act,done]⟩

theorem checked_scope {p : Record.Plan}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    ExactSweep.validate p (allocate p) = true := by
  obtain ⟨size,bound,role,fit,_⟩ := allocated p
  let c := allocate p
  have start : Holds c (Array.replicate c.peak none) [] (events p) := by simp [Holds,live,FreeList.live]
  have ok := claims (before:=[]) (es:=events p) (p:=p) rfl role (by simp [c]) start fit
  simp only [ExactSweep.validate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨bound,size⟩,?_⟩,scope⟩,Option.isSome_iff_exists.mpr ok⟩
  intro i _
  have tag := role i
  simpa [blocked,-List.mem_map] using tag

theorem checked {source p} (parsed : TextRecord.decodePlan source = some p) :
    ExactSweep.validate p (allocate p) = true :=
  checked_scope (TextRecord.decoded_scope parsed)

theorem minimum {source p} (parsed : TextRecord.decodePlan source = some p) :
    ExactSweep.validate p (allocate p) = true ∧
      ∀ d, ExactSweep.validate p d = true → (allocate p).peak ≤ d.peak :=
  ⟨checked parsed,fun _ => minimum_for p⟩

abbrev lastRead := FreeList.lastRead Gate.reads

private theorem remaining (es : List Event) (i) :
    i ∈ es.flatMap Event.reads ↔
    i ∈ (es.filterMap Event.gate).flatMap Gate.reads ∨ i ∈ es.filterMap Event.output := by
  induction es with
  | nil => simp
  | cons e es ih =>
    cases e <;> simp only [List.flatMap_cons,List.mem_append,ih,List.filterMap_cons,
      Event.reads,Event.gate,Event.output,List.mem_cons,List.not_mem_nil] <;> grind

private theorem cursor {p : Record.Plan} {before after} (order : events p = before ++ after)
    {i : Nat} (inside : i < p.slots.length) :
    i ∉ after.filterMap Event.output ↔ i < (before.filterMap Event.output).length := by
  have all := (traversal p).2.2
  rw [order,List.filterMap_append] at all
  have drop := congrArg (List.drop (before.filterMap Event.output).length) all
  rw [List.drop_left,List.range_eq_range',List.drop_range'] at drop
  rw [drop,List.mem_range']
  simp only [Nat.one_mul,Nat.mul_one,Nat.zero_add]
  constructor
  · intro h
    apply Classical.byContradiction
    intro outside
    exact h ⟨i-(before.filterMap Event.output).length,by omega,by omega⟩
  · rintro h ⟨j,_,eq⟩
    omega

-- The gate loop visits each first occurrence in read order. An
-- already emitted word returns to the pool only at its final gate.
theorem gate_release {source p before e after g}
    (parsed : TextRecord.decodePlan source = some p)
    (order : events p = before ++ e :: after) (gate : e.gate = some g) :
    closing e after = g.reads.eraseDups.filter (fun i =>
      decide (i < (before.filterMap Event.output).length) &&
      lastRead p.gates i == some (before.filterMap Event.gate).length) := by
  have reads : e.reads = g.reads := by
    cases e <;> simp [Event.gate,Event.reads] at gate ⊢ <;> rw [← gate]
  have noEmit : e.output = none := by cases e <;> simp_all [Event.gate,Event.output]
  have gs := gate_order p
  rw [order,List.filterMap_append,List.filterMap_cons,gate] at gs
  change before.filterMap Event.gate ++ g :: after.filterMap Event.gate = p.gates at gs
  have mem : g ∈ p.gates := by rw [← gs]; simp
  rw [closing,FreeList.closing,reads]
  apply List.filter_congr
  intro i hi
  have here := (FreeList.once _).2 i |>.mp hi
  have done := cursor (before:=before++[e]) (after:=after) (p:=p)
    (by simpa using order) (TextRecord.decoded_scope parsed g mem i here)
  simp only [List.filterMap_append,List.filterMap_cons,noEmit,List.filterMap_nil,List.append_nil] at done
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  rw [← Bool.not_eq_true,List.contains_iff,remaining,not_or,done,← gs,lastRead,FreeList.last_here Gate.reads here]
  exact and_comm

-- Newly unblocked publications retire in declaration order. Every gate
-- still waiting to execute has index at least the current gate count.
theorem emit_release {p before i after}
    (order : events p = before ++ .emit i :: after) :
    closing (.emit i) after =
      if ∀ j, lastRead p.gates i = some j → j < (before.filterMap Event.gate).length
      then [i] else [] := by
  have gs := gate_order p
  rw [order,List.filterMap_append,List.filterMap_cons] at gs
  change before.filterMap Event.gate ++ after.filterMap Event.gate = p.gates at gs
  have all := (traversal p).2.2
  rw [order,List.filterMap_append,List.filterMap_cons] at all
  have once : (before.filterMap Event.output ++ i :: after.filterMap Event.output).Nodup :=
    all.symm ▸ List.nodup_range
  have done := (List.nodup_cons.mp (List.nodup_append.mp once).2.1).1
  have eq : (!(after.flatMap Event.reads).contains i) = true ↔
      ∀ j, lastRead p.gates i = some j → j < (before.filterMap Event.gate).length := by
    rw [← gs,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff,remaining,not_or,lastRead,FreeList.last_earlier]
    exact and_iff_left done
  simp only [closing,FreeList.closing,Event.reads,List.eraseDups_cons,List.filter_nil,List.eraseDups_nil,
    List.filter_cons,eq]

-- A generated declaration cannot already occur in the processed
-- prefix, even as a comparison operand or a publication.
private theorem no_early {p before after i} (order : events p = before ++ after)
    (later : i ∈ after.flatMap Event.writes) : i ∉ before.flatMap Event.reads := by
  have unique := onceOnly p
  rw [order,List.flatMap_append] at unique
  have notYet : i ∉ before.flatMap Event.writes :=
    fun h => (List.nodup_append.mp unique).2.2 _ h _ later rfl
  have hidden : i ∈ (definitions .opening p).map Def.z := by
    rw [← generated,order,List.flatMap_append]
    exact List.mem_append_right _ later
  intro hit
  obtain ⟨e,mem,read⟩ := List.mem_flatMap.mp hit
  have input : i ∈ e.inputs ∨ i ∈ e.writes := by
    cases e with
    | emit | test => exact .inl read
    | define d =>
      cases op : d.op <;>
        simp [Event.reads,Def.gate,op,Gate.reads,Event.writes,Event.definition,Event.inputs] at read ⊢ <;>
        grind
  rcases input with pre|write
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
    have old := scheduled_inputs p a e (b++after) (by simpa using order) i pre hidden
    exact notYet (by rw [List.flatMap_append]; exact List.mem_append_left _ old)
  · exact notYet (List.mem_flatMap.mpr ⟨_,mem,write⟩)

-- The first use of a generated wire is its definition. In particular
-- the first arithmetic use recorded by Rust is this same gate.
theorem first_contact {p before d after}
    (order : events p = before ++ .define d :: after) :
    p.gates.findIdx (fun g => g.reads.contains d.z) = (before.filterMap Event.gate).length := by
  have later : d.z ∈ (Event.define d :: after).flatMap Event.writes :=
    List.mem_append_left _ (by simp [Event.writes,Event.definition])
  have first : (before.filterMap Event.gate).findIdx (fun g => g.reads.contains d.z) =
      (before.filterMap Event.gate).length := by
    apply List.findIdx_eq_length.mpr
    intro g hit
    apply Bool.eq_false_iff.mpr
    intro read
    exact no_early order later ((remaining before _).mpr
      (.inl (List.mem_flatMap.mpr ⟨g,hit,List.contains_iff.mp read⟩)))
  have touch : d.gate.reads.contains d.z := by
    cases op : d.op <;> simp [Def.gate,op,Gate.reads]
  rw [← gate_order,order,List.filterMap_append,List.filterMap_cons]
  simp only [Event.gate,List.findIdx_append,first,List.findIdx_cons,touch]
  simp

-- The immutable first-use and last-use entries and the mutable peak
-- all fit below the reserved u16 sentinel on a decoded plan.
theorem representable {source p} (parsed : TextRecord.decodePlan source = some p) :
    p.gates.length < 65535 ∧ p.slots.length < 65535 ∧ (allocate p).peak ≤ 4096 ∧
      ∀ i, (allocate p).slot i ≤ (allocate p).peak := by
  obtain ⟨_,_,_,_,wires,gates⟩ := TextRecord.decoded_layout parsed
  obtain ⟨_,bound,role,_⟩ := allocated p
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i
  have := role i
  split at this <;> omega

-- A final operand read (or any outstanding later observation) conflicts
-- with a fresh write at the same gate under every checked assignment.
theorem contact {p c before d after i} (safe : ExactSweep.validate p c = true)
    (order : events p = before ++ .define d :: after)
    (old : i ∈ before.flatMap Event.writes)
    (used : i ∈ (Event.define d :: after).flatMap Event.reads) :
    c.slot i ≠ c.slot d.z := by
  have uniq := onceOnly p
  rw [order,List.flatMap_append] at uniq
  have new : d.z ∈ (Event.define d :: after).flatMap Event.writes :=
    List.mem_append_left _ (by simp [Event.writes,Event.definition])
  have ne := (List.nodup_append.mp uniq).2.2 i old d.z new
  have fit := ExactPeak.fits safe before.length
  rw [order] at fit
  have here (j) (start : j ∈ before.flatMap Event.writes ++ (Event.define d).writes)
      (later : j ∈ (Event.define d :: after).flatMap Event.reads) :
      liveAt Event.writes Event.reads (before ++ Event.define d :: after) before.length [] j := by
    simp only [liveAt,List.append_nil,List.drop_left,List.take_append,
      Nat.add_sub_cancel_left,List.take_succ_cons,List.take_zero,List.flatMap_append]
    rw [List.take_of_length_le (by omega : before.length ≤ before.length+1),List.flatMap_singleton]
    exact ⟨start,later⟩
  have target : d.z ∈ (Event.define d).reads := by
    cases op : d.op <;> simp [Event.reads,Def.gate,op,Gate.reads]
  exact fun eq => ne ((fit i (here i (List.mem_append_left _ old) used)).2 _
    (here d.z (List.mem_append_right _ (by simp [Event.writes,Event.definition]))
      (List.mem_append_left _ target)) eq)

theorem empty (p : Record.Plan) :
    (allocate p).peak = 0 ↔ definitions .opening p = [] := by
  constructor
  · intro size
    cases eq : definitions .opening p with
    | nil => rfl
    | cons d ds =>
      have role := (allocated p).2.2.1 d.z
      simp [eq,size] at role
  · intro none
    rw [peak]
    have zero (es : List Event) (h : es.flatMap Event.writes = []) : demand [] es = 0 := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        rw [List.flatMap_cons,List.append_eq_nil_iff] at h
        simp [demand,FreeList.demand,h.1,ih h.2,FreeList.live]
    exact zero _ (by rw [generated,none]; rfl)

#print axioms contact
#print axioms empty

#print axioms first_contact
#print axioms representable

#print axioms gate_release
#print axioms emit_release
#print axioms peak
#print axioms minimum_for
#print axioms checked_scope
#print axioms checked
#print axioms minimum
end No.ExactAllocation
