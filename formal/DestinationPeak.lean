import ExactAllocation
import Relabel

/- A gate-only lower bound survives a permutation of reconstructed
   destinations. Emission waits depend on the numbering. The real gate
   reads, including comparisons, still impose closed lifetimes. -/
namespace No.DestinationPeak
open Record Relabel ExactSweep SlotPeak
open SlotSweep (Colors)

def start (p : Plan) :=
  let generated := Std.HashSet.ofList (hidden p)
  fun g : Gate => g.reads.filter generated.contains

def live (p : Plan) (k : Nat) := liveAt (start p) Gate.reads p.gates k []

def unavoidable (p : Plan) (w : Witness) :=
  p.gates[w.gate]?.isSome && cover (start p) Gate.reads p.gates w.gate w.wires

def best (p : Plan) := certify (validate p) (unavoidable p)

private theorem sides (es : List Event) (k : Nat) :
    let n := ExactPeak.locate es k
    (es.filterMap Event.gate).take (k+1) = (es.take (n+1)).filterMap Event.gate ∧
    (es.filterMap Event.gate).drop k = (es.drop n).filterMap Event.gate := by
  induction es generalizing k with
  | nil => simp
  | cons e es ih =>
    cases e <;> cases k <;> simp [ExactPeak.locate,Event.gate,ih]

private theorem accesses {i : Nat} {es : List Event}
    (used : i ∈ (es.filterMap Event.gate).flatMap Gate.reads) :
    i ∈ es.flatMap Event.reads := by
  obtain ⟨g,m,read⟩ := List.mem_flatMap.mp used
  obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp m
  apply List.mem_flatMap.mpr
  refine ⟨e,mem,?_⟩
  cases e <;> simp [Event.gate] at eq <;> rw [← eq] at read <;> exact read

private theorem used {p k i} :
    live p k i ↔ i ∈ hidden p ∧ i ∈ (p.gates.take (k+1)).flatMap Gate.reads ∧
      i ∈ (p.gates.drop k).flatMap Gate.reads := by
  simp [live,liveAt,start,List.mem_flatMap]
  grind

theorem fits {p c} (safe : validate p c = true) (k : Nat) :
    Fits c.slot c.peak (live p k) := by
  let n := ExactPeak.locate (events p) k
  have sub (i) (yes : live p k i) :
      liveAt Event.writes Event.reads (events p) n [] i := by
    obtain ⟨gen,early,late⟩ := used.mp yes
    obtain ⟨a,b⟩ := sides (events p) k
    rw [← gate_order p,a] at early
    rw [← gate_order p,b] at late
    exact ⟨List.mem_append_left _ (produced safe _ gen (accesses early)),accesses late⟩
  intro i hi
  have held := ExactPeak.fits safe n i (sub i hi)
  exact ⟨held.1,fun j hj => held.2 j (sub j hj)⟩

private theorem stays {p q r s} (ok : valid p q r s = true) {i}
    (mem : i ∈ hidden p) : index s (index r i) = i ∧ index r i ∈ hidden q := by
  rw [valid_iff] at ok
  have inDomain := (List.getElem?_eq_some_iff.mp (Boundary.private_slot .opening p i mem)).choose
  obtain ⟨bound,back,_⟩ := ok.2 i inDomain
  refine ⟨back,?_⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨off,eq⟩ := (ok.2 _ bound).2.2 miss
  exact off ((eq.symm.trans back).symm ▸ mem)

private theorem renamed {f : Nat → Nat} {gs : List Gate} {i : Nat}
    (mem : i ∈ gs.flatMap Gate.reads) :
    f i ∈ (gs.map (gate f)).flatMap Gate.reads := by
  obtain ⟨g,m,r⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨gate f g,List.mem_map_of_mem m,by
    rw [Relabel.reads]; exact List.mem_map_of_mem r⟩

theorem transport {p q r s k i} (ok : valid p q r s = true) (here : live p k i) :
    live q k (index r i) := by
  obtain ⟨mem,early,late⟩ := used.mp here
  have mapped := (stays ok mem).2
  rw [valid_iff] at ok
  rw [used,ok.1.2.2.1,← List.map_take,← List.map_drop]
  exact ⟨mapped,renamed early,renamed late⟩

-- Pull colors back along the actual wire map. Aliased occurrences
-- refer to the same wire, and the inverse separates distinct ones.
theorem pull {p q r s slot peak k} (ok : valid p q r s = true)
    (fit : Fits slot peak (live q k)) : Fits (slot ∘ index r) peak (live p k) := by
  intro i hit
  have room := fit _ (transport ok hit)
  refine ⟨room.1,?_⟩
  intro j other eq
  have back := congrArg (index s) (room.2 _ (transport ok other) eq)
  rw [(stays ok (used.mp hit).1).1,(stays ok (used.mp other).1).1] at back
  exact back

theorem lower {p q r s c w} (ok : valid p q r s = true)
    (safe : validate q c = true) (bound : unavoidable p w = true) : w.wires.length ≤ c.peak :=
  lowerAt (Bool.and_eq_true_iff.mp bound).2 (pull ok (fits safe _))

-- The bound compares schedules across declaration orders, retaining
-- the gate order. The competing schedule can use different colors.
theorem least {p c w} (yes : best p c w = true)
    {q r s d} (ok : valid p q r s = true) (safe : validate q d = true) :
    validate p c = true ∧ c.peak ≤ d.peak := by
  obtain ⟨checked,size⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨checked,?_⟩
  cases w with
  | none => simp at size; simp [size]
  | some w =>
    simp only [Bool.and_eq_true,beq_iff_eq] at size
    rw [← size.1]
    exact lower ok safe size.2

-- At every gate all earlier results have already been published.
-- Delayed declarations of constants and supplied words cost no scratch.
def Timely (es : List Event) :=
  ∀ (before : List Event) (e : Event) (after : List Event), es = before ++ e :: after →
    e.gate.isSome → ∀ i ∈ before.flatMap Event.writes, i ∈ before.filterMap Event.output

private theorem past_emissions {ids : List Nat} {es before e after}
    (split : ids.map Event.emit ++ es = before ++ e :: after) (gate : e.gate.isSome) :
    ∃ pre, before = ids.map Event.emit ++ pre ∧ es = pre ++ e :: after := by
  induction ids generalizing before with
  | nil => exact ⟨before,rfl,split⟩
  | cons i ids ih =>
    cases before with
    | nil =>
      have := (List.cons.inj split).1
      subst e
      contradiction
    | cons a before =>
      obtain ⟨rfl,rest⟩ := List.cons.inj split
      obtain ⟨pre,rfl,tail⟩ := ih rest
      exact ⟨pre,rfl,tail⟩

private theorem prepend {es : List Event} (rest : Timely es) (act : Event) (ids : List Nat)
    (ready : ∀ i ∈ act.writes, i ∈ ids) :
    Timely (act :: (ids.map Event.emit ++ es)) := by
  intro before e after split gate i old
  cases before with
  | nil => contradiction
  | cons first before =>
    obtain ⟨rfl,tail⟩ := List.cons.inj split
    obtain ⟨pre,rfl,cut⟩ := past_emissions tail gate
    have none (xs : List Nat) : (xs.map Event.emit).flatMap Event.writes = [] := by
      induction xs <;> simp_all [Event.writes,Event.definition]
    have out (xs : List Nat) : (xs.map Event.emit).filterMap Event.output = xs := by
      induction xs <;> simp_all [Event.output]
    rw [List.flatMap_cons,List.flatMap_append,none,List.nil_append] at old
    have hit : i ∈ (ids.map Event.emit ++ pre).filterMap Event.output := by
      rw [List.filterMap_append,out]
      exact (List.mem_append.mp old).elim (fun h => List.mem_append_left _ (ready i h))
        (fun h => List.mem_append_right _ (rest pre e after cut gate i h))
    rw [List.filterMap_cons]
    split
    · exact hit
    · exact List.mem_cons_of_mem _ hit

private theorem first_free {pending : List Nat} (sorted : pending.Pairwise (· ≤ ·))
    {x : Nat} (mem : x ∈ pending) (f : Nat → Bool) (free : ∀ i ≤ x, f i = true) :
    x ∈ pending.takeWhile f := by
  induction pending with
  | nil => contradiction
  | cons i pending ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp mem with rfl|tail
    · rw [List.takeWhile_cons_of_pos (free _ (Nat.le_refl _))]
      simp
    · rw [List.takeWhile_cons_of_pos (free _ (head _ tail))]
      exact List.mem_cons_of_mem _ (ih rest tail)

open AffineTape (Def)

private def destinations (rows : List (Gate × Option Def)) :=
  (rows.filterMap Prod.snd).map Def.z

private theorem schedule_timely (rows waiting pending acc)
    (sorted : (destinations rows).Pairwise (· < ·))
    (ordered : List.Pairwise (· ≤ ·) pending)
    (blocked : ∀ i, i ∈ waiting ↔ i ∈ destinations rows)
    (queued : ∀ i ∈ destinations rows, i ∈ pending) :
    ∃ es, schedule rows waiting pending acc = acc.toList ++ es ∧ Timely es := by
  induction rows generalizing waiting pending acc with
  | nil =>
    refine ⟨pending.map .emit,rfl,?_⟩
    intro pre e post eq gate
    have here : e ∈ pending.map Event.emit := by rw [eq]; simp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp here
    contradiction
  | cons a rows ih =>
    obtain ⟨g,d⟩ := a
    have step (w : Blocked) (act : Event)
        (inc : (destinations rows).Pairwise (· < ·))
        (set : ∀ i, i ∈ w ↔ i ∈ destinations rows)
        (later : ∀ i ∈ destinations rows, i ∈ pending)
        (ready : ∀ i ∈ act.writes, i ∈ pending.takeWhile (fun j => !(w.contains j))) :
        let free := fun i => !(w.contains i)
        let out := (pending.takeWhile free).map Event.emit
        ∃ es, schedule rows w (pending.dropWhile free) (acc.push act ++ out.toArray) =
          acc.toList ++ es ∧ Timely es := by
      intro free out
      have kept : ∀ i ∈ destinations rows, i ∈ pending.dropWhile free := by
        intro i hit
        have mem := later i hit
        rw [← List.takeWhile_append_dropWhile (l:=pending) (p:=free)] at mem
        refine (List.mem_append.mp mem).resolve_left ?_
        intro early
        have valid := List.all_eq_true.mp (List.all_takeWhile (p:=free)) i early
        simp [free,← Bool.not_eq_true,Std.HashSet.contains_iff_mem,(set i).2 hit] at valid
      obtain ⟨es,eq,onTime⟩ := ih w _ (acc.push act ++ out.toArray) inc
        (ordered.sublist (List.dropWhile_sublist free)) set kept
      refine ⟨_,?_,prepend onTime act _ ready⟩
      rw [eq]
      simp [out,free]
    cases d with
    | none =>
      exact step waiting (.test g) sorted blocked queued (by simp [Event.writes,Event.definition])
    | some d =>
      change (d.z :: destinations rows).Pairwise (· < ·) at sorted
      obtain ⟨earliest,inc⟩ := List.pairwise_cons.mp sorted
      have rest : ∀ i, i ∈ waiting.erase d.z ↔ i ∈ destinations rows := by
        intro i
        rw [Std.HashSet.mem_erase,blocked]
        change _ ∧ i ∈ d.z :: destinations rows ↔ _
        have ne : i ∈ destinations rows → d.z ≠ i :=
          fun h => Nat.ne_of_lt (earliest i h)
        simp [List.mem_cons]
        grind
      apply step _ (.define d) inc rest (fun i h => queued i (List.mem_cons_of_mem _ h))
      intro i hit
      simp [Event.writes,Event.definition] at hit
      subst i
      apply first_free ordered (queued d.z (List.mem_cons_self ..))
      intro i hi
      have miss : i ∉ waiting.erase d.z := fun h =>
        Nat.not_lt_of_ge hi (earliest i ((rest _).mp h))
      rw [Bool.not_eq_true',← Bool.not_eq_true,Std.HashSet.contains_iff_mem]
      exact miss

theorem timely {p : Plan} (sorted : (hidden p).Pairwise (· < ·)) : Timely (events p) := by
  let rows := Boundary.collectGates .opening p.slots.toArray (fun g d => some (g,d)) p.gates ∅
  have ids : destinations rows = hidden p := by
    unfold destinations rows
    rw [Boundary.project_collect]
    rfl
  obtain ⟨es,eq,ok⟩ := schedule_timely rows (blocked p) (List.range p.slots.length) #[]
    (by rwa [ids]) List.pairwise_le_range
    (by intro i; rw [ids]; simp [blocked,hidden])
    (by
      intro i h
      rw [ids] at h
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp (Boundary.private_slot .opening p i h)).choose)
  change events p = es at eq
  rwa [eq]

-- A definition is itself a gate read of the destination.
private theorem born {es : List Event} {i} (write : i ∈ es.flatMap Event.writes) :
    i ∈ (es.filterMap Event.gate).flatMap Gate.reads := by
  obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp write
  cases e with
  | emit | test => contradiction
  | define d =>
    refine List.mem_flatMap.mpr ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,?_⟩
    simp [Event.writes,Event.definition] at hit
    subst i
    cases op : d.op <;> simp [Def.gate,op,Gate.reads]

-- At a birth the only possible publication wait is that of the
-- destination itself, already counted among the gate's operands.
private theorem at_birth {p before d after i} (clean : Timely (events p))
    (order : events p = before ++ .define d :: after)
    (needed : i ∈ FreeList.live Event.reads (before.flatMap Event.writes ++ [d.z])
        (.define d :: after)) :
    live p (before.filterMap Event.gate).length i := by
  obtain ⟨early,late⟩ := List.mem_filter.mp needed
  rw [List.contains_iff,ExactAllocation.remaining] at late
  have issued : i ∈ (before ++ [Event.define d]).flatMap Event.writes := by
    simpa [Event.writes,Event.definition] using early
  have gen : i ∈ hidden p := by
    unfold hidden
    rw [← (traversal p).1,← writes_eq,order]
    rw [show before ++ Event.define d :: after = (before ++ [Event.define d]) ++ after by simp,
      List.flatMap_append]
    exact List.mem_append_left _ issued
  apply used.mpr
  refine ⟨gen,?_⟩
  have gs := gate_order p
  rw [order,List.filterMap_append] at gs
  rw [← gs,List.drop_left,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  constructor
  · simpa [Event.gate] using born issued
  rcases late with later|waiting
  · exact later
  rcases List.mem_append.mp early with earlier|current
  · have done := clean _ _ _ order rfl i earlier
    have unique := (traversal p).2.2
    rw [order,List.filterMap_append] at unique
    have distinct := List.nodup_append.mp (unique.symm ▸ List.nodup_range)
    exact (distinct.2.2 _ done _ waiting rfl).elim
  · obtain rfl := List.mem_singleton.mp current
    cases op : d.op <;> simp [Event.gate,Def.gate,op,Gate.reads]

-- Demand can only grow at a definition. Between definitions the live
-- set loses wires as their last observations pass.
private theorem extend {p slot peak before es} (clean : Timely (events p))
    (fit : ∀ k, Fits slot peak (live p k))
    (order : events p = before ++ es)
    (active : Fits slot peak (fun i => i ∈ FreeList.live Event.reads
      (before.flatMap Event.writes) es)) :
    FreeList.Spans Event.writes Event.reads (before.flatMap Event.writes) es slot peak := by
  induction es generalizing before with
  | nil => simp [FreeList.Spans,Fits,liveAt]
  | cons e es ih =>
    have current : Fits slot peak (fun i => i ∈ FreeList.live Event.reads
        (before.flatMap Event.writes ++ e.writes) (e::es)) := by
      cases e with
      | test | emit => simpa [Event.writes,Event.definition] using active
      | define d =>
        intro i hi
        have h := fit _ _ (at_birth clean order hi)
        exact ⟨h.1,fun _ hj => h.2 _ (at_birth clean order hj)⟩
    refine FreeList.spans_cons.mpr ⟨current,?_⟩
    have tail : events p = (before ++ [e]) ++ es := by simpa using order
    rw [show before.flatMap Event.writes ++ e.writes = (before ++ [e]).flatMap Event.writes by simp]
    apply ih tail
    have sub (i) (hit : i ∈ FreeList.live Event.reads
        ((before ++ [e]).flatMap Event.writes) es) :
        i ∈ FreeList.live Event.reads (before.flatMap Event.writes ++ e.writes) (e::es) := by
      simp only [FreeList.live,List.mem_filter,List.contains_iff,List.flatMap_append,
        List.flatMap_nil,List.append_nil,List.flatMap_cons] at hit ⊢
      exact ⟨hit.1,List.mem_append_right _ hit.2⟩
    exact fun i hi => ⟨(current i (sub i hi)).1,fun j hj => (current i (sub i hi)).2 j (sub j hj)⟩

theorem no_wait {p slot peak} (sorted : (hidden p).Pairwise (· < ·))
    (fit : ∀ k, Fits slot peak (live p k)) :
    FreeList.Spans Event.writes Event.reads [] (events p) slot peak :=
  extend (before:=[]) (timely sorted) fit rfl (by simp [Fits,FreeList.live])

theorem attained {p slot peak} (sorted : (hidden p).Pairwise (· < ·))
    (fit : ∀ k, Fits slot peak (live p k)) : (ExactAllocation.allocate p).peak ≤ peak := by
  rw [ExactAllocation.peak]
  apply FreeList.lower (no_wait sorted fit)
  rw [List.nil_append,writes_eq,(traversal p).1]
  exact (Boundary.ordered .opening p).nodup

#print axioms timely
#print axioms no_wait
#print axioms attained
#print axioms pull
#print axioms fits
#print axioms lower
#print axioms least
end No.DestinationPeak
