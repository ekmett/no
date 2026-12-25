import ExactPeak
import PlanSchedule

/- Replay's allocator in proof/src/tape/boundary.rs. A declaration visit
   is an observation just like a gate read. In the interleaved schedule a
   wire retires at whichever observation comes last. Reserve a destination
   before returning any of the operands to the LIFO free list. -/
namespace No.ExactAllocation
open ExactSweep SlotPeak
open SlotSweep (Colors)

private structure Pool where
  table : Array (Option Nat)
  free : List Nat
  peak : Nat

private def Pool.get (s : Pool) (i : Nat) := s.table[i]?.join
private def Pool.addr (s : Pool) (i : Nat) := (s.get i).getD 0
private def Pool.colors (s : Pool) : Colors :=
  ⟨s.peak,s.table.map (·.getD s.peak)⟩

private def draw (s : Pool) :=
  match s.free with
  | [] => (s.peak,[],s.peak+1)
  | k::ks => (k,ks,s.peak)

private def enter (s : Pool) : Event → Pool
  | .define d =>
    let (k,tail,peak) := draw s
    ⟨s.table.setIfInBounds d.z (some k),tail,peak⟩
  | _ => s

private def retire (s : Pool) (ids : List Nat) :=
  {s with free := (ids.filterMap s.get).reverse ++ s.free}

private def tag (es : List Event) :=
  es.foldr (fun e (later,rows) =>
    let last := e.reads.eraseDups.filter (fun i => !later.contains i)
    (later.insertMany e.reads,(e,last) :: rows))
    ((∅ : Std.HashSet Nat), [])

private def execute (es : List Event) (s : Pool) :=
  (tag es).2.foldl (fun s (e,ids) => retire (enter s e) ids) s

def allocate (p : Record.Plan) : Colors :=
  (execute (events p) ⟨Array.replicate p.slots.length none,[],0⟩).colors

-- The backwards pass computes last uses without retaining a set per
-- event. Duplicate reads return a slot exactly once, at the first such
-- operand in the row, as in the last-use sentinel update in Rust.
private theorem marked (es : List Event) (i : Nat) :
    (tag es).1.contains i = ((es.flatMap Event.reads).contains i) := by
  induction es with
  | nil => simp [tag]
  | cons e es ih =>
    have prev := Bool.eq_iff_iff.mp ih
    simp only [Std.HashSet.contains_iff_mem,List.contains_iff] at prev
    apply Bool.eq_iff_iff.mpr
    change ((tag es).1.insertMany e.reads).contains i = true ↔ _
    simp [prev,or_comm]

def closing (e : Event) (es : List Event) :=
  e.reads.eraseDups.filter (fun i => !(es.flatMap Event.reads).contains i)

private theorem execute_cons (e es s) :
    execute (e::es) s = execute es (retire (enter s e) (closing e es)) := by
  have eq : tag (e::es) =
      ((tag es).1.insertMany e.reads,(e,closing e es)::(tag es).2) := by
    simp only [closing,← marked es]
    rfl
  rw [execute,eq,List.foldl_cons]
  rfl

private theorem once (xs : List Nat) :
    xs.eraseDups.Nodup ∧ ∀ i, i ∈ xs.eraseDups ↔ i ∈ xs := by
  match xs with
  | [] => simp
  | a::xs =>
    rw [List.eraseDups_cons]
    obtain ⟨uniq,mem⟩ := once (xs.filter (fun b => !(b == a)))
    simp [List.nodup_cons,uniq,mem]
    grind
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private def live (prior : List Nat) (es : List Event) :=
  prior.filter (fun i => (es.flatMap Event.reads).contains i)

private theorem closed (e es) : (closing e es).Nodup ∧
    ∀ i, i ∈ closing e es ↔ i ∈ e.reads ∧ i ∉ es.flatMap Event.reads := by
  obtain ⟨uniq,mem⟩ := once e.reads
  exact ⟨uniq.filter _,by simp [closing,mem]⟩

-- Partition the live declarations before and after an event. The right
-- summand contains only generated wires, so permanent inputs do not
-- return any addresses.
private theorem split_live {prior : List Nat} (unique : prior.Nodup) (e es) :
    (live prior (e::es)).Perm
      (live prior es ++ (closing e es).filter prior.contains) := by
  obtain ⟨fresh,mem⟩ := closed e es
  apply List.perm_iff_count.mpr
  intro i
  have a : (live prior (e::es)).Nodup := unique.filter _
  have b : (live prior es).Nodup := unique.filter _
  have c : ((closing e es).filter prior.contains).Nodup := fresh.filter _
  rw [List.count_append,a.count,b.count,c.count]
  simp only [live,List.mem_filter,List.contains_iff,List.flatMap_cons,List.mem_append,mem]
  split <;> split <;> split <;> first | rfl | grind

-- The table records every old placement, even after retirement. The
-- partition is on live placements only, plus reusable addresses.
private structure Known (n : Nat) (prior : List Nat) (s : Pool) : Prop where
  size : s.table.size = n
  count : s.peak ≤ prior.length
  placed : ∀ i, (s.get i).isSome = true ↔ i ∈ prior
  inside : ∀ i ∈ prior, s.addr i < s.peak

private def Partition (prior : List Nat) (es : List Event) (s : Pool) :=
  ((live prior es).map s.addr ++ s.free).Perm (List.range s.peak)

private theorem owned {n prior s} (known : Known n prior s) (ids : List Nat) :
    ids.filterMap s.get = (ids.filter prior.contains).map s.addr := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have h := known.placed i
    cases g : s.get i <;> simp [g] at h <;> simp [g,h,Pool.addr,ih]

private theorem release {n prior s e es} (known : Known n prior s)
    (unique : prior.Nodup) (all : Partition prior (e::es) s) :
    Partition prior es (retire s (closing e es)) := by
  have sep := (split_live unique e es).map s.addr
  rw [List.map_append] at sep
  have reuse := sep.trans (List.Perm.append_left _ (List.reverse_perm _).symm)
  unfold Partition retire
  simp only [owned known,← List.append_assoc]
  exact (reuse.append_right s.free).symm.trans all

-- Growth is possible only if *all* old slots are occupied. The new
-- destination and all those old wires overlap at this very event.
private theorem drawn {s : Pool} {occupied : List Nat}
    (all : (occupied ++ s.free).Perm (List.range s.peak)) :
    let (k,tail,peak) := draw s
    s.peak ≤ peak ∧ peak ≤ s.peak+1 ∧ k < peak ∧
    (occupied ++ [k] ++ tail).Perm (List.range peak) ∧
    peak ≤ max s.peak (occupied.length+1) := by
  cases eq : s.free with
  | nil =>
    rw [eq,List.append_nil] at all
    have size : occupied.length = s.peak := by simpa using all.length_eq
    simpa [draw,eq,List.range_succ,size] using all.append_right [s.peak]
  | cons k ks =>
    rw [eq] at all
    have low : k < s.peak := List.mem_range.mp (all.subset (by simp))
    simpa [draw,eq,low,Nat.le_max_left] using all

private def Keeps (prior : List Nat) (s t : Pool) :=
  s.peak ≤ t.peak ∧ ∀ i ∈ prior, s.addr i = t.addr i

private theorem reserve {n prior s e es} (known : Known n prior s)
    (unique : (prior ++ Event.writes e).Nodup)
    (room : ∀ i ∈ e.writes, i < n)
    (all : Partition prior (e::es) s) :
    let next := enter s e
    let ids := prior ++ e.writes
    Known n ids next ∧ Keeps prior s next ∧ Partition ids (e::es) next ∧
    next.peak ≤ max s.peak (live ids (e::es)).length := by
  cases e with
  | test | emit =>
    simp only [Event.writes,Event.definition,Option.map_none,Option.toList_none,List.append_nil,enter]
    exact ⟨known,⟨Nat.le_refl _,fun _ _ => rfl⟩,all,Nat.le_max_left _ _⟩
  | define d =>
    have bound := drawn (s:=s) (occupied:=(live prior (.define d::es)).map s.addr) all
    obtain ⟨k,ks,peak,pop⟩ : ∃ k ks peak, draw s = (k,ks,peak) := by exact ⟨_,_,_,rfl⟩
    rw [pop] at bound
    obtain ⟨le,cap,low,occupied,height⟩ := bound
    have place : d.z < s.table.size := by rw [known.size]; exact room _ (by simp [Event.writes,Event.definition])
    have fresh : d.z ∉ prior := fun h =>
      (List.nodup_append.mp unique).2.2 _ h _ (by simp [Event.writes,Event.definition]) rfl
    let next : Pool := ⟨s.table.setIfInBounds d.z (some k),ks,peak⟩
    have hit : next.get d.z = some k := by simp [Pool.get,next,place]
    have miss (i) (ne : d.z ≠ i) : next.get i = s.get i := by
      simp [Pool.get,next,ne]
    have equal (i) (hi : i ∈ prior) : s.addr i = next.addr i := by
      rw [Pool.addr,Pool.addr,miss i (fun eq => fresh (eq ▸ hi))]
    have touch : d.z ∈ (Event.define d).reads := by
      cases op : d.op <;> simp [Event.reads,AffineTape.Def.gate,op,Gate.reads]
    have atGate : live (prior ++ [d.z]) (.define d::es) = live prior (.define d::es) ++ [d.z] := by
      simp [live,List.filter_append,touch]
    simp only [Event.writes,Event.definition,Option.map_some,Option.toList_some,enter,pop]
    refine ⟨⟨by simp [known.size],by have := known.count; simp; omega,?_,?_⟩,⟨le,equal⟩,?_,?_⟩
    · intro i
      by_cases same : d.z = i
      · subst i
        simp [Pool.get,place]
      · change (next.get i).isSome = true ↔ _
        rw [miss i same,known.placed]
        simp [Ne.symm same]
    · intro i hi
      change next.addr i < peak
      rcases List.mem_append.mp hi with inOld|new
      · rw [← equal i inOld]
        exact Nat.lt_of_lt_of_le (known.inside i inOld) le
      · obtain rfl := List.mem_singleton.mp new
        simpa [Pool.addr,hit] using low
    · have same : (live prior (.define d::es)).map next.addr = (live prior (.define d::es)).map s.addr :=
        List.map_congr_left fun i hi => (equal _ (List.mem_filter.mp hi).1).symm
      have target : next.addr d.z = k := by simp [Pool.addr,hit]
      change ((live (prior ++ [d.z]) (.define d::es)).map next.addr ++ ks).Perm _
      rw [atGate,List.map_append,same,List.map_singleton,target]
      exact occupied
    · rw [atGate]
      simpa using height

private theorem distinct {xs : List Nat} {f : Nat → Nat} (ok : (xs.map f).Nodup) :
    ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map] at ok
    intro i hi j hj eq
    rcases List.mem_cons.mp hi with rfl|tail
    · rcases List.mem_cons.mp hj with rfl|other
      · rfl
      · exact (ok.1 ⟨_,other,eq.symm⟩).elim
    · rcases List.mem_cons.mp hj with rfl|other
      · exact (ok.1 ⟨_,tail,eq⟩).elim
      · exact ih ok.2 _ tail _ other eq

private theorem simultaneous {prior es s t} (all : Partition prior es s)
    (kept : Keeps prior s t) :
    Fits t.addr t.peak (fun i => i ∈ live prior es) := by
  have unique := (List.nodup_append.mp (all.symm.nodup List.nodup_range)).1
  intro i hi
  have before : s.addr i < s.peak := List.mem_range.mp
    (all.subset (List.mem_append_left _ (List.mem_map_of_mem hi)))
  rw [← kept.2 i (List.mem_filter.mp hi).1]
  refine ⟨Nat.lt_of_lt_of_le before kept.1,?_⟩
  intro j hj
  rw [← kept.2 j (List.mem_filter.mp hj).1]
  exact distinct unique i hi j hj

-- Both halves contain the event itself. A new output conflicts with
-- even the final read of every generated operand at the same gate.
private def Spans (prior : List Nat) (es : List Event) (slot : Nat → Nat) (peak : Nat) :=
  ∀ k, Fits slot peak (liveAt Event.writes Event.reads es k prior)

private theorem spans_cons {prior e es slot peak} :
    Spans prior (e :: es) slot peak ↔
      Fits slot peak (fun i => i ∈ live (prior ++ e.writes) (e::es)) ∧
        Spans (prior ++ e.writes) es slot peak := by
  have first : liveAt Event.writes Event.reads (e::es) 0 prior =
      (fun i => i ∈ live (prior ++ e.writes) (e::es)) := by
    funext i
    simp only [liveAt,List.take_succ_cons,List.take_zero,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.drop_zero,live,List.mem_filter,List.contains_iff,List.mem_append]
    exact congrArg (· ∧ _) (propext or_comm)
  have more (k) : liveAt Event.writes Event.reads (e::es) (k+1) prior =
      liveAt Event.writes Event.reads es k (prior ++ e.writes) := by
    funext i
    simp only [liveAt,List.take_succ_cons,List.flatMap_cons,List.drop_succ_cons,List.mem_append]
    apply propext
    grind
  exact ⟨fun h => ⟨first ▸ h 0,fun k => more k ▸ h (k+1)⟩,fun h => by
    intro k
    cases k with
    | zero => rw [first]; exact h.1
    | succ k => rw [more]; exact h.2 _⟩

-- Definition starts and final reads are inclusive on both sides.
-- This independent count is used only in the proof of the peak bound.
def demand : List Nat → List Event → Nat
  | _,[] => 0
  | prior,e::es =>
    let issued := prior ++ e.writes
    max (live issued (e::es)).length (demand issued es)

private theorem lower {prior es slot peak} (fit : Spans prior es slot peak)
    (unique : (prior ++ es.flatMap Event.writes).Nodup) : demand prior es ≤ peak := by
  induction es generalizing prior with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.flatMap_cons,← List.append_assoc] at unique
    obtain ⟨here,tail⟩ := spans_cons.mp fit
    have fresh := (List.nodup_append.mp unique).1
    have enough := here.count (show (live (prior ++ e.writes) (e::es)).Nodup from fresh.filter _)
      (fun _ h => h)
    rw [demand]
    exact Nat.max_le.mpr ⟨enough,ih tail unique⟩

private theorem sweep {n prior es s} (known : Known n prior s)
    (unique : (prior ++ es.flatMap Event.writes).Nodup)
    (room : ∀ i ∈ es.flatMap Event.writes, i < n)
    (all : Partition prior es s) :
    let final := execute es s
    Known n (prior ++ es.flatMap Event.writes) final ∧
    Keeps prior s final ∧ Spans prior es final.addr final.peak ∧
    final.peak ≤ max s.peak (demand prior es) := by
  induction es generalizing prior s with
  | nil =>
    simp only [List.flatMap_nil,List.append_nil]
    exact ⟨known,⟨Nat.le_refl _,fun _ _ => rfl⟩,by simp [Spans,Fits,liveAt],
      Nat.le_max_left _ _⟩
  | cons e es ih =>
    rw [List.flatMap_cons,← List.append_assoc] at unique
    rw [List.flatMap_cons,List.forall_mem_append] at room
    have fresh := (List.nodup_append.mp unique).1
    obtain ⟨good,stable,occupied,growth⟩ := reserve known fresh room.1 all
    let t := retire (enter s e) (closing e es)
    have shape : Known n (prior ++ e.writes) t :=
      ⟨good.size,good.count,good.placed,good.inside⟩
    obtain ⟨endState,kept,later,cost⟩ := ih shape unique room.2 (release good fresh occupied)
    rw [execute_cons,List.flatMap_cons,← List.append_assoc]
    refine ⟨endState,⟨Nat.le_trans stable.1 kept.1,?_⟩,
      spans_cons.mpr ⟨simultaneous occupied kept,later⟩,?_⟩
    · intro i hi
      exact (stable.2 i hi).trans (kept.2 i (List.mem_append_left _ hi))
    · rw [demand]
      change (execute es t).peak ≤ _
      change t.peak ≤ _ at growth
      omega

open AffineTape Boundary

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
  let n := p.slots.length
  let es := events p
  let init : Pool := ⟨Array.replicate n none,[],0⟩
  let final := execute es init
  have initOk : Known n [] init := by
    refine ⟨by simp [init],Nat.zero_le _,?_,by simp⟩
    intro i
    simp [Pool.get,init,Array.getElem?_replicate]
    split <;> rfl
  have blank : Partition [] es init := by simp [Partition,live,init]
  have unique : ([] ++ es.flatMap Event.writes).Nodup := onceOnly p
  have room : ∀ i ∈ es.flatMap Event.writes, i < n := by
    intro i hi
    rw [generated] at hi
    exact (List.getElem?_eq_some_iff.mp (private_slot .opening p i hi)).choose
  obtain ⟨good,_,fit,cost⟩ := sweep initOk unique room blank
  change Known n (es.flatMap Event.writes) final at good
  have size : (es.flatMap Event.writes).length ≤ n := by
    have idFit : Fits id n (fun i => i ∈ es.flatMap Event.writes) :=
      fun i h => ⟨room i h,fun _ _ eq => eq⟩
    exact idFit.count (onceOnly p) (fun _ h => h)
  have actual (i) : final.colors.slot i = (final.get i).getD final.peak := by
    simp only [Pool.colors,Colors.slot,Pool.get,Array.getElem?_map]
    cases final.table[i]? <;> rfl
  have placed (i) (hi : i ∈ es.flatMap Event.writes) : final.colors.slot i = final.addr i := by
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp ((good.placed i).mpr hi)
    rw [actual,Pool.addr,h]
    rfl
  have exactPeak : final.peak = demand [] es := by
    have below := lower fit unique
    simpa [init] using Nat.le_antisymm (show final.peak ≤ demand [] es by simpa [init,final] using cost) below
  change final.colors.slots.size = n ∧ final.peak ≤ n ∧ _
  refine ⟨by simp [Pool.colors,good.size],Nat.le_trans good.count size,?_,?_,exactPeak⟩
  · intro i
    rw [← generated]
    split
    · rename_i hi
      exact (placed _ hi).symm ▸ good.inside i hi
    · rename_i hi
      have no : final.get i = none :=
        Option.not_isSome_iff_eq_none.mp (fun h => hi ((good.placed i).mp h))
      change final.colors.slot i = final.peak
      rw [actual,no]
      rfl
  · intro k i hi
    have inside : ∀ j, liveAt Event.writes Event.reads es k [] j → j ∈ es.flatMap Event.writes := by
      intro j h
      rw [liveAt,List.append_nil] at h
      obtain ⟨e,hit,read⟩ := List.mem_flatMap.mp h.1
      exact List.mem_flatMap.mpr ⟨e,List.mem_of_mem_take hit,read⟩
    change final.colors.slot i < final.peak ∧ _
    rw [placed _ (inside _ hi)]
    refine ⟨(fit k i hi).1,?_⟩
    intro j hj
    change final.colors.slot i = final.colors.slot j → i = j
    rw [placed _ (inside _ hi),placed _ (inside _ hj)]
    exact (fit k i hi).2 j hj

theorem peak (p : Record.Plan) : (allocate p).peak = demand [] (events p) :=
  (allocated p).2.2.2.2

theorem minimum_for (p : Record.Plan) {d} (alt : ExactSweep.validate p d = true) :
    (allocate p).peak ≤ d.peak := by
  rw [peak]
  exact lower (ExactPeak.fits alt) (onceOnly p)

private theorem observed {e : Event} {i} (hi : i ∈ e.inputs) : i ∈ e.reads := by
  cases e with
  | emit | test => exact hi
  | define d =>
    cases op : d.op <;> simp [Event.inputs,Event.reads,Def.gate,op,Gate.reads] at hi ⊢ <;> grind

private theorem mem_live {i prior es} :
    i ∈ live prior es ↔ i ∈ prior ∧ i ∈ es.flatMap Event.reads := by
  simp [live]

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
    obtain ⟨here,rest⟩ := spans_cons.mp fits
    obtain ⟨next,act,room,liveNow⟩ := claimable order role size current here
    have step : events p = (before++[e]) ++ es := by simpa using order
    obtain ⟨final,done⟩ := ih step room (by simpa using liveNow) (by simpa using rest)
    exact ⟨final,by simp [List.foldlM_cons,act,done]⟩

theorem checked_scope {p : Record.Plan}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) :
    ExactSweep.validate p (allocate p) = true := by
  obtain ⟨size,bound,role,fit,_⟩ := allocated p
  let c := allocate p
  have start : Holds c (Array.replicate c.peak none) [] (events p) := by simp [Holds,live]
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

-- A projection of Rust's last-use array at wire i. The gate index
-- advances once even when the operands repeat or the row is a comparison.
private def mark (i : Nat) (s : Nat × Option Nat) (g : Gate) :=
  (s.1+1, if g.reads.contains i then some s.1 else s.2)

def lastRead (gs : List Gate) (i : Nat) := (gs.foldl (mark i) (0,none)).2

private theorem scan_last (gs : List Gate) (i k : Nat) (old : Option Nat) :
    let result := gs.foldl (mark i) (k,old)
    result.1 = k+gs.length ∧
    if i ∈ gs.flatMap Gate.reads then ∃ j, result.2 = some j ∧ k ≤ j ∧ j < result.1
    else result.2 = old := by
  induction gs generalizing k old with
  | nil => simp
  | cons g gs ih =>
    specialize ih (k+1) (if g.reads.contains i then some k else old)
    simp only [List.foldl_cons,mark,List.length_cons,List.flatMap_cons,List.mem_append]
    refine ⟨by rw [ih.1]; omega,?_⟩
    by_cases later : i ∈ gs.flatMap Gate.reads
    · obtain ⟨j,e,lo,hi⟩ := (if_pos later ▸ ih.2)
      rw [if_pos (Or.inr later)]
      exact ⟨j,e,by omega,hi⟩
    · have same := ih.2
      rw [if_neg later] at same
      by_cases here : i ∈ g.reads
      · rw [if_pos (Or.inl here)]
        refine ⟨k,?_,Nat.le_refl _,?_⟩
        · simpa [here] using same
        · rw [ih.1]; omega
      · rw [if_neg (not_or.mpr ⟨here,later⟩)]
        simpa [here] using same

private theorem last_here {g : Gate} {i} (here : i ∈ g.reads) (pre post : List Gate) :
    lastRead (pre ++ g::post) i = some pre.length ↔ i ∉ post.flatMap Gate.reads := by
  have k : (pre.foldl (mark i) (0,none)).1 = pre.length := by
    simpa using (scan_last pre i 0 none).1
  simp only [lastRead,List.foldl_append,List.foldl_cons,mark,k,if_pos (List.contains_iff.mpr here)]
  have tail := (scan_last post i (pre.length+1) (some pre.length)).2
  split at tail
  · obtain ⟨j,eq,lo,_⟩ := tail
    rw [eq]
    simp_all only [Option.some.injEq,not_true_eq_false,iff_false]
    omega
  · simp_all

private theorem last_earlier (pre post : List Gate) (i) :
    (∀ j, lastRead (pre++post) i = some j → j < pre.length) ↔
      i ∉ post.flatMap Gate.reads := by
  have start := scan_last pre i 0 none
  rw [lastRead,List.foldl_append]
  obtain ⟨k,acc,eq⟩ : ∃ k acc, pre.foldl (mark i) (0,none) = (k,acc) := ⟨_,_,rfl⟩
  rw [eq] at start ⊢
  simp only [Nat.zero_add,Nat.zero_le,true_and] at start
  obtain ⟨rfl,saved⟩ := start
  have tail := (scan_last post i pre.length acc).2
  split at tail
  · obtain ⟨j,eq,lo,_⟩ := tail
    rw [eq]
    simp_all
  · rw [tail]
    split at saved <;> grind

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
  rw [closing,reads]
  apply List.filter_congr
  intro i hi
  have here := (once _).2 i |>.mp hi
  have done := cursor (before:=before++[e]) (after:=after) (p:=p)
    (by simpa using order) (TextRecord.decoded_scope parsed g mem i here)
  simp only [List.filterMap_append,List.filterMap_cons,noEmit,List.filterMap_nil,List.append_nil] at done
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  rw [← Bool.not_eq_true,List.contains_iff,remaining,not_or,done,← gs,last_here here]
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
    rw [← gs,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff,remaining,not_or,last_earlier]
    exact and_iff_left done
  simp only [closing,Event.reads,List.eraseDups_cons,List.filter_nil,List.eraseDups_nil,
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
        simp [demand,h.1,ih h.2,live]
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
