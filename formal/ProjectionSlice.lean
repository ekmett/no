import Incidence
import WordPool

/- The projection planner records source factor indices in visit order.
   Reverse slicing selects a replay and its private assumptions. It does
   not authorize the proposed bounds. Only a checked replay does that. -/
namespace No.Separator.Slice
open Incidence WordPool Record

abbrev Bindings := Nat → Option Word
abbrev Requirements := List (Nat × Word)
abbrev Cycle := List (Nat × Nat)

structure Visit where
  factor : Nat
  changed : List Nat

structure Witness where
  factors : List Nat
  required : Requirements
  cycle : Option Cycle

def ports (graph : Graph) (k : Nat) := ((graph[k]?).map Factor.ports).getD []

def reads (graph : Graph) (indices : List Nat) := indices.flatMap (ports graph)

-- The two orientations of a difference edge read the same offset.
-- Subtraction a-y=b is normalized to b+y=a. The separate cycle
-- checker still owes the signed endpoint, closure and weight checks.
def offset (graph : Graph) (link : Nat × Nat) : Option Nat := do
  let some (.define e _) := graph[link.1]? | none
  let (x,z) ← match e.op with
    | .add => some (e.x,e.z)
    | .sub => some (e.z,e.x)
    | .mul => none
  match link.2/2 with
  | 0 | 2 => some e.y
  | 1 | 3 => some x
  | 4 | 5 => some z
  | _ => none

theorem offset_read {graph link i} (hit : offset graph link = some i) :
    i ∈ ports graph link.1 := by
  rw [offset] at hit
  cases found : graph[link.1]? with
  | none => simp [found] at hit
  | some f =>
    cases f <;> try simp [found] at hit
    next e owner =>
      cases op : e.op <;> simp [op] at hit
      all_goals
        split at hit <;> try contradiction
        all_goals cases hit;simp [ports,found,Factor.ports]

def roots (graph : Graph) (cycle : Option Cycle) :=
  (cycle.getD []).filterMap (offset graph)

def dependencies (graph : Graph) (w : Witness) :=
  roots graph w.cycle ++ reads graph w.factors

structure State where
  needed : Nat → Bool
  factors : List Nat
  used : Requirements

-- One mark per wire, even if several retained occurrences read it.
-- Reverse the pin accumulator once at the end, preserving first use.
def mark (pins : Bindings) (s : State) (i : Nat) :=
  if s.needed i then s else
    {s with
      needed := fun j => if j = i then true else s.needed j
      used := match pins i with | none => s.used | some w => (i,w)::s.used}

def touch (pins : Bindings) (s : State) (xs : List Nat) := xs.foldl (mark pins) s

def record (graph : Graph) (empty : Nat → Bool) (pins : Bindings)
    (event : Visit) (s : State) :=
  if event.changed.any (fun i => s.needed i || empty i) then
    {touch pins s (ports graph event.factor) with factors := event.factor::s.factors}
  else s

-- The shared workspace is cleared only on this component's actual
-- input positions. A disconnected cut need not be among those ports.
def start (graph : Graph) (part : List Nat) (cut : Nat) (dirty : Nat → Bool)
    (pins : Bindings) (cycle : Option Cycle) :=
  let seed := fun i => if i ∈ reads graph part then false else dirty i
  match cycle with
  | none => State.mk (fun i => i == cut || seed i) [] []
  | some links => touch pins ⟨seed,[],[]⟩ (links.filterMap (offset graph))

def slice (graph : Graph) (part : List Nat) (cut : Nat) (dirty empty : Nat → Bool)
    (pins : Bindings) (cycle : Option Cycle) (trace : List Visit) : Witness :=
  let seed := start graph part cut dirty pins cycle
  let result := trace.foldr (record graph empty pins) seed
  ⟨result.factors,result.used.reverse,cycle⟩

variable {graph : Graph} {part : List Nat} {pins : Bindings} {i cut : Nat}
    {s : State} {trace : List Visit} {cycle : Option Cycle} {dirty empty : Nat → Bool}

private theorem touch_ok (pins : Bindings) (s : State) (xs : List Nat) :
    (touch pins s xs).factors = s.factors ∧
      ∀ i, (touch pins s xs).needed i ↔ s.needed i ∨ i ∈ xs := by
  induction xs generalizing s with
  | nil => simp [touch]
  | cons x xs ih =>
    obtain ⟨factors,needed⟩ := ih (mark pins s x)
    rw [touch,List.foldl_cons,← touch]
    refine ⟨factors.trans (by rw [mark];split <;> rfl),?_⟩
    intro i
    rw [needed,mark,List.mem_cons]
    split <;> grind

-- Every pin in the current accumulator is live and belongs to a
-- touched position. Conversely, no touched binding can be forgotten.
private structure Exact (zone : List Nat) (pins : Bindings) (s : State) : Prop where
  once : (s.used.map Prod.fst).Nodup
  listed : ∀ i w, (i,w) ∈ s.used ↔ i ∈ zone ∧ s.needed i ∧ pins i = some w

private theorem Exact.marked {zone} (ok : Exact zone pins s) (hit : i ∈ zone) :
    Exact zone pins (mark pins s i) := by
  rw [mark]
  split
  · exact ok
  next new =>
    cases read : pins i with
    | none =>
      refine ⟨ok.once,?_⟩
      intro j w
      by_cases same : j = i
      · subst j; simp [ok.listed,read]
      · simp [ok.listed,same]
    | some w =>
      constructor
      · simp only [List.map_cons,List.nodup_cons]
        refine ⟨?_,ok.once⟩
        intro old
        obtain ⟨⟨j,v⟩,mem,eq⟩ := List.mem_map.mp old
        change j = i at eq
        subst j
        exact new ((ok.listed i v).mp mem).2.1
      · intro j v
        by_cases same : j = i
        · subst j;simp [ok.listed,read,hit,new];exact eq_comm
        · simp [same,ok.listed]

private theorem Exact.touched {zone xs} (ok : Exact zone pins s) (hit : xs ⊆ zone) :
    Exact zone pins (touch pins s xs) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons i xs ih =>
    exact ih (ok.marked (hit List.mem_cons_self))
      (fun _ member => hit (List.mem_cons_of_mem _ member))

private theorem read_subset {ks : List Nat} (within : ks ⊆ part) :
    reads graph ks ⊆ reads graph part := by
  intro i hit
  obtain ⟨k,atStep,port⟩ := List.mem_flatMap.mp hit
  exact List.mem_flatMap.mpr ⟨k,within atStep,port⟩

def Internal (part : List Nat) (cycle : Option Cycle) :=
  ∀ link ∈ cycle.getD [], link.1 ∈ part

private theorem internal_reads (ok : Internal part cycle) :
    roots graph cycle ⊆ reads graph part := by
  intro i hit
  obtain ⟨link,mem,read⟩ := List.mem_filterMap.mp hit
  exact List.mem_flatMap.mpr ⟨link.1,ok link mem,offset_read read⟩

private structure Tracks (graph : Graph) (part : List Nat) (cut : Nat)
    (cycle : Option Cycle) (pins : Bindings) (s : State) : Prop where
  subset : s.factors ⊆ part
  exact : Exact (reads graph part) pins s
  marked : ∀ i ∈ reads graph part, s.needed i ↔
    (cycle = none ∧ i = cut) ∨ i ∈ roots graph cycle ∨ i ∈ reads graph s.factors

private theorem seeded (free : pins cut = none) (ok : Internal part cycle) :
    Tracks graph part cut cycle pins (start graph part cut dirty pins cycle) := by
  cases cycle with
  | none =>
    refine ⟨List.nil_subset _,⟨by simp [start],?_⟩,?_⟩
    · intro i w
      by_cases boundary : i = cut
      · subst i;simp [start,free]
      · by_cases localWire : i ∈ reads graph part <;> simp [start,localWire,boundary]
    · intro i member
      simp [start,roots,reads] at *
      grind
  | some links =>
    let initial : State := ⟨fun i => if i ∈ reads graph part then false else dirty i,[],[]⟩
    have setup : Exact (reads graph part) pins initial := by
      refine ⟨by simp [initial],?_⟩
      intro i w
      by_cases member : i ∈ reads graph part <;> simp [initial,member]
    have seed := touch_ok pins initial (roots graph (some links))
    change Tracks _ _ _ _ _ (touch pins initial (roots graph (some links)))
    refine ⟨by rw [seed.1];exact List.nil_subset _,setup.touched (internal_reads ok),?_⟩
    intro i member
    rw [seed.1,seed.2]
    simp [initial,member,show reads graph [] = [] from rfl]

private theorem Tracks.step (ok : Tracks graph part cut cycle pins s) {event : Visit}
    (inside : event.factor ∈ part) :
    Tracks graph part cut cycle pins (record graph empty pins event s) := by
  rw [record]
  split
  · have localReads : ports graph event.factor ⊆ reads graph part :=
      fun _ hit => List.mem_flatMap.mpr ⟨event.factor,inside,hit⟩
    have prior := ok.exact.touched localReads
    refine ⟨List.cons_subset.mpr ⟨inside,ok.subset⟩,⟨prior.once,prior.listed⟩,?_⟩
    intro i hit
    simp only [(touch_ok ..).2,ok.marked i hit,reads,List.flatMap_cons,List.mem_append]
    grind
  · exact ok

private theorem processed (free : pins cut = none) (ok : Internal part cycle)
    (within : ∀ step ∈ trace, step.factor ∈ part) :
    let result := trace.foldr (record graph empty pins) (start graph part cut dirty pins cycle)
    result.factors.Sublist (trace.map Visit.factor) ∧ Tracks graph part cut cycle pins result := by
  induction trace with
  | nil =>
    refine ⟨?_,seeded free ok⟩
    cases cycle
    · exact .slnil
    · simp [start,(touch_ok ..).1]
  | cons event trace ih =>
    obtain ⟨earlier,valid⟩ := ih (fun x hit => within x (List.mem_cons_of_mem _ hit))
    refine ⟨?_,valid.step (within _ List.mem_cons_self)⟩
    rw [List.foldr_cons,record,List.map_cons]
    split
    · exact .cons₂ _ earlier
    · exact .cons _ earlier

theorem backward (free : pins cut = none) (ok : Internal part cycle)
    (within : ∀ step ∈ trace, step.factor ∈ part) :
    let proof := slice graph part cut dirty empty pins cycle trace
    proof.factors.Sublist (trace.map Visit.factor) ∧ proof.factors ⊆ part ∧
    (proof.required.map Prod.fst).Nodup ∧
    ∀ i w, (i,w) ∈ proof.required ↔ i ∈ dependencies graph proof ∧ pins i = some w := by
  let result := trace.foldr (record graph empty pins) (start graph part cut dirty pins cycle)
  obtain ⟨earlier,valid⟩ := processed (graph:=graph) (dirty:=dirty) (empty:=empty) free ok within
  refine ⟨earlier,valid.subset,?_,?_⟩
  · simp only [slice,List.map_reverse]
    exact (List.reverse_perm _).symm.nodup valid.exact.once
  intro i w
  simp only [slice,List.mem_reverse,valid.exact.listed,dependencies,List.mem_append]
  have root : i ∈ roots graph cycle → i ∈ reads graph part := fun h => internal_reads ok h
  have input : i ∈ reads graph result.factors → i ∈ reads graph part :=
    fun h => read_subset valid.subset h
  by_cases active : i ∈ reads graph part
  · rw [valid.marked i active]
    grind
  · change _ ↔ (i ∈ roots graph cycle ∨ i ∈ reads graph result.factors) ∧ _
    grind

-- The traversal retains the factor occurrence index, including repeated
-- visits. Only the touched flags inside this component may affect it.
private structure Same (zone : List Nat) (a b : State) : Prop where
  factors : a.factors = b.factors
  used : a.used = b.used
  inside : ∀ i ∈ zone, a.needed i = b.needed i

private theorem Same.marked {zone a b} (same : Same zone a b) (pins : Bindings) (hit : i ∈ zone) :
    Same zone (mark pins a i) (mark pins b i) := by
  rw [mark,mark,same.inside i hit]
  split
  · exact same
  · refine ⟨same.factors,by simp [same.used],?_⟩
    intro j mem
    dsimp only
    rw [same.inside j mem]

private theorem Same.touched {zone a b xs} (same : Same zone a b)
    (pins : Bindings) (all : xs ⊆ zone) :
    Same zone (touch pins a xs) (touch pins b xs) := by
  induction xs generalizing a b with
  | nil => exact same
  | cons i xs ih =>
    exact ih (same.marked pins (all List.mem_cons_self))
      (fun _ seen => all (List.mem_cons_of_mem _ seen))

def FromPart (graph : Graph) (part : List Nat) (trace : List Visit) :=
  ∀ v ∈ trace, v.factor ∈ part ∧ v.changed ⊆ ports graph v.factor

-- Compare old and new covers at the actual ports, as in step.
def changed {α : Type} [BEq α] (graph : Graph) (index : Nat) (old : List α)
    (now : Nat → α) : Visit :=
  ⟨index,((ports graph index).zip old).filterMap
    fun (i,prior) => if now i != prior then some i else none⟩

theorem changed_ports {α : Type} [BEq α] (graph : Graph) (index : Nat) (old : List α)
    (now : Nat → α) : (changed graph index old now).changed ⊆ ports graph index := by
  intro i hit
  obtain ⟨⟨j,v⟩,pair,found⟩ := List.mem_filterMap.mp hit
  change (if now j != v then some j else none) = some i at found
  split at found <;> try contradiction
  cases found
  exact (List.of_mem_zip pair).1

theorem reset (ok : Internal part cycle) (valid : FromPart graph part trace)
    (cut : Nat) (pins : Bindings) (empty a b : Nat → Bool) :
    slice graph part cut a empty pins cycle trace = slice graph part cut b empty pins cycle trace := by
  let zone := reads graph part
  have initial : Same zone (start graph part cut a pins cycle) (start graph part cut b pins cycle) := by
    cases cycle with
    | none =>
      exact ⟨rfl,rfl,by intro i h;unfold zone at h;simp [start,h]⟩
    | some edges =>
      apply Same.touched _ pins (internal_reads ok)
      exact ⟨rfl,rfl,by intro i h;simp [h]⟩
  have agree : Same zone
      (trace.foldr (record graph empty pins) (start graph part cut a pins cycle))
      (trace.foldr (record graph empty pins) (start graph part cut b pins cycle)) := by
    induction trace with
    | nil => exact initial
    | cons e es ih =>
      obtain ⟨index,changedHere⟩ := valid e List.mem_cons_self
      have same := ih (fun _ m => valid _ (List.mem_cons_of_mem _ m))
      have localReads : ports graph e.factor ⊆ zone := fun _ m =>
        List.mem_flatMap.mpr ⟨_,index,m⟩
      have matchesAt (i) (seen : i ∈ e.changed) := same.inside i (localReads (changedHere seen))
      rw [List.foldr_cons,List.foldr_cons,record,record]
      have test (x y : State) (agree : ∀ i ∈ e.changed, x.needed i = y.needed i) :
          e.changed.any (fun i => x.needed i || empty i) =
            e.changed.any (fun i => y.needed i || empty i) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact exists_congr fun i => and_congr_right fun seen => by rw [agree i seen]
      rw [test _ _ matchesAt]
      split
      · have mapped := same.touched pins localReads
        exact ⟨congrArg (List.cons e.factor) same.factors,mapped.used,mapped.inside⟩
      · exact same
  simp only [slice,agree.factors,agree.used]

def applies (w : Witness) (pins : Bindings) :=
  w.required.all fun p => pins p.1 == some p.2

def insideScope (p : Plan) (graph : Graph) (part : List Nat) (cut : Nat) (w : Witness) :=
  (w.required.all fun q => decide (q.1 ≠ cut ∧ q.1 ∈ reads graph part ∧
    q.1 ∈ Producer.choices p (producers graph))) &&
    w.factors.all fun i => decide (i ∈ part)

def replay (p : Plan) (graph : Graph) (part : List Nat) (cut : Nat) (w : Witness)
    (pins : Bindings) := applies w pins && insideScope p graph part cut w

def Legal (p : Plan) (graph : Graph) (cut : Nat) (pins : Bindings) :=
  ∀ i w, pins i = some w → i ≠ cut ∧ i ∈ Producer.choices p (producers graph)

variable {p : Plan} {w : Witness}

theorem applies_iff : applies w pins ↔ ∀ q ∈ w.required, pins q.1 = some q.2 := by
  simp [applies]

theorem scoped_iff : insideScope p graph part cut w ↔
    (∀ q ∈ w.required, q.1 ≠ cut ∧ q.1 ∈ reads graph part ∧
      q.1 ∈ Producer.choices p (producers graph)) ∧ w.factors ⊆ part := by
  simp [insideScope,List.subset_def]

theorem admitted (legal : Legal p graph cut pins) (ok : Internal part cycle)
    (within : ∀ step ∈ trace, step.factor ∈ part) (dirty empty : Nat → Bool) :
    replay p graph part cut (slice graph part cut dirty empty pins cycle trace) pins := by
  have free : pins cut = none := by
    cases val : pins cut with
    | none => rfl
    | some w => exact absurd rfl (legal _ _ val).1
  obtain ⟨_,included,_,membership⟩ := backward (graph:=graph) (dirty:=dirty) (empty:=empty) free ok within
  rw [replay,Bool.and_eq_true,applies_iff,scoped_iff]
  refine ⟨?_,?_,included⟩
  · rintro ⟨i,w⟩ hit
    exact ((membership i w).mp hit).2
  · rintro ⟨i,w⟩ hit
    obtain ⟨dependency,fixed⟩ := (membership i w).mp hit
    obtain ⟨apart,valid⟩ := legal i w fixed
    refine ⟨apart,?_,valid⟩
    rcases List.mem_append.mp dependency with root|localRead
    · exact internal_reads ok root
    · exact read_subset included localRead

#print axioms offset_read
#print axioms backward
#print axioms changed_ports
#print axioms reset
#print axioms admitted
end No.Separator.Slice
