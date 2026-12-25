import ProjectionSlice
import ReducedCover
import WordRows

/- Conditions survive only under the recorded assumptions in the
   original component. Binding a new local choice can improve a bound,
   so production also checks additions since the most recent case. -/
namespace No.Separator.Slice
open Incidence WordPool Record

def indices (p : Plan) (cut : Nat) (fs : Graph) (b : Block p cut fs) :=
  (List.range fs.length).filter fun k => fs[k]?.any (fun f => tag p cut fs f == b)

def used (w : Witness) := w.factors ++ (w.cycle.getD []).map Prod.fst

def gates (fs : Graph) (w : Witness) :=
  ((used w).filterMap (fun i => fs[i]?)).flatMap Factor.emit

def assumptions (s : Store) (w : Witness) : Pins :=
  w.required.map fun p => (p.1,Rows.decode s p.2)

def bindings (p : Plan) (s : Store) (pins : Bindings) : Pins :=
  (List.range p.slots.length).filterMap fun i => (pins i).map fun w => (i,Rows.decode s w)

-- useful means the stored conclusion differs from the initial cover.
-- Keep the prior case separate from the case which derived the reason.
def retain (fs : Graph) (part : List Nat) (w : Witness) (useful : Bool)
    (prior now : Bindings) :=
  useful && applies w now &&
    !(reads fs part).any fun i => (now i).isSome && (prior i).isNone

variable {p : Plan} {fs : Graph} {c k : Nat} {b : Block p c fs} {part : List Nat}
    {w : Witness} {before prior now : Bindings} {useful : Bool} {s t : Store}

theorem index_iff : k ∈ indices p c fs b ↔ ∃ f, fs[k]? = some f ∧ tag p c fs f = b := by
  cases read : fs[k]? with
  | none => simp [indices,read]
  | some f =>
    simp only [indices,List.mem_filter,List.mem_range,read]
    simp [(List.getElem?_eq_some_iff.mp read).choose]

theorem retain_iff : retain fs part w useful prior now ↔
    useful ∧ applies w now ∧ ∀ i ∈ reads fs part, (now i).isSome → (prior i).isSome := by
  simp [retain,List.any_eq_false,and_assoc,Option.isSome_iff_ne_none]

theorem dependency_iff {cycle trace dirty empty} (free : before c = none)
    (internal : Internal part cycle) (within : ∀ step ∈ trace, step.factor ∈ part) :
    let proof := slice fs part c dirty empty before cycle trace
    retain fs part proof useful prior now ↔
      useful ∧ (∀ i ∈ dependencies fs proof, ∀ value, before i = some value → now i = some value) ∧
      ∀ i ∈ reads fs part, (now i).isSome → (prior i).isSome := by
  obtain ⟨_,_,_,support⟩ := backward (graph:=fs) (dirty:=dirty) (empty:=empty) free internal within
  dsimp only
  rw [retain_iff,applies_iff]
  apply and_congr_right'
  apply and_congr_left'
  constructor
  · intro matched i reads value present
    exact matched (i,value) ((support i value).mpr ⟨reads,present⟩)
  · rintro all ⟨i,value⟩ stored
    obtain ⟨reads,present⟩ := (support _ _).mp stored
    exact all _ reads _ present

theorem owner_of_required (scope : insideScope p fs (indices p c fs b) c w)
    {q} (hit : q ∈ w.required) : owner p c fs q.1 = b := by
  obtain ⟨apart,read,choice⟩ := (scoped_iff.mp scope).1 _ hit
  have localId : Local p c q.1 := ⟨(Producer.choice_iff.mp choice).1,apart⟩
  obtain ⟨i,index,port⟩ := List.mem_flatMap.mp read
  obtain ⟨f,location,name⟩ := index_iff.mp index
  have used : q.1 ∈ f.ports := by simpa [ports,location] using port
  exact (own_factor (List.mem_of_getElem? location) (mem_active.mpr ⟨used,localId⟩)).trans name

theorem gates_subset {back} {origin : Plan} (validGraph : valid p c fs back)
    (scope : insideScope origin fs (indices p c fs b) c w) (cycle : Internal (indices p c fs b) w.cycle) :
    gates fs w ⊆ (cut validGraph).part b := by
  intro g usedGate
  obtain ⟨f,hit,emit⟩ := List.mem_flatMap.mp usedGate
  obtain ⟨i,fromProof,source⟩ := List.mem_filterMap.mp hit
  have original : i ∈ indices p c fs b := by
    rcases List.mem_append.mp fromProof with visit|edge
    · exact (scoped_iff.mp scope).2 visit
    obtain ⟨link,member,rfl⟩ := List.mem_map.mp edge
    exact cycle _ member
  obtain ⟨_,found,tagged⟩ := index_iff.mp original
  cases Option.some.inj (found.symm.trans source)
  exact List.mem_flatMap.mpr ⟨f,List.mem_filter.mpr
    ⟨List.mem_of_getElem? source,beq_iff_eq.mpr tagged⟩,emit⟩

def LivePins (s : Store) (w : Witness) := ∀ q ∈ w.required, Rows.Held s q.2

theorem pins_subset (scope : insideScope p fs part c w)
    (held : LivePins s w) (same : Preserves s.values t.values) (hit : applies w now) :
    assumptions s w ⊆ bindings p t now := by
  intro q old
  obtain ⟨⟨i,value⟩,active,rfl⟩ := List.mem_map.mp old
  obtain ⟨_,_,choice⟩ := (scoped_iff.mp scope).1 _ active
  have fits : i < p.slots.length :=
    (List.getElem?_eq_some_iff.mp (Producer.choice_iff.mp choice).1).choose
  have nowAt : now i = some value := applies_iff.mp hit _ active
  have named : Rows.decode t value = Rows.decode s value :=
    (Rows.Held.of_live ((held _ active).kept same)).2
  exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr fits,by simp [nowAt,named]⟩

-- On a live prefix, matching a submitted word is also exact numerically.
-- The same address reused on another branch need not mean the same thing.
theorem pin_identity {h : Hash} (live : History h t) (same : Preserves s.values t.values)
    (scope : insideScope p fs part c w) (held : LivePins s w)
    (current : ∀ i word, now i = some word → Rows.Held t word) :
    applies w now ↔ assumptions s w ⊆ bindings p t now := by
  refine ⟨pins_subset scope held same,?_⟩
  intro all
  rw [applies_iff]
  rintro ⟨i,word⟩ hit
  have obtained : (i,Rows.decode s word) ∈ bindings p t now :=
    all (List.mem_map.mpr ⟨(i,word),hit,rfl⟩)
  obtain ⟨slot,_,mapped⟩ := List.mem_filterMap.mp obtained
  obtain ⟨next,read,eq⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨rfl,value⟩ := Prod.mk.inj eq
  have old := (held _ hit).kept same
  have equal : next = word := (SharedCalc.Pooled.same live (current _ _ read) old).mpr
    (congrArg Int.ofNat value)
  exact read.trans (congrArg some equal)

-- Both coarse and split conclusions use this interface. Evidence of
-- replay comes from the independent checker, never the discovery trace.
structure Checked (p : Plan) (c : Nat) (fs : Graph) (b : Block p c fs)
    (s : Store) (w : Witness) (claim : Nat → Prop) : Prop where
  scope : insideScope p fs (indices p c fs b) c w
  cycle : Internal (indices p c fs b) w.cycle
  live : LivePins s w
  replayed : Conditional p (gates fs w) (assumptions s w) c claim

variable {back : Incidence.Links} {claim : Nat → Prop}

theorem Checked.reuse (reason : Checked p c fs b s w claim)
    (checked : valid p c fs back) (same : Preserves s.values t.values)
    (cache : retain fs (indices p c fs b) w useful prior now) :
    Conditional p ((cut checked).part b) (bindings p t now) c claim :=
  reason.replayed.reuse (gates_subset checked reason.scope reason.cycle)
    (pins_subset reason.scope reason.live same (retain_iff.mp cache).2.1)

theorem Checked.excluded (reason : Checked p c fs b s w claim)
    (checked : valid p c fs back) (same : Preserves s.values t.values)
    (cache : retain fs (indices p c fs b) w useful prior now) (blocked : ¬claim k) :
    ¬ ∃ data xs, prepare p data = some xs ∧ check p data = true ∧
      Pinned (bindings p t now) (values xs) ∧ values xs c = k :=
  pinned_exclusion (d:=cut checked) (j:=b) (Incidence.scope checked) reason.replayed
    (gates_subset checked reason.scope reason.cycle)
    (pins_subset reason.scope reason.live same (retain_iff.mp cache).2.1) blocked

-- Discovery may be incomplete or repeat work. Extract the exact
-- assumptions independently of which visits made a strict improvement.
theorem from_trace {cycle trace dirty empty}
    (legal : Legal p fs c before)
    (current : ∀ i word, before i = some word → Rows.Held s word)
    (internal : Internal (indices p c fs b) cycle)
    (source : ∀ event ∈ trace, event.factor ∈ indices p c fs b)
    (replayed :
      let w := slice fs (indices p c fs b) c dirty empty before cycle trace
      Conditional p (gates fs w) (assumptions s w) c claim) :
    let proof := slice fs (indices p c fs b) c dirty empty before cycle trace
    Checked p c fs b s proof claim ∧ (proof.required.map Prod.fst).Nodup := by
  have checked := admitted legal internal source dirty empty
  obtain ⟨matchPins,scope⟩ := Bool.and_eq_true_iff.mp checked
  have free : before c = none := by
    cases held : before c
    · rfl
    · exact absurd rfl (legal _ _ held).1
  exact ⟨⟨scope,internal,fun q hit => current q.1 q.2 (applies_iff.mp matchPins q hit),replayed⟩,
    (backward (graph:=fs) (dirty:=dirty) (empty:=empty) free internal source).2.2.1⟩

-- Each newly replayed or reused witness names the current value at
-- every required input. Retain at most one such witness per group.
abbrev Saved (p : Plan) (c : Nat) (fs : Graph) := Block p c fs × Witness

def Current (p : Plan) (c : Nat) (fs : Graph) (now : Bindings) (r : Saved p c fs) :=
  insideScope p fs (indices p c fs r.1) c r.2 ∧
  applies r.2 now ∧ (r.2.required.map Prod.fst).Nodup

def names (rs : List (Saved p c fs)) :=
  rs.flatMap (fun r => r.2.required.map Prod.fst)

private theorem owner_key {r : Saved p c fs} (fresh : Current p c fs now r)
    (hit : k ∈ r.2.required.map Prod.fst) : owner p c fs k = r.1 := by
  obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hit
  exact owner_of_required fresh.1 mem

theorem names_unique {rs : List (Saved p c fs)} (unique : (rs.map Prod.fst).Nodup)
    (fresh : ∀ r ∈ rs, Current p c fs now r) : (names rs).Nodup := by
  induction rs with
  | nil => simp [names]
  | cons r rs ih =>
    obtain ⟨apart,once⟩ := List.nodup_cons.mp unique
    have head := fresh r List.mem_cons_self
    have others (x) (member : x ∈ rs) := fresh x (List.mem_cons_of_mem _ member)
    rw [names,List.flatMap_cons,List.nodup_append]
    refine ⟨head.2.2,ih once others,?_⟩
    intro i left j right same
    subst j
    obtain ⟨q,old,mem⟩ := List.mem_flatMap.mp right
    have duplicate := (owner_key (others _ old) mem).symm.trans (owner_key head left)
    exact apart (List.mem_map.mpr ⟨q,old,duplicate⟩)

private theorem size_le {a b : List Nat} (unique : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨absent,once⟩ := List.nodup_cons.mp unique
    obtain ⟨hit,others⟩ := List.cons_subset.mp sub
    have cover : rest ⊆ b.erase i := by
      intro j member
      have diff : j ≠ i := by intro same;subst j;contradiction
      exact (List.mem_erase_of_ne diff).mpr (others member)
    have bound := ih once cover
    rw [List.length_erase_of_mem hit] at bound
    have pos := List.length_pos_of_mem hit
    simp;omega

-- Shared pins remain original wire IDs. Different components can read
-- the same pin, so count their union before subtracting irrelevant work.
def pinUnion (rs : List Witness) : Std.HashSet Nat :=
  Std.HashSet.ofList (rs.flatMap fun w => w.required.map Prod.fst)

theorem pinUnion_iff {rs k} :
    k ∈ pinUnion rs ↔ ∃ w ∈ rs, k ∈ w.required.map Prod.fst := by
  rw [pinUnion,Std.HashSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap]

private theorem pinUnion_bound {rs : List Witness} (fresh : ∀ w ∈ rs, applies w now)
    (scope : ∀ w ∈ rs, ∀ q ∈ w.required, q.1 < p.slots.length) (pool : Store) :
    (pinUnion rs).toList ⊆ (bindings p pool now).map Prod.fst := by
  intro i hit
  obtain ⟨w,member,read⟩ := pinUnion_iff.mp (Std.HashSet.mem_toList.mp hit)
  obtain ⟨q,used,rfl⟩ := List.mem_map.mp read
  have present := applies_iff.mp (fresh _ member) q used
  exact List.mem_map.mpr ⟨(q.1,Rows.decode pool q.2),List.mem_filterMap.mpr
    ⟨q.1,List.mem_range.mpr (scope _ member _ used),by simp [present]⟩,rfl⟩

private theorem union_nodup (rs : List Witness) : (pinUnion rs).toList.Nodup :=
  List.nodup_iff_pairwise_ne.mpr (Std.HashSet.distinct_toList.imp (fun pair => beq_eq_false_iff_ne.mp pair))

theorem union_accounted {rs : List Witness} (fresh : ∀ w ∈ rs, applies w now)
    (scope : ∀ w ∈ rs, ∀ q ∈ w.required, q.1 < p.slots.length) (pool : Store) :
    (pinUnion rs).size ≤ (bindings p pool now).length := by
  simpa using size_le (union_nodup rs) (pinUnion_bound fresh scope pool)

-- Count the present but unread IDs, even when two different IDs
-- carry the same integer or share one pooled address.
theorem irrelevant {rs : List Witness} (fresh : ∀ w ∈ rs, applies w now)
    (scope : ∀ w ∈ rs, ∀ q ∈ w.required, q.1 < p.slots.length) (pool : Store) :
    let ids := (bindings p pool now).map Prod.fst
    (bindings p pool now).length - (pinUnion rs).size =
      (ids.filter fun i => !(pinUnion rs).contains i).length := by
  let ids := (bindings p pool now).map Prod.fst
  let keys := pinUnion rs
  have unique : ids.Nodup := by
    have seen : ids = (List.range p.slots.length).filter (fun i => (now i).isSome) := by
      unfold ids bindings
      generalize List.range p.slots.length = is
      induction is with
      | nil => rfl
      | cons i is ih => cases hit : now i <;> simp [hit,ih]
    rw [seen]
    exact List.nodup_range.filter _
  have good : (ids.filter keys.contains).length = keys.size := by
    rw [← Std.HashSet.length_toList]
    apply Nat.le_antisymm
    · refine size_le (unique.filter _) ?_
      exact fun i hit => Std.HashSet.mem_toList.mpr (Std.HashSet.contains_iff_mem.mp
        (List.mem_filter.mp hit).2)
    · refine size_le (union_nodup rs) ?_
      exact fun i hit => List.mem_filter.mpr ⟨pinUnion_bound fresh scope pool hit,
        Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp hit)⟩
  have split := (List.filter_append_perm keys.contains ids).length_eq
  rw [List.length_append,good] at split
  change (bindings p pool now).length - keys.size =
    (ids.filter fun i => !keys.contains i).length
  have len : ids.length = (bindings p pool now).length := List.length_map _
  omega

-- The earlier sum is exact when each private wire has a unique owner.
theorem exclusive {rs : List (Saved p c fs)} (unique : (rs.map Prod.fst).Nodup)
    (fresh : ∀ r ∈ rs, Current p c fs now r) :
    (pinUnion (rs.map Prod.snd)).size = (rs.map fun r => r.2.required.length).sum := by
  have distinct : (names rs).Pairwise (fun a b => (a == b) = false) :=
    (List.nodup_iff_pairwise_ne.mp (names_unique unique fresh)).imp fun ne => beq_eq_false_iff_ne.mpr ne
  have length : (Std.HashSet.ofList (names rs)).size = (names rs).length :=
    Std.HashSet.size_ofList distinct
  simpa [names,pinUnion,List.flatMap_map,List.length_flatMap,Function.comp_def] using length

theorem accounted {rs : List (Saved p c fs)} (unique : (rs.map Prod.fst).Nodup)
    (fresh : ∀ r ∈ rs, Current p c fs now r) (pool : Store) :
    (rs.map fun r => r.2.required.length).sum ≤ (bindings p pool now).length := by
  rw [← exclusive unique fresh]
  refine union_accounted ?_ ?_ pool
  · intro w mem
    obtain ⟨r,inList,rfl⟩ := List.mem_map.mp mem
    exact (fresh _ inList).2.1
  · intro w mem q used
    obtain ⟨r,inList,rfl⟩ := List.mem_map.mp mem
    have choice := ((scoped_iff.mp (fresh _ inList).1).1 q used).2.2
    exact (List.getElem?_eq_some_iff.mp (Producer.choice_iff.mp choice).1).choose

#print axioms pinUnion_iff
#print axioms union_accounted
#print axioms irrelevant
#print axioms exclusive
#print axioms dependency_iff
#print axioms owner_of_required
#print axioms gates_subset
#print axioms pins_subset
#print axioms pin_identity
#print axioms Checked.reuse
#print axioms Checked.excluded
#print axioms from_trace
#print axioms names_unique
#print axioms accounted

/- The observation point is the completed discovery state. Normalizing
   a cover may change earlier transfers, the changed ports and when the
   trace ends. For any one reduced state there is only one emptiness
   test to perform, independently of that discovery history. -/
def crossed (a : Summary) := decide (a.hull.hi < a.hull.lo)

def anyEmpty (m : Nat) (a : Summary) [DecidablePred a.residues] :=
  crossed a || !((List.range m).any fun r => decide (a.residues r)) || a.spans.isEmpty

theorem collapsed {m : Nat} (pos : 0 < m) (a : Summary) [DecidablePred a.residues] :
    anyEmpty m (a.reduce m) = crossed (a.reduce m) := by
  rw [anyEmpty,crossed]
  by_cases empty : (a.reduce m).hull.hi < (a.reduce m).hull.lo
  · simp [empty]
  have witness := (a.endpoints m (Nat.le_of_not_gt empty)).1
  have hit := (Summary.reduce_iff pos _).mpr witness
  have bit : ((List.range m).any fun r => decide ((a.reduce m).residues r)) := by
    exact List.any_eq_true.mpr ⟨_,List.mem_range.mpr (Nat.mod_lt _ pos),decide_eq_true hit.2.2⟩
  obtain ⟨span,mem,_⟩ := hit.2.1
  have present := List.ne_nil_of_mem mem
  simp [empty,bit,present]

theorem frontier {m : Nat} (pos : 0 < m) (state : Nat → Summary)
    [∀ i, DecidablePred (state i).residues] (fs part cut dirty pins cycle trace) :
    slice fs part cut dirty (fun i => anyEmpty m ((state i).reduce m)) pins cycle trace =
    slice fs part cut dirty (fun i => crossed ((state i).reduce m)) pins cycle trace := by
  have same := funext fun i => collapsed pos (state i)
  rw [same]

theorem Checked.reduce {m p cut fs b s w} (pos : 0 < m) (a : Summary) [DecidablePred a.residues]
    (old : Checked p cut fs b s w (a.has m)) :
    Checked p cut fs b s w ((a.reduce m).has m) :=
  ⟨old.scope,old.cycle,old.live,old.replayed.reduce pos⟩

#print axioms collapsed
#print axioms frontier
#print axioms Checked.reduce
end No.Separator.Slice
