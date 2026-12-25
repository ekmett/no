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

theorem gates_subset {back} (validGraph : valid p c fs back)
    (scope : insideScope p fs (indices p c fs b) c w) (cycle : Internal (indices p c fs b) w.cycle) :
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

-- The subtraction in work.irrelevant cannot underflow. Aliased reads
-- and repeated source factors never consume a pin twice.
theorem accounted {rs : List (Saved p c fs)} (unique : (rs.map Prod.fst).Nodup)
    (fresh : ∀ r ∈ rs, Current p c fs now r) (pool : Store) :
    (rs.map fun r => r.2.required.length).sum ≤ (bindings p pool now).length := by
  have covered : names rs ⊆ (bindings p pool now).map Prod.fst := by
    intro i hit
    obtain ⟨r,mem,read⟩ := List.mem_flatMap.mp hit
    obtain ⟨q,used,rfl⟩ := List.mem_map.mp read
    have present := applies_iff.mp (fresh _ mem).2.1 q used
    have choice := ((scoped_iff.mp (fresh _ mem).1).1 q used).2.2
    have fits : q.1 < p.slots.length := (List.getElem?_eq_some_iff.mp
      (Producer.choice_iff.mp choice).1).choose
    exact List.mem_map.mpr ⟨(q.1,Rows.decode pool q.2),List.mem_filterMap.mpr
      ⟨q.1,List.mem_range.mpr fits,by simp [present]⟩,rfl⟩
  simpa [names,List.length_flatMap,Function.comp_def] using
    size_le (names_unique unique fresh) covered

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
