import Separator
import BoundaryText

/- Full reconstructed rows of a separator component. A cursor selects
   one row per component. Search must supply exact local tables, including
   evidence of exhaustion for an empty table. -/
namespace No.Separator
open Record

-- Separate the index from the assignment. An observable key may forget
-- private coordinates and therefore have several different cursors.
structure Exact (P : α → Prop) (row : ι → α) : Prop where
  sound : ∀ i, P (row i)
  complete : ∀ v, P v → ∃ i, row i = v
  unique : Function.Injective row

theorem Exact.fiber {P : Values → Prop} {row : ι → Values} (table : Exact P row)
    (key : Values → α) (k : α) :
    Exact (fun v => P v ∧ key v = k)
      (fun i : {i // key (row i) = k} => row i.val) := by
  refine ⟨fun i => ⟨table.sound i.val,i.property⟩,?_,fun _ _ h => Subtype.ext (table.unique h)⟩
  rintro v ⟨valid,eq⟩
  obtain ⟨i,rfl⟩ := table.complete v valid
  exact ⟨⟨i,eq⟩,rfl⟩

variable {p : Plan} {n : Nat} (d : Cut p n)

-- The local pins include the separator itself. Before fixing that
-- value, Part at the row's own separator value checks just the local
-- gates, slot bounds and canonical values of foreign wires.
def Row (j : Fin n) (pins : Pins) (v : Values) :=
  Part d (v d.wire) j v ∧ Pinned pins v

def inputs (j : Fin n) (s : Nat) (pins : Pins) :=
  (d.wire,s) :: pins.filter fun q => d.owner q.1 == j

theorem row_iff (j : Fin n) (s : Nat) (pins : Pins) (v : Values) :
    Row d j (inputs d j s pins) v ↔
      Part d s j v ∧ Pinned (pins.filter fun q => d.owner q.1 == j) v := by
  simp only [Row,Part,inputs,Pinned.cons]
  grind

variable {d} {j : Fin n} {row : ι → Values}

-- Pins are keyed by original wire, independently of the order of edits.
theorem Exact.reorder {before after}
    (table : Exact (Row d j before) row)
    (same : ∀ q, q ∈ before ↔ q ∈ after) :
    Exact (Row d j after) row := by
  have eq : Row d j before = Row d j after := by
    funext v
    simp [Row,Pinned,same]
  rwa [← eq]

-- Other components can add, change or drop pins. This table is reused
-- verbatim, with the same assignment at every index.
theorem Exact.unaffected {s before after}
    (table : Exact (Row d j (inputs d j s before)) row)
    (same : ∀ q, d.owner q.1 = j → (q ∈ before ↔ q ∈ after)) :
    Exact (Row d j (inputs d j s after)) row := by
  apply table.reorder
  intro q
  simp only [inputs,List.mem_cons,List.mem_filter,beq_iff_eq]
  grind

-- Replacing a fixed set of pins leaves each stored private coordinate
-- untouched. A gate needs rechecking only if one of its reads changed.
def revise (pins : Pins) (now v : Values) : Values :=
  fun i => if i ∈ pins.map Prod.fst then now i else v i

-- A comparison may depend on two changed pins at once. State its
-- implication just on the supported values of its two input ports.
-- Arithmetic gates keep all their old pins.
inductive GateReview (p : Plan) (gs : List Gate) (before after : Pins)
    (old : Values) (g : Gate) : Prop
  | unchanged : (∀ q ∈ before, q.1 ∈ g.reads → q ∈ after) →
      GateReview p gs before after old g
  | compare {x y : Nat} {left right : Nat → Prop} :
      g.reads = [x,y] → Conditional p gs after x left → Conditional p gs after y right →
      (∀ v : Values, left (v x) → right (v y) → g.holds v → g.holds (revise before old v)) →
      GateReview p gs before after old g

-- Conditional exclusion at one original separator value. An edit
-- can add a pin or tighten an inequality at every read of a changed
-- pin. The two inequalities from a bounded interval obey the same rule.
inductive Narrower (d : Cut p n) (j : Fin n) : Pins → Pins → Prop
  | extend {before after} : before ⊆ after → Narrower d j before after
  | bound {pins i x y} : d.owner i = j → d.wire ≠ i →
      p.slots[i]? = some none → x < 2^p.width → (∀ q ∈ pins, q.1 ≠ i) →
      (∀ g ∈ d.part j, i ∈ g.reads → ∃ k, k ≠ i ∧
        ((x ≤ y ∧ (g = .le i k ∨ g = .lt i k)) ∨
         (y ≤ x ∧ (g = .le k i ∨ g = .lt k i)))) →
      Narrower d j ((i,x)::pins) ((i,y)::pins)
  | checked {before after old} : before.map Prod.fst ⊆ after.map Prod.fst →
      Pinned before old →
      (∀ q ∈ before, q ∉ after → d.owner q.1 = j ∧ d.wire ≠ q.1 ∧
        p.slots[q.1]? = some none ∧ q.2 < 2^p.width) →
      (∀ g ∈ d.part j, GateReview p (d.part j) before after old g) →
      Narrower d j before after
  | trans {a b c} : Narrower d j a b → Narrower d j b c → Narrower d j a c

theorem Narrower.fields {before after} (edit : Narrower d j before after) :
    before.map Prod.fst ⊆ after.map Prod.fst := by
  induction edit with
  | extend added => exact List.map_subset _ added
  | bound => simp
  | checked fields _ _ _ => exact fields
  | trans _ _ left right => exact left.trans right

theorem Narrower.restore {before after} (edit : Narrower d j before after)
    {v} (now : Row d j after v) :
    ∃ w, Row d j before w ∧ w d.wire = v d.wire ∧
      ∀ k ∉ after.map Prod.fst, w k = v k := by
  induction edit generalizing v with
  | extend add =>
    exact ⟨v,⟨now.1,fun q h => now.2 q (add h)⟩,rfl,fun _ _ => rfl⟩
  | trans _ move left right =>
    obtain ⟨u,hu,h,eq⟩ := right now
    obtain ⟨w,hw,k,prev⟩ := left hu
    exact ⟨w,hw,k.trans h,fun i hi => (prev i (fun mem => hi (move.fields mem))).trans (eq i hi)⟩
  | @checked before after old fields prior owned gates =>
    obtain ⟨⟨fits,_,ok,inside⟩,fixed⟩ := now
    let w := revise before old v
    have hit : Pinned before w := by
      intro q h
      simpa [w,revise,List.mem_map_of_mem h] using prior q h
    have moved {k} (ne : w k ≠ v k) :
        d.owner k = j ∧ d.wire ≠ k ∧ p.slots[k]? = some none ∧ w k < 2^p.width := by
      by_cases h : k ∈ before.map Prod.fst
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
        rw [hit q hq]
        exact owned q hq (fun later => ne ((hit q hq).trans (fixed q later).symm))
      · exact (ne (by simp [w,revise,h])).elim
    have boundary : w d.wire = v d.wire := by
      exact Classical.byContradiction fun bad => (moved bad).2.1 rfl
    refine ⟨w,⟨⟨?_,rfl,?_,?_⟩,hit⟩,boundary,?_⟩
    · intro k
      by_cases h : w k = v k
      · rw [h]; exact fits k
      exact ⟨(moved h).2.2.2,fun missing => (missing (moved h).2.2.1).elim⟩
    · intro g hg
      cases gates g hg with
      | unchanged no =>
        apply (congr_gate g ?_).mpr (ok g hg)
        intro k read
        by_cases h : k ∈ before.map Prod.fst
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
          exact (hit q hq).trans (fixed q (no q hq read)).symm
        · simp [w,revise,h]
      | compare _ left right restore =>
        exact restore v (left v fits ok fixed) (right v fits ok fixed) (ok g hg)
    · funext k
      by_cases h : w k = v k
      · simpa [restrict,h] using congrFun inside k
      simp [restrict,(moved h).1]
    · intro k outside
      have fresh : k ∉ before.map Prod.fst := fun h => outside (fields h)
      simp [w,revise,fresh]
  | @bound pins i x y own apart slot bound fresh read =>
    obtain ⟨⟨fits,_,ok,inside⟩,fixed⟩ := now
    obtain ⟨hit,rest⟩ := Pinned.cons.mp fixed
    have same : ∀ k, k ≠ i → replace v i x k = v k := fun k ne => by simp [replace,ne]
    refine ⟨replace v i x,⟨⟨?_,rfl,?_,?_⟩,Pinned.cons.mpr ⟨by simp [replace],?_⟩⟩,same _ apart,
      fun k absent => same k (by rintro rfl; simp at absent)⟩
    · intro k
      by_cases e : k = i
      · subst k; simp [replace,slot,bound]
      · rw [same k e]; exact fits k
    · intro g mem
      have valid := ok g mem
      by_cases h : i ∈ g.reads
      · obtain ⟨k,ne,⟨dir,rfl|rfl⟩|⟨dir,rfl|rfl⟩⟩ := read g mem h <;>
          simp [Gate.holds,replace,ne,hit] at valid ⊢ <;> omega
      exact (congr_gate g (fun k hk => same k (by rintro rfl; exact h hk))).mpr valid
    · funext k
      by_cases e : k = i
      · subst k; simp [restrict,own]
      · simpa [restrict,replace,e] using congrFun inside k
    · exact fun q h => (same _ (fresh q h)).trans (rest q h)

-- Only a complete table with no rows supplies the contradiction.
-- A stored row with no private columns still has an index.
theorem Exact.narrow_empty {before after} {empty : Fin 0 → Values}
    (table : Exact (Row d j before) empty) (edit : Narrower d j before after) :
    Exact (Row d j after) empty := by
  refine ⟨fun i => Fin.elim0 i,?_,table.unique⟩
  intro v now
  obtain ⟨w,h,_⟩ := edit.restore now
  obtain ⟨i,_⟩ := table.complete w h
  exact Fin.elim0 i

def passes (gs : List Gate) (pins : Pins) (now v : Values) :=
  ∀ g ∈ gs, (∃ i ∈ g.reads, revise pins now v i ≠ v i) → g.holds (revise pins now v)

-- Only the ports of the affected gates need to be available. The
-- separator value, pins, constants and stored columns can supply them.
theorem passes_reads {gs pins now v} (seen : Values)
    (read : ∀ g ∈ gs, (∃ i ∈ g.reads, revise pins now v i ≠ v i) →
      ∀ k ∈ g.reads, seen k = revise pins now v k) :
    passes gs pins now v ↔
      ∀ g ∈ gs, (∃ i ∈ g.reads, revise pins now v i ≠ v i) → g.holds seen :=
  ⟨fun h g hg touch => (congr_gate g (read g hg touch)).mpr (h g hg touch),
   fun h g hg touch => (congr_gate g (read g hg touch)).mp (h g hg touch)⟩

theorem Exact.filter {before after} (old : Exact (Row d j before) row)
    (edit : Narrower d j before after) (same : after.map Prod.fst ⊆ before.map Prod.fst)
    {now : Values} (fixed : Pinned after now)
    (owned : ∀ i ∈ after.map Prod.fst,
      (d.owner i = j ∨ i = d.wire) ∧ p.slots[i]? = some none ∧ now i < 2^p.width) :
    Exact (Row d j after)
      (fun i : {i // passes (d.part j) after now (row i)} => revise after now (row i.val)) := by
  constructor
  · intro i
    obtain ⟨⟨fits,_,valid,inside⟩,_⟩ := old.sound i.val
    refine ⟨⟨?_,rfl,?_,?_⟩,?_⟩
    · intro k
      by_cases h : k ∈ after.map Prod.fst
      · obtain ⟨_,slot,bound⟩ := owned k h
        simp [revise,h,slot,bound]
      simpa [revise,h] using fits k
    · intro g hg
      by_cases touched : ∃ k ∈ g.reads, revise after now (row i.val) k ≠ row i.val k
      · exact i.property g hg touched
      exact (congr_gate g (fun k h => Classical.byContradiction
        (fun ne => touched ⟨k,h,ne⟩))).mpr (valid g hg)
    · funext k
      by_cases h : k ∈ after.map Prod.fst
      · rcases (owned k h).1 with e|e <;> simp [restrict,e]
      simpa [restrict,revise,h] using congrFun inside k
    · intro q h
      simpa [revise,List.mem_map_of_mem h] using fixed q h
  · intro v current
    obtain ⟨w,prior,_,unchanged⟩ := edit.restore current
    obtain ⟨i,rfl⟩ := old.complete w prior
    have eq : revise after now (row i) = v := by
      funext k
      unfold revise
      split
      · next h =>
        obtain ⟨q,member,rfl⟩ := List.mem_map.mp h
        exact (fixed q member).trans (current.2 q member).symm
      · exact unchanged k ‹_›
    refine ⟨⟨i,?_⟩,eq⟩
    intro g hg _
    rw [eq]
    exact current.1.2.2.1 g hg
  · intro i k equal
    apply Subtype.ext
    apply old.unique
    funext x
    by_cases h : x ∈ after.map Prod.fst
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (same h)
      exact ((old.sound i.val).2 q hq).trans ((old.sound k.val).2 q hq).symm
    simpa [revise,h] using congrFun equal x

-- A newly fixed coordinate is already stored in the previous table.
-- The old address is a column offset. The pin recovered from that
-- address always names the original wire.
namespace Column

def remove {α : Type} (xs : List α) (i : Nat) :=
  match xs.getLast? with
  | none => []
  | some tail => xs.dropLast.set i tail

theorem remove_map {α β : Type} (xs : List α) (v : α → β) (i : Nat) :
    remove (xs.map v) i = (remove xs i).map v := by
  cases last : xs.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp last,remove]
  | some k => simp [remove,last]

theorem retained {xs : List Nat} {i k x : Nat}
    (atSlot : xs[i]? = some k) (different : x ≠ k) (present : x ∈ xs) :
    x ∈ remove xs i := by
  cases last : xs.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp last] at present
  | some endValue =>
    obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp only [remove,last,List.dropLast_concat]
    by_cases inside : i < ys.length
    · rw [List.getElem?_append_left inside] at atSlot
      rcases List.mem_append.mp present with prior | final
      · obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp prior
        have ne : i ≠ j := by rintro rfl; exact different (Option.some.inj (found.symm.trans atSlot))
        exact List.mem_iff_getElem?.mpr ⟨j,by rwa [List.getElem?_set_ne ne]⟩
      · obtain rfl := List.mem_singleton.mp final
        exact List.mem_set inside _
    · rw [List.set_eq_of_length_le (Nat.le_of_not_gt inside)]
      have eq : i = ys.length := by
        obtain ⟨this,_⟩ := List.getElem?_eq_some_iff.mp atSlot
        simp at this
        omega
      subst i
      simpa [different,show endValue = k by simpa using atSlot] using present

def layout : List Nat → Pins → Option (List Nat × Pins)
  | ids, [] => some (ids,[])
  | ids, (i,x)::rest => do
    let k ← ids[i]?
    let (keep,pins) ← layout (remove ids i) rest
    return (keep,(k,x)::pins)

def restrictRow {α : Type} [DecidableEq α] : List α → List (Nat × α) → Option (List α)
  | xs, [] => some xs
  | xs, (i,x)::rest =>
    if xs[i]? = some x then restrictRow (remove xs i) rest else none

theorem layout_keeps {ids edits keep extra} (ok : layout ids edits = some (keep,extra))
    {x : Nat} (mem : x ∈ ids) (fresh : x ∉ extra.map Prod.fst) : x ∈ keep := by
  induction edits generalizing ids extra with
  | nil => cases ok; exact mem
  | cons e es ih =>
    rcases e with ⟨i,n⟩
    simp [layout,Option.bind_eq_some_iff] at ok
    obtain ⟨k,slot,_,pins,rest,rfl,rfl⟩ := ok
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    exact ih rest (retained slot fresh.1 mem) fresh.2

-- Reading offsets in descending order binds every test to its source
-- address even after a later physical column has filled a vacated slot.
theorem layout_original {ids edits keep extra} (ok : layout ids edits = some (keep,extra))
    (descending : edits.Pairwise (fun a b => b.1 < a.1)) (k x : Nat) :
    (k,x) ∈ extra ↔ ∃ i, (i,x) ∈ edits ∧ ids[i]? = some k := by
  induction edits generalizing ids extra with
  | nil => cases ok; simp
  | cons e es ih =>
    rcases e with ⟨i,n⟩
    simp [layout,Option.bind_eq_some_iff] at ok
    obtain ⟨a,slot,_,pins,rest,rfl,rfl⟩ := ok
    obtain ⟨earlier,down⟩ := List.pairwise_cons.mp descending
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp slot
    have same (m) (hit : (m,x) ∈ es) : (remove ids i)[m]? = ids[m]? := by
      have lt : m < i := earlier _ hit
      have nonempty : ids ≠ [] := by rintro rfl; simp at inside
      rw [remove,List.getLast?_eq_some_getLast nonempty]
      exact (List.getElem?_set_ne (Nat.ne_of_gt lt)).trans
        (by rw [List.getElem?_dropLast,if_pos (by omega)])
    rw [List.mem_cons,ih rest down]
    constructor
    · rintro (eq|⟨m,hit,found⟩)
      · cases eq
        exact ⟨_,List.mem_cons_self,slot⟩
      exact ⟨m,List.mem_cons_of_mem _ hit,by rwa [← same m hit]⟩
    · rintro ⟨m,mem,found⟩
      rcases List.mem_cons.mp mem with eq|hit
      · cases eq
        exact .inl (by simp [Option.some.inj (found.symm.trans slot)])
      exact .inr ⟨m,hit,by rwa [same m hit]⟩

#print axioms layout_original

theorem restrict_iff {ids edits keep extra} (ok : layout ids edits = some (keep,extra))
    (v : Values) (data : List Nat) :
    restrictRow (ids.map v) edits = some data ↔ Pinned extra v ∧ data = keep.map v := by
  induction edits generalizing ids extra with
  | nil => cases ok; simp [restrictRow,Pinned,eq_comm]
  | cons e es ih =>
    rcases e with ⟨i,n⟩
    simp [layout,Option.bind_eq_some_iff] at ok
    obtain ⟨k,slot,_,pins,rest,rfl,rfl⟩ := ok
    by_cases h : v k = n <;>
      simp [restrictRow,List.getElem?_map,slot,remove_map,h,Pinned.cons,ih rest]

end Column

-- Apply the new pin tests after any tightening of old guards. The
-- compact table may have zero columns and a successful empty tuple.
theorem Exact.fix {before after extra ids edits keep}
    (table : Exact (Row d j before) row)
    (more : ∀ q, q ∈ after ↔ q ∈ before ∨ q ∈ extra)
    (plan : Column.layout ids edits = some (keep,extra)) :
    Exact (Row d j after) (fun i : {k // (Column.restrictRow (ids.map (row k)) edits).isSome} =>
      row i.val) := by
  have pass (v : Values) : (Column.restrictRow (ids.map v) edits).isSome ↔ Pinned extra v := by
    simp [Option.isSome_iff_exists,Column.restrict_iff plan]
  constructor
  · intro i
    obtain ⟨valid,old⟩ := table.sound i.val
    exact ⟨valid,fun q h => ((more q).mp h).elim (old q) ((pass _).mp i.property q)⟩
  · rintro v ⟨valid,all⟩
    obtain ⟨i,rfl⟩ := table.complete v ⟨valid,fun q h => all q ((more q).mpr (.inl h))⟩
    exact ⟨⟨i,(pass _).mpr fun q h => all q ((more q).mpr (.inr h))⟩,rfl⟩
  · exact fun _ _ h => Subtype.ext (table.unique h)

-- Tightening an old bound can change the live value printed at a
-- pinned port. The table contains no such column, so the added pin
-- tests still inspect the original tuple after guard filtering.
theorem Exact.tighten_fix {before bounds after extra ids edits keep now}
    (old : Exact (Row d j before) row)
    (edit : Narrower d j before bounds)
    (same : bounds.map Prod.fst ⊆ before.map Prod.fst) (fixed : Pinned bounds now)
    (owned : ∀ k ∈ bounds.map Prod.fst,
      (d.owner k = j ∨ k = d.wire) ∧ p.slots[k]? = some none ∧ now k < 2^p.width)
    (free : ∀ k ∈ ids, k ∉ before.map Prod.fst)
    (added : ∀ q, q ∈ after ↔ q ∈ bounds ∨ q ∈ extra)
    (plan : Column.layout ids edits = some (keep,extra)) :
    Exact (Row d j after) (fun i : {c : {k // passes (d.part j) bounds now (row k)} //
      (Column.restrictRow (ids.map (row c.val)) edits).isSome} =>
      revise bounds now (row i.val.val)) := by
  have untouched (v : Values) : ids.map (revise bounds now v) = ids.map v := by
    apply List.map_inj_left.mpr
    intro k h
    exact if_neg (fun hit => free k h (same hit))
  let pass := {k // passes (d.part j) bounds now (row k)}
  let holds (bound : Values → Values) (i : pass) :=
    (Column.restrictRow (ids.map (bound (row i.val))) edits).isSome = true
  have eq : holds id = holds (revise bounds now) := by
    funext i
    simp only [holds,id,untouched]
  let exactRows (p : pass → Prop) := Exact (Row d j after)
    (fun i : Subtype p => revise bounds now (row i.val.val))
  change exactRows (holds id)
  rw [eq]
  exact (old.filter edit same fixed owned).fix added plan

#print axioms Exact.tighten_fix

#print axioms Column.layout_keeps
#print axioms Column.restrict_iff
#print axioms Exact.fix

-- With at most one surviving cursor, all complete traversals
-- agree as lists. No stability of the solver's branching order is needed.
theorem Exact.order {P : α → Prop} {xs : ι → α} (t : Exact P xs)
    (single : ∀ i k, (i : ι) = k)
    {n m} {a : Fin n → α} {b : Fin m → α} (l : Exact P a) (r : Exact P b) :
    List.ofFn a = List.ofFn b := by
  have unique {x y} (hx : P x) (hy : P y) : x = y := by
    obtain ⟨i,rfl⟩ := t.complete x hx
    obtain ⟨k,rfl⟩ := t.complete y hy
    rw [single i k]
  have small {k} {v : Fin k → α} (ok : Exact P v) : k ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have same : (⟨0,by omega⟩ : Fin k) = ⟨1,by omega⟩ :=
      ok.unique (unique (ok.sound _) (ok.sound _))
    exact Nat.zero_ne_one (congrArg Fin.val same)
  cases n with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      obtain ⟨i,_⟩ := l.complete _ (r.sound 0)
      exact Fin.elim0 i
  | succ n =>
    cases m with
    | zero =>
      obtain ⟨i,_⟩ := r.complete _ (l.sound 0)
      exact Fin.elim0 i
    | succ m =>
      have := small l
      have := small r
      have eq : m = n := by omega
      subst m
      exact congrArg List.ofFn (funext fun i => unique (l.sound i) (r.sound i))

private theorem Row.repin {pins i a x y v}
    (old : Row d j ((i,x)::pins) v)
    (port : d.owner i = j ∨ i = d.wire) (slot : p.slots[i]? = some none)
    (fresh : ∀ q ∈ pins, q.1 ≠ i)
    (guards : Guarded p (d.part j) pins i a) (bound : y < 2^p.width)
    (same : Reads (d.part j) i → a.observe x = a.observe y) :
    Row d j ((i,y)::pins) (replace v i y) ∧ replace (replace v i y) i x = v := by
  obtain ⟨⟨fits,_,ok,inside⟩,fixed⟩ := old
  obtain ⟨fit,valid,updated,back⟩ := guards.repin slot fresh bound same fits ok fixed
  refine ⟨⟨⟨fit,rfl,valid,?_⟩,updated⟩,back⟩
  funext k
  by_cases eq : k = i
  · subst k
    rcases port with h | h <;> simp [restrict,h]
  · simpa [restrict,replace,eq] using congrFun inside k

-- Restoring the live value at every cursor is reversible. Both coverage
-- and multiplicity survive, even when the old table was empty.
theorem Exact.repin {pins i a x y}
    (table : Exact (Row d j ((i,x)::pins)) row)
    (port : d.owner i = j ∨ i = d.wire) (slot : p.slots[i]? = some none)
    (fresh : ∀ q ∈ pins, q.1 ≠ i)
    (guards : Guarded p (d.part j) pins i a)
    (old : x < 2^p.width) (new : y < 2^p.width)
    (same : Reads (d.part j) i → a.observe x = a.observe y) :
    Exact (Row d j ((i,y)::pins)) (fun r => replace (row r) i y) := by
  have forth := fun r => Row.repin (table.sound r) port slot fresh guards new same
  refine ⟨fun r => (forth r).1,?_,?_⟩
  · intro v valid
    obtain ⟨back,inverse⟩ := Row.repin valid port slot fresh guards old (fun h => (same h).symm)
    obtain ⟨r,hr⟩ := table.complete _ back
    exact ⟨r,by rw [hr,inverse]⟩
  · intro r t equal
    apply table.unique
    exact (forth r).2.symm.trans ((congrArg (fun v => replace v i x) equal).trans (forth t).2)

-- In particular, a guard parameter stored at a clamped representative
-- can be restored to its original wire in every retained assignment.
theorem Exact.restore {pins s i a y}
    (table : Exact (Row d j (inputs d j s ((i,Interval.observe a y)::pins))) row)
    (own : d.owner i = j) (apart : d.wire ≠ i) (slot : p.slots[i]? = some none)
    (fresh : ∀ q ∈ pins, q.1 ≠ i)
    (guards : Guarded p (d.part j) (inputs d j s pins) i a)
    (valid : a.lo ≤ a.hi) (low : a.lo < 2^p.width) (bound : y < 2^p.width) :
    Exact (Row d j (inputs d j s ((i,y)::pins))) (fun r => replace (row r) i y) := by
  have order : ∀ z q, q ∈ inputs d j s ((i,z)::pins) ↔ q ∈ (i,z)::inputs d j s pins := by
    intro z q
    simp [inputs,own]
    grind
  have clean : ∀ q ∈ inputs d j s pins, q.1 ≠ i := by
    intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact apart
    · exact fresh q (List.mem_filter.mp h).1
  have restored := (table.reorder (order _)).repin (.inl own) slot clean guards
    (a.observe_fits low bound) bound (fun _ => a.observe_idem valid y)
  exact restored.reorder (fun q => (order y q).symm)

-- A disconnected component can reuse its private choices at a new cut.
theorem Exact.disconnected {pins x y}
    (table : Exact (Row d j (inputs d j x pins)) row)
    (slot : p.slots[d.wire]? = some none) (fresh : ∀ q ∈ pins, q.1 ≠ d.wire)
    (absent : ¬ Reads (d.part j) d.wire)
    (old : x < 2^p.width) (new : y < 2^p.width) :
    Exact (Row d j (inputs d j y pins)) (fun r => replace (row r) d.wire y) := by
  apply table.repin (a := ⟨0,2^p.width-1⟩) (.inr rfl) slot _ _ old new
  · exact fun h => (absent h).elim
  · exact fun q h => fresh q (List.mem_filter.mp h).1
  · exact fun g hg read => (absent ⟨g,hg,read⟩).elim

-- An empty table kills the product. A successful component without
-- private choices supplies a single empty row and no choice of index.
abbrev Cursor (counts : Fin n → Nat) := ∀ k, Fin (counts k)

theorem Cursor.nonempty (counts : Fin n → Nat) :
    Nonempty (Cursor counts) ↔ ∀ k, 0 < counts k := by
  constructor
  · rintro ⟨c⟩ k
    exact Nat.zero_lt_of_lt (c k).isLt
  · exact fun h => ⟨fun k => ⟨0,h k⟩⟩

theorem Cursor.ext {counts : Fin n → Nat} {c e : Cursor counts}
    (same : ∀ k, 1 < counts k → c k = e k) : c = e := by
  funext k
  by_cases h : 1 < counts k
  · exact same k h
  · apply Fin.ext
    omega

def Checked (p : Plan) (pins : Pins) (v : Values) :=
  (∃ data xs, prepare p data = some xs ∧ check p data = true ∧ v = values xs) ∧ Pinned pins v

-- Each row stores only its choice columns. For a valid storage layout,
-- every omitted wire is fixed or can be read from the defining gates
-- in dependency order. Physical wire order need not be this order.
-- Natural subtraction x-y=z is emitted as the gate z+y=x.
def Reconstructible (p : Plan) (ids : List Nat) :=
  ∃ ds : List AffineTape.Def, AffineTape.Ordered ds ∧
    (∀ d ∈ ds, d.gate ∈ p.gates ∨ d.op = .add ∧ Gate.add d.z d.y d.x ∈ p.gates) ∧
    ∀ i, p.slots[i]? = some none → i ∉ ds.map AffineTape.Def.z → i ∈ ids

-- For local rows, only gates reading a differing wire are needed. The
-- common plan can therefore justify each piece without a second layout.
private theorem determined {ds : List AffineTape.Def} {gs : List Gate} {v w : Values}
    (order : AffineTape.Ordered ds)
    (gates : ∀ d ∈ ds, d.gate ∈ gs ∨ d.op = .add ∧ Gate.add d.z d.y d.x ∈ gs)
    (checked : ∀ g ∈ gs, ∀ i ∈ g.reads, v i ≠ w i → g.holds v ∧ g.holds w)
    (same : AffineTape.Boundary ds w v) : v = w := by
  induction ds with
  | nil => exact funext fun i => same i (by simp)
  | cons d ds ih =>
    obtain ⟨_,x,y,tail⟩ := order
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp gates
    apply ih tail rest
    intro i hi
    by_cases eq : i = d.z
    · subst i
      by_cases ne : v d.z = w d.z
      · exact ne
      rcases first with forward | ⟨_,sub⟩
      · have read : d.z ∈ d.gate.reads := by
          cases h : d.op <;> simp [AffineTape.Def.gate,h,Gate.reads]
        obtain ⟨l,r⟩ := checked _ forward _ read ne
        rw [(d.holds v).mp l,(d.holds w).mp r]
        simp [AffineTape.Def.result,same _ x,same _ y]
      · obtain ⟨l,r⟩ := checked _ sub _ (by simp [Gate.reads]) ne
        change v d.z + v d.y = v d.x at l
        rw [same _ x,same _ y] at l
        exact Nat.add_right_cancel (l.trans r.symm)
    · exact same i (by simp [eq,hi])

theorem Reconstructible.unique {ids v w} (layout : Reconstructible p ids)
    (fv : Fits p v) (fw : Fits p w) (stored : ∀ i ∈ ids, v i = w i)
    (checked : ∀ g ∈ p.gates, ∀ i ∈ g.reads, v i ≠ w i → g.holds v ∧ g.holds w) :
    v = w := by
  obtain ⟨_,order,gates,cover⟩ := layout
  apply determined order gates checked
  intro i hi
  by_cases slot : p.slots[i]? = some none
  · exact stored i (cover i slot hi)
  · exact ((fv i).2 slot).trans ((fw i).2 slot).symm

private theorem Exact.columns {P : Values → Prop} (table : Exact P row) (ids : List Nat)
    (separate : ∀ v w, P v → P w → (∀ i ∈ ids, v i = w i) → v = w) :
    Exact (fun data => ∃ v, P v ∧ ids.map v = data) (fun i => ids.map (row i)) := by
  refine ⟨fun i => ⟨row i,table.sound i,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,valid,rfl⟩
    obtain ⟨i,rfl⟩ := table.complete v valid
    exact ⟨i,rfl⟩
  · intro i k eq
    exact table.unique (separate _ _ (table.sound i) (table.sound k) (List.map_inj_left.mp eq))

-- The separator and the supplied pins are fixed at this table. Other
-- components' private coordinates are canonically zero after restriction.
theorem Exact.store_part {s pins allIds} (table : Exact (Row d j (inputs d j s pins)) row)
    (layout : Reconstructible p allIds) (ids : List Nat)
    (keep : ∀ i ∈ allIds, d.owner i = j → i ≠ d.wire → i ∉ pins.map Prod.fst → i ∈ ids) :
    Exact (fun data => ∃ v, Row d j (inputs d j s pins) v ∧ ids.map v = data)
      (fun i => ids.map (row i)) := by
  apply table.columns
  intro v w pv pw same
  obtain ⟨⟨fv,sv,okv,rv⟩,fixedV⟩ := (row_iff d j s pins v).mp pv
  obtain ⟨⟨fw,sw,okw,rw⟩,fixedW⟩ := (row_iff d j s pins w).mp pw
  have localId (i : Nat) (ne : v i ≠ w i) :
      d.owner i = j ∧ i ≠ d.wire ∧ p.slots[i]? = some none := by
    have cut : i ≠ d.wire := by rintro rfl; exact ne (sv.trans sw.symm)
    have slot : p.slots[i]? = some none := by
      apply Classical.byContradiction
      intro fixed
      exact ne (((fv i).2 fixed).trans ((fw i).2 fixed).symm)
    refine ⟨?_,cut,slot⟩
    apply Classical.byContradiction
    intro other
    apply ne
    rw [← congrFun rv i,← congrFun rw i]
    simp [restrict,slot,cut,other]
  apply layout.unique fv fw
  · intro i stored
    apply Classical.byContradiction
    intro ne
    obtain ⟨owner,cut,_⟩ := localId i ne
    apply ne
    apply same i (keep i stored owner cut ?_)
    intro pinned
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp pinned
    have held : q ∈ pins.filter (fun q => d.owner q.1 == j) := by simp [hq,owner]
    exact ne ((fixedV q held).trans (fixedW q held).symm)
  · intro g hg i hi ne
    obtain ⟨owner,cut,slot⟩ := localId i ne
    obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp (d.cover.mem_iff.mpr hg)
    have here := d.ports k g mem i hi
    have eq : k = j := by grind
    subst k
    exact ⟨okv g mem,okw g mem⟩

-- Every original hidden choice that was needed before the edit is
-- either fixed by a new pin or preserved in the new physical layout.
theorem Exact.fixed_columns {s before after extra allIds ids edits keep}
    (table : Exact (Row d j (inputs d j s before)) row)
    (added : ∀ q, q ∈ after ↔ q ∈ before ∨ q ∈ extra)
    (localPins : ∀ q ∈ extra, d.owner q.1 = j)
    (plan : Column.layout ids edits = some (keep,extra))
    (layout : Reconstructible p allIds)
    (stored : ∀ i ∈ allIds, d.owner i = j → i ≠ d.wire → i ∉ before.map Prod.fst → i ∈ ids) :
    Exact (fun data => ∃ v, Row d j (inputs d j s after) v ∧ keep.map v = data)
      (fun i : {k // (Column.restrictRow (ids.map (row k)) edits).isSome} =>
        keep.map (row i.val)) := by
  have more (q) :
      q ∈ inputs d j s after ↔ q ∈ inputs d j s before ∨ q ∈ extra := by
    simp only [inputs,List.mem_cons,List.mem_filter,beq_iff_eq,added]
    grind
  apply (table.fix more plan).store_part layout keep
  intro i all owned free unpinned
  apply Column.layout_keeps plan
  · apply stored _ all owned free
    intro hit
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hit
    exact unpinned (List.mem_map_of_mem ((added q).mpr (.inl mem)))
  · intro hit
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hit
    exact unpinned (List.mem_map_of_mem ((added q).mpr (.inr mem)))

#print axioms Exact.fixed_columns

-- Once the choices of all pieces are gathered, the separator is only
-- supplied if it is itself a choice. A computed separator must also be
-- derived. Every full variable record goes through the existing checker.
def Reading (p : Plan) (pins : Pins) (ids data full : List Nat) :=
  ∃ xs, prepare p full = some xs ∧ check p full = true ∧
    Pinned pins (values xs) ∧ ids.map (values xs) = data

private theorem same_record {pins v w} {ids : List Nat}
    (layout : Reconstructible p ids)
    (pv : Checked p pins v) (pw : Checked p pins w)
    (agree : ∀ i ∈ ids, v i = w i) : v = w := by
  have scope : Scoped p := by
    obtain ⟨_,_,ready,_,_⟩ := pv.1
    obtain ⟨bind,_,addresses⟩ := prepare_iff.mp ready
    simpa [Scoped,bind.width] using addresses
  obtain ⟨fv,okv⟩ := (checked_iff scope v).mp pv.1
  obtain ⟨fw,okw⟩ := (checked_iff scope w).mp pw.1
  exact layout.unique fv fw agree (fun g hg _ _ _ => ⟨okv g hg,okw g hg⟩)

theorem Reading.unique {ids pins data full other}
    (layout : Reconstructible p ids)
    (a : Reading p pins ids data full) (b : Reading p pins ids data other) :
    full = other := by
  obtain ⟨xs,ready,ok,fixed,packed⟩ := a
  obtain ⟨ys,ready',ok',fixed',packed'⟩ := b
  have same := same_record layout
    ⟨⟨_,_,ready,ok,rfl⟩,fixed⟩ ⟨⟨_,_,ready',ok',rfl⟩,fixed'⟩
    (List.map_inj_left.mp (packed.trans packed'.symm))
  exact Boundary.inputs_eq (prepare_iff.mp ready).1 (prepare_iff.mp ready').1
    (fun i _ => congrFun same i)

theorem Exact.store {pins} (table : Exact (Checked p pins) row)
    (ids : List Nat) (layout : Reconstructible p ids) :
    Exact (fun data => ∃ full, Reading p pins ids data full)
      (fun i => ids.map (row i)) := by
  have eq : (fun data => ∃ full, Reading p pins ids data full) =
      (fun data => ∃ v, Checked p pins v ∧ ids.map v = data) := by
    funext data
    apply propext
    constructor
    · rintro ⟨full,xs,ready,ok,fixed,packed⟩
      exact ⟨_,⟨⟨_,_,ready,ok,rfl⟩,fixed⟩,packed⟩
    · rintro ⟨v,⟨⟨full,xs,ready,ok,rfl⟩,fixed⟩,packed⟩
      exact ⟨full,xs,ready,ok,fixed,packed⟩
  rw [eq]
  exact table.columns ids (fun _ _ => same_record layout)

variable (d)

theorem join_exact (scope : Scoped p) {s pins} {counts : Fin n → Nat}
    (rows : ∀ k, Fin (counts k) → Values)
    (tables : ∀ k, Exact (Row d k (inputs d k s pins)) (rows k)) :
    Exact (fun v => Checked p pins v ∧ v d.wire = s)
      (fun c : Cursor counts => join d fun k => rows k (c k)) := by
  have valid := fun (c : Cursor counts) k =>
    (row_iff d k s pins _).mp ((tables k).sound (c k))
  have parts := fun (c : Cursor counts) k => (valid c k).1
  constructor
  · intro c
    refine ⟨⟨check_join d scope (parts c),?_⟩,(assemble d (parts c)).2.1⟩
    intro q hq
    exact (valid c (d.owner q.1)).2 q (by simp [hq])
  · rintro v ⟨⟨checked,fixed⟩,rfl⟩
    obtain ⟨fits,ok⟩ := (checked_iff scope _).mp checked
    have each : ∀ k, ∃ r, rows k r = restrict d v k := by
      intro k
      apply (tables k).complete
      apply (row_iff d k _ _ _).mpr
      refine ⟨split d fits ok k,?_⟩
      intro q hq
      obtain ⟨member,owner⟩ := List.mem_filter.mp hq
      simpa [restrict,beq_iff_eq.mp owner] using fixed q member
    refine ⟨fun k => Classical.choose (each k),?_⟩
    exact (congrArg (join d) (funext fun k => Classical.choose_spec (each k))).trans
      (join_restrict d v)
  · intro c e same
    have eq := congrArg (restrict d) same
    simp only [restrict_join d (parts c),restrict_join d (parts e)] at eq
    exact funext fun k => (tables k).unique (congrFun eq k)

-- A projection needs to cover every successful key. Spurious candidates
-- are harmless when their exact product has no cursor.
theorem Exact.across {P : Values → Prop} {m : Nat} {index : Fin m → Type}
    (key : Values → Nat) (keys : Fin m → Nat) (rows : ∀ k, index k → Values)
    (distinct : Function.Injective keys)
    (cover : ∀ v, P v → ∃ k, keys k = key v)
    (tables : ∀ k, Exact (fun v => P v ∧ key v = keys k) (rows k)) :
    Exact P (fun c : Sigma index => rows c.1 c.2) := by
  constructor
  · exact fun c => ((tables c.1).sound c.2).1
  · intro v ok
    obtain ⟨k,hit⟩ := cover v ok
    obtain ⟨i,found⟩ := (tables k).complete v ⟨ok,hit.symm⟩
    exact ⟨⟨k,i⟩,found⟩
  · rintro ⟨k,i⟩ ⟨l,j⟩ equal
    change rows k i = rows l j at equal
    have same := distinct (((tables k).sound i).2.symm.trans
      ((congrArg key equal).trans ((tables l).sound j).2))
    subst l
    exact congrArg (Sigma.mk k) ((tables k).unique equal)

-- Each full witness selects exactly one candidate and one cursor in
-- that candidate's product, regardless of the number of projected keys.
theorem enumerate_exact (scope : Scoped p) {pins} {m : Nat}
    (keys : Fin m → Nat) (distinct : Function.Injective keys)
    (cover : ∀ v, Checked p pins v → ∃ k, keys k = v d.wire)
    {counts : Fin m → Fin n → Nat} (rows : ∀ k j, Fin (counts k j) → Values)
    (tables : ∀ k j, Exact (Row d j (inputs d j (keys k) pins)) (rows k j)) :
    Exact (Checked p pins)
      (fun c : (k : Fin m) × Cursor (counts k) =>
        join d fun j => rows c.1 j (c.2 j)) :=
  Exact.across (fun v => v d.wire) keys _ distinct cover
    (fun k => join_exact d scope (rows k) (tables k))


-- The candidate rank is partial on stored columns. Keep the original
-- cursor attached during sorting and decline a tie rather than inventing
-- an order for two witnesses from the same child.
private def increasing : List (Nat × ι) → Bool
  | [] | [_] => true
  | a::b::xs => decide (a.1 < b.1) && increasing (b::xs)

private theorem strict {xs : List (Nat × ι)} (ok : increasing xs) :
    xs.Pairwise (fun a b => a.1 < b.1) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b xs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      have lt := of_decide_eq_true head
      have later := ih tail
      refine List.pairwise_cons.mpr ⟨?_,later⟩
      intro c hit
      rcases List.mem_cons.mp hit with rfl | rest
      · exact lt
      · exact Nat.lt_trans lt ((List.pairwise_cons.mp later).1 c rest)

private def tag (observe : ι → Option Nat) (i : ι) := do return (← observe i,i)

def certifyOrder (observe : ι → Option Nat) (ids : List ι) : Option (List ι) := do
  let tags ← ids.mapM (tag observe)
  let sorted := tags.mergeSort (fun a b => a.1 ≤ b.1)
  guard (increasing sorted)
  return sorted.map Prod.snd

private theorem tagged {observe : ι → Option Nat} {ids tags}
    (ok : List.mapM (tag observe) ids = some tags) :
    tags.map Prod.snd = ids ∧ ∀ x ∈ tags, observe x.2 = some x.1 := by
  induction ids generalizing tags with
  | nil => cases ok; simp
  | cons i ids ih =>
    cases hit : observe i <;> simp [List.mapM_cons,tag,hit,Option.bind_eq_some_iff] at ok
    obtain ⟨_,next,rfl⟩ := ok
    obtain ⟨same,valid⟩ := ih next
    exact ⟨by simp [same],List.forall_mem_cons.mpr ⟨hit,valid⟩⟩

theorem certifyOrder_ok {observe : ι → Option Nat} {ids order}
    (ok : certifyOrder observe ids = some order) :
    order.Perm ids ∧ ∀ (rank : ι → Nat), (∀ i k, observe i = some k → rank i = k) →
      order.Pairwise (fun i j => rank i < rank j) := by
  unfold certifyOrder at ok
  obtain ⟨tags,read,more⟩ := Option.bind_eq_some_iff.mp ok
  let sorted := tags.mergeSort (fun a b => a.1 ≤ b.1)
  have perm : sorted.Perm tags := List.mergeSort_perm ..
  change (do guard (increasing sorted); pure (sorted.map Prod.snd)) = some order at more
  simp [guard,Option.bind_eq_some_iff] at more
  obtain ⟨checked,rfl⟩ := more
  obtain ⟨eq,placed⟩ := tagged read
  refine ⟨by rw [← eq]; exact perm.map _,?_⟩
  intro rank known
  apply List.pairwise_map.mpr
  apply (strict checked).imp_of_mem
  intro x y hx hy lt
  rw [known _ _ (placed x (perm.mem_iff.mp hx)),known _ _ (placed y (perm.mem_iff.mp hy))]
  exact lt

private theorem all_ranked {observe : ι → Option Nat} {ids}
    (all : ∀ i ∈ ids, (observe i).isSome) :
    ∃ tags, List.mapM (tag observe) ids = some tags := by
  induction ids with
  | nil => exact ⟨[],rfl⟩
  | cons i ids ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨k,hit⟩ := Option.isSome_iff_exists.mp here
    obtain ⟨tags,known⟩ := ih rest
    exact ⟨(k,i)::tags,by simp [tag,hit,known]⟩

private theorem increasing_of {xs : List (Nat × ι)}
    (sorted : xs.Pairwise (fun a b => a.1 < b.1)) : increasing xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨early,late⟩ := List.pairwise_cons.mp sorted
    cases xs with
    | nil => rfl
    | cons b xs =>
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (early _ List.mem_cons_self),ih late⟩

-- Certifying the order succeeds precisely for a defined, one-to-one
-- assignment of the surviving cursor occurrences to candidate ranks.
theorem certifyOrder_iff {observe : ι → Option Nat} {ids : List ι} :
    (certifyOrder observe ids).isSome ↔
      (∀ i ∈ ids, (observe i).isSome) ∧ (ids.map observe).Nodup := by
  unfold certifyOrder
  cases choice : ids.mapM (tag observe) with
  | none =>
    have missing : ¬ ∀ i ∈ ids, (observe i).isSome := by
      intro all
      obtain ⟨_,h⟩ := all_ranked all
      rw [choice] at h
      contradiction
    simp [missing]
  | some tags =>
    obtain ⟨eq,valid⟩ := tagged choice
    let le := fun a b : Nat × ι => decide (a.1 ≤ b.1)
    let sorted := tags.mergeSort le
    have perm : sorted.Perm tags := List.mergeSort_perm ..
    have ranks : (sorted.map (fun x => some x.1)).Perm (ids.map observe) := by
      rw [← eq,List.map_map]
      refine (perm.map (fun x => some x.1)).trans ?_
      rw [show tags.map (fun x => some x.1) = tags.map (observe ∘ Prod.snd) from
        List.map_congr_left fun x h => (valid x h).symm]
    have every : ∀ i ∈ ids, (observe i).isSome := by
      rw [← eq]
      intro i hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      rw [valid x mem]; rfl
    have distinct : (ids.map observe).Nodup ↔ sorted.Pairwise (fun a b => a.1 ≠ b.1) := by
      rw [← ranks.nodup_iff,List.nodup_iff_pairwise_ne,List.pairwise_map]
      simp only [ne_eq,Option.some.injEq]
    change ((do guard (increasing sorted); pure (sorted.map Prod.snd)) :
      Option (List ι)).isSome = true ↔ _
    rw [and_iff_right every,distinct]
    simp [Option.isSome_iff_exists,Option.bind_eq_some_iff,guard]
    constructor
    · intro yes
      exact (strict yes).imp (fun h => Nat.ne_of_lt h)
    · intro nd
      have weak : sorted.Pairwise (fun a b => a.1 ≤ b.1) := by
        have h := List.sorted_mergeSort (le:=le)
          (fun a b c ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
          (fun a b => by simp [le]; omega) tags
        simpa only [le,decide_eq_true_eq] using h
      exact increasing_of ((weak.and nd).imp fun h => Nat.lt_of_le_of_ne h.1 h.2)

private theorem rank_unique {xs : List α} {rank : α → Nat}
    (sorted : xs.Pairwise (fun x y => rank x < rank y))
    {x y} (left : x ∈ xs) (right : y ∈ xs) (same : rank x = rank y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨early,tail⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp left with rfl | lx <;> rcases List.mem_cons.mp right with rfl | ly
    · rfl
    · exact (Nat.ne_of_lt (early _ ly) same).elim
    · exact (Nat.ne_of_lt (early _ lx) same.symm).elim
    · exact ih tail lx ly

private theorem same_order {xs ys : List α} {rank : α → Nat}
    (left : xs.Pairwise (fun x y => rank x < rank y))
    (right : ys.Pairwise (fun x y => rank x < rank y))
    (same : ∀ v, v ∈ xs ↔ v ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.eq_nil_iff_forall_not_mem.mpr fun v => by simp [← same]).symm
  | cons x xs ih =>
    have present := (same x).mp List.mem_cons_self
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp left
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp right
      have eq : x = y := by
        by_cases ok : x = y
        · exact ok
        have a := (List.mem_cons.mp present).resolve_left ok
        have b := (List.mem_cons.mp ((same y).mpr List.mem_cons_self)).resolve_left (Ne.symm ok)
        exact (Nat.lt_asymm (first _ a) (head _ b)).elim
      subst y
      refine congrArg (x :: ·) (ih tail rest ?_)
      intro v
      by_cases h : v = x
      · subst v
        exact iff_of_false (fun m => Nat.lt_irrefl _ (head _ m))
          (fun m => Nat.lt_irrefl _ (first _ m))
      · simpa [h] using same v

-- A different sorting algorithm, including an unstable one, produces
-- the same cursors if it returns a strictly ranked permutation.
theorem certifyOrder_unique {observe : ι → Option Nat} {ids result other}
    (ok : certifyOrder observe ids = some result) (perm : List.Perm other ids)
    (rank : ι → Nat) (known : ∀ i k, observe i = some k → rank i = k)
    (ordered : other.Pairwise (fun i j => rank i < rank j)) : result = other := by
  obtain ⟨ours,strictly⟩ := certifyOrder_ok ok
  exact same_order (strictly rank known) ordered (fun _ => (ours.trans perm.symm).mem_iff)

-- Each branch is exact on its own fiber of the new split. Branches
-- may be empty. The rank names a search position, so a later branch
-- can have a numerically smaller displayed value.
theorem Exact.firstSplit {P : α → Prop} {row : ι → α} (table : Exact P row)
    {ids result : List ι} (all : ∀ i, i ∈ ids) {observe : ι → Option Nat}
    (ok : certifyOrder observe ids = some result)
    (rank : α → Nat) (inverse : ∀ i k, observe i = some k → rank (row i) = k)
    {parts : List (Nat × List α)} (sorted : (parts.map Prod.fst).Pairwise (· < ·))
    (cover : ∀ x, P x → rank x ∈ parts.map Prod.fst)
    (fiber : ∀ b ∈ parts, Exact (fun x => P x ∧ rank x = b.1) b.2.get) :
    result.map row = parts.flatMap Prod.snd := by
  obtain ⟨perm,order⟩ := certifyOrder_ok ok
  have left : (result.map row).Pairwise (fun a b => rank a < rank b) :=
    List.pairwise_map.mpr (order (rank ∘ row) inverse)
  have mem (x) : x ∈ result.map row ↔ P x := by
    constructor
    · intro hit
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
      exact table.sound i
    · intro valid
      obtain ⟨i,rfl⟩ := table.complete _ valid
      exact List.mem_map.mpr ⟨i,perm.mem_iff.mpr (all i),rfl⟩
  have sound {b} (hb : b ∈ parts) {x} (hit : x ∈ b.2) : P x ∧ rank x = b.1 := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hit
    exact (fiber b hb).sound i
  apply same_order left
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro b hb
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      let u : Fin b.2.length := ⟨i,hi⟩
      let v : Fin b.2.length := ⟨j,hj⟩
      have a := (fiber b hb).sound u
      have c := (fiber b hb).sound v
      have eq := rank_unique left ((mem _).mpr a.1) ((mem _).mpr c.1) (a.2.trans c.2.symm)
      exact (Nat.ne_of_lt lt (congrArg Fin.val ((fiber b hb).unique eq))).elim
    · apply (List.pairwise_map.mp sorted).imp_of_mem
      intro a b ha hb le x hx y hy
      rw [(sound ha hx).2,(sound hb hy).2]
      exact le
  · intro v
    rw [mem]
    constructor
    · intro valid
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp (cover v valid)
      obtain ⟨i,rfl⟩ := (fiber b hb).complete v ⟨valid,eq.symm⟩
      exact List.mem_flatMap.mpr ⟨b,hb,b.2.get_mem i⟩
    · intro found
      obtain ⟨b,hb,hit⟩ := List.mem_flatMap.mp found
      exact (sound hb hit).1

#print axioms certifyOrder_ok
#print axioms certifyOrder_iff
#print axioms certifyOrder_unique
#print axioms Exact.firstSplit

#print axioms Narrower.restore
#print axioms Exact.narrow_empty
#print axioms Narrower.fields
#print axioms passes_reads
#print axioms Exact.filter
#print axioms Exact.order
#print axioms Exact.fiber
#print axioms Exact.unaffected
#print axioms Exact.repin
#print axioms Exact.restore
#print axioms Exact.disconnected
#print axioms Cursor.nonempty
#print axioms Cursor.ext
#print axioms Reconstructible.unique
#print axioms Exact.store_part
#print axioms Reading.unique
#print axioms Exact.store
#print axioms join_exact
#print axioms Exact.across
#print axioms enumerate_exact
end No.Separator

/- One private natural with a literal interval, an optional pin and one
   normalized comparison to each boundary. The five admitted flag patterns
   are lower or upper (each optionally different), and different alone.
   We assume these are all the private constraints and the supplied spans
   already fit the wire width. -/
namespace No.Separator.PairSupport

structure Span where
  lo : Nat
  hi : Nat

def Span.contains (s : Span) (x : Nat) := s.lo ≤ x ∧ x ≤ s.hi

def Span.width (s : Span) := s.hi + 1 - s.lo

-- Decode the quotient and remainder used by the outer loop. A legal
-- pair supplies its own rank, regardless of the private row counts.
theorem lifts_exact (s t : Span) :
    Exact (fun xy : Nat × Nat => s.contains xy.1 ∧ t.contains xy.2)
      (fun i : Fin (s.width * t.width) =>
        (s.lo + i.val / t.width, t.lo + i.val % t.width)) := by
  constructor
  · intro i
    have ht : 0 < t.width := by
      apply Nat.pos_of_ne_zero
      intro h
      have := i.isLt
      simp [h] at this
    have left := (Nat.div_lt_iff_lt_mul ht).mpr i.isLt
    have right := Nat.mod_lt i.val ht
    have atOffset (r : Span) {n : Nat} (h : n < r.width) : r.contains (r.lo + n) := by
      unfold Span.width at h
      unfold Span.contains
      omega
    exact ⟨atOffset s left, atOffset t right⟩
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    simp only [Span.contains] at ha hb
    have left : a - s.lo < s.width := by unfold Span.width; omega
    have right : b - t.lo < t.width := by unfold Span.width; omega
    refine ⟨⟨b - t.lo + t.width * (a - s.lo),?_⟩,?_⟩
    · have bound := Nat.mul_le_mul_left t.width left
      rw [Nat.mul_succ] at bound
      rw [Nat.mul_comm s.width]
      omega
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt right,
        Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt right), Nat.div_eq_of_lt right]
      exact Prod.ext (by simp; omega) (by simp; omega)
  · intro i j same
    simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at same
    apply Fin.ext
    rw [← Nat.mod_add_div i.val t.width, same.1, same.2, Nat.mod_add_div]

inductive Link where
  | lower (different : Bool)
  | upper (different : Bool)
  | different

def Link.holds (a x : Nat) : Link → Prop
  | .lower d => a ≤ x ∧ (d → x ≠ a)
  | .upper d => x ≤ a ∧ (d → x ≠ a)
  | .different => x ≠ a

-- The exclusive stop represents x < 0 without a negative natural.
private structure Band where
  first : Nat
  stop : Nat

private def Band.points (b : Band) := List.range' b.first (b.stop - b.first)

private def Link.clip (a : Nat) (b : Band) : Link → Band
  | .lower d => {b with first := max b.first (a + d.toNat)}
  | .upper d => {b with stop := min b.stop (a + 1 - d.toNat)}
  | .different => b

private def Link.remove (a : Nat) (xs : List Nat) : Link → List Nat
  | .different => xs.erase a
  | _ => xs

private theorem Link.keeps (r : Link) (a : Nat) {xs : List Nat} (nd : xs.Nodup) :
    (r.remove a xs).Nodup := by
  cases r <;> first | exact nd | exact nd.erase a

private def Link.allowed (a x : Nat) : Link → Prop
  | .different => x ≠ a
  | _ => True

private theorem Link.member (r : Link) (a x : Nat) {xs : List Nat} (nd : xs.Nodup) :
    x ∈ r.remove a xs ↔ x ∈ xs ∧ r.allowed a x := by
  cases r <;> simp [remove,allowed,nd.mem_erase_iff,and_comm]

private theorem Link.accepts (r : Link) (a x : Nat) (b : Band) :
    ((r.clip a b).first ≤ x ∧ x < (r.clip a b).stop) ∧ r.allowed a x ↔
    (b.first ≤ x ∧ x < b.stop) ∧ r.holds a x := by
  cases r with
  | different => rfl
  | lower d | upper d => cases d <;> simp [allowed,clip,holds] <;> omega

structure Unary where
  span : Span
  pin : Option Nat
  left : Link
  right : Link

namespace Unary

def legal (u : Unary) (a b x : Nat) :=
  u.span.contains x ∧ (∀ n ∈ u.pin, x = n) ∧ u.left.holds a x ∧ u.right.holds b x

private def initial (u : Unary) : Band :=
  match u.pin with
  | none => ⟨u.span.lo,u.span.hi+1⟩
  | some n => ⟨max u.span.lo n,min (u.span.hi+1) (n+1)⟩

private def interval (u : Unary) (a b : Nat) :=
  u.right.clip b (u.left.clip a u.initial)

def support (u : Unary) (a b : Nat) :=
  u.right.remove b (u.left.remove a (u.interval a b).points)

end Unary

open Unary

private theorem in_interval (u : Unary) (a b x : Nat) :
    x ∈ (u.interval a b).points ↔
    (u.interval a b).first ≤ x ∧ x < (u.interval a b).stop := by
  rw [Band.points,List.mem_range'_1]
  omega

private theorem initial_iff (u : Unary) (x : Nat) :
    u.initial.first ≤ x ∧ x < u.initial.stop ↔
    u.span.contains x ∧ ∀ n ∈ u.pin, x = n := by
  cases h : u.pin <;> simp [initial,h,Span.contains] <;> omega

theorem support_exact (u : Unary) (a b : Nat) :
    Exact (u.legal a b) (u.support a b).get := by
  let xs := (u.interval a b).points
  have nd : xs.Nodup := List.nodup_range'
  have first := u.left.keeps a nd
  have second := u.right.keeps b first
  have valid (x : Nat) : x ∈ u.support a b ↔ u.legal a b x := by
    rw [support,u.right.member b x first,u.left.member a x nd,in_interval,
      and_right_comm,interval,
      u.right.accepts b x _,and_right_comm,
      u.left.accepts a x _,initial_iff]
    simp only [legal,and_assoc]
  refine ⟨fun i => (valid _).mp (List.get_mem _ i),
    fun x ok => List.mem_iff_get.mp ((valid x).mpr ok),?_⟩
  intro i j eq
  have ne := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp second)
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact (ne _ _ i.isLt j.isLt h eq).elim
  · exact h
  · exact (ne _ _ j.isLt i.isLt h eq.symm).elim

-- Every boundary choice weakens the interval cut made at this endpoint.
private def Link.worst (s : Span) : Link → Nat
  | .lower _ => s.hi
  | _ => s.lo

private theorem Link.inside (r : Link) {s : Span} {a : Nat} (hit : s.contains a)
    {inner outer : Band} (low : outer.first ≤ inner.first) (high : inner.stop ≤ outer.stop) :
    (r.clip a outer).first ≤ (r.clip (r.worst s) inner).first ∧
    (r.clip (r.worst s) inner).stop ≤ (r.clip a outer).stop := by
  unfold Span.contains at hit
  cases r <;> simp only [clip,worst] <;> omega

private theorem Link.unclip (r : Link) (a x : Nat) (b : Band)
    (hit : (r.clip a b).first ≤ x ∧ x < (r.clip a b).stop) :
    b.first ≤ x ∧ x < b.stop := by
  cases r <;> simp only [clip] at hit <;> omega

-- Charge each moving hole separately, even when both land on the same
-- point. A pin outside this axis's span cannot be removed by it.
private def Link.holes (s : Span) (pin : Option Nat) : Link → Nat
  | .different => match pin with
    | none => 1
    | some n => if s.lo ≤ n ∧ n ≤ s.hi then 1 else 0
  | _ => 0

private theorem Link.loss (r : Link) {s : Span} {a : Nat} (hit : s.contains a)
    {pin : Option Nat} {xs : List Nat} (fixed : a ∈ xs → ∀ n ∈ pin, a = n) :
    xs.length ≤ (r.remove a xs).length + r.holes s pin := by
  cases r with
  | lower | upper => exact Nat.le_refl _
  | different =>
    rw [remove,List.length_erase]
    split
    · next mem =>
      have lost : Link.different.holes s pin = 1 := by
        cases pin with
        | none => rfl
        | some n => rw [← fixed mem n rfl]; exact if_pos hit
      omega
    · omega

def Unary.estimate (u : Unary) (s t : Span) : Nat :=
  let w := u.interval (u.left.worst s) (u.right.worst t)
  w.stop - w.first - (u.left.holes s u.pin + u.right.holes t u.pin)

theorem lower_bound (u : Unary) {s t : Span} {a b : Nat}
    (left : s.contains a) (right : t.contains b) :
    u.estimate s t ≤ (u.support a b).length := by
  have first := u.left.inside left (Nat.le_refl u.initial.first) (Nat.le_refl u.initial.stop)
  have second := u.right.inside right first.1 first.2
  have fixed {x : Nat} (hit : x ∈ (u.interval a b).points) : ∀ n ∈ u.pin, x = n := by
    have bounds := (in_interval u a b x).mp hit
    exact ((initial_iff u x).mp (u.left.unclip a x _ (u.right.unclip b x _ bounds))).2
  have loseA := u.left.loss left (fixed (x:=a))
  have loseB := u.right.loss right (pin:=u.pin)
    (xs:=u.left.remove a (u.interval a b).points)
    (fun hit => fixed ((u.left.member a b List.nodup_range').mp hit).1)
  simp only [estimate,support,interval,Band.points,List.length_range'] at loseA loseB ⊢
  omega

-- For independent private coordinates the product cursor therefore
-- represents each legal tuple exactly once at this boundary pair.
theorem product_exact {n : Nat} (us : Fin n → Unary) (a b : Nat) :
    Exact (fun xs : Fin n → Nat => ∀ i, (us i).legal a b (xs i))
      (fun c : Cursor (fun i => ((us i).support a b).length) =>
        fun i => ((us i).support a b).get (c i)) := by
  constructor
  · exact fun c i => (support_exact (us i) a b).sound (c i)
  · intro xs valid
    have each := fun i => (support_exact (us i) a b).complete _ (valid i)
    exact ⟨fun i => Classical.choose (each i),funext fun i => Classical.choose_spec (each i)⟩
  · exact fun _ _ eq => funext fun i => (support_exact (us i) a b).unique (congrFun eq i)

-- The solver only enters the product loop with positive estimates.
theorem product_nonempty {n : Nat} (us : Fin n → Unary) {s t : Span} {a b : Nat}
    (left : s.contains a) (right : t.contains b) (positive : ∀ i, 0 < (us i).estimate s t) :
    Nonempty (Cursor (fun i => ((us i).support a b).length)) :=
  (Cursor.nonempty _).mpr fun i => Nat.lt_of_lt_of_le (positive i) (lower_bound _ left right)

#print axioms lifts_exact
#print axioms support_exact
#print axioms lower_bound
#print axioms product_exact
#print axioms product_nonempty
end No.Separator.PairSupport
