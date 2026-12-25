import Separator

/- Full reconstructed rows of a separator component. A cursor selects
   one row per component. Search must supply exact local tables, including
   evidence of exhaustion for an empty table. -/
namespace No.Separator
open Record

-- Separate the index from the assignment. An observable key may forget
-- private coordinates and therefore have several different cursors.
structure Exact (P : Values → Prop) (row : ι → Values) : Prop where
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

#print axioms Exact.fiber
#print axioms Exact.unaffected
#print axioms Exact.repin
#print axioms Exact.restore
#print axioms Exact.disconnected
#print axioms Cursor.nonempty
#print axioms Cursor.ext
#print axioms join_exact
#print axioms Exact.across
#print axioms enumerate_exact
end No.Separator
