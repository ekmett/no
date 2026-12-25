import ProducerQueue

/- A component's table is indexed by complete private witnesses. Keep
   the row count even when every original choice is supplied elsewhere.
   The column order may change independently in each component. -/
namespace No.Separator.Stored
open Record

variable {p : Plan} {n : Nat} (d : Cut p n)

def columns (ids : List Nat) (j : Fin n) (pins : Pins) :=
  ids.filter fun i => decide (d.owner i = j ∧ i ≠ d.wire ∧ i ∉ pins.map Prod.fst)

structure Table where
  ids : List Nat
  count : Nat
  data : List Nat

def pack (ids : List Nat) (rows : List Values) : Table :=
  ⟨ids,rows.length,rows.flatMap (fun v => ids.map v)⟩

def Table.read (t : Table) (index : Fin t.count) :=
  (t.data.drop (index.val*t.ids.length)).take t.ids.length

theorem size (ids : List Nat) (rows : List Values) :
    (pack ids rows).data.length = (pack ids rows).count * ids.length := by
  induction rows with
  | nil => simp [pack]
  | cons v vs ih =>
    simp only [pack,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem read_pack (ids : List Nat) (rows : List Values) (i : Fin rows.length) :
    (pack ids rows).read i = ids.map (rows.get i) := by
  change (((rows.flatMap fun v => ids.map v).drop (i.val * ids.length)).take ids.length) = _
  induction rows with
  | nil => exact Fin.elim0 i
  | cons v vs ih =>
    obtain ⟨i,hi⟩ := i
    rw [List.flatMap_cons]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_mul,List.get_cons_succ]
      rw [Nat.add_comm,← List.drop_drop]
      simpa using ih ⟨i,by simpa using hi⟩

-- The row function is a proof witness, never an input to reconstruction.
structure Represents (ids : List Nat) (j : Fin n) (s : Nat) (pins : Pins)
    (t : Table) (rows : Fin t.count → Values) : Prop where
  layout : t.ids.Perm (columns d ids j pins)
  size : t.data.length = t.count*t.ids.length
  content : ∀ i, t.read i = t.ids.map (rows i)
  exact : Exact (Row d j (inputs d j s pins)) rows

variable {d} {ids order : List Nat} {j : Fin n} {s fuel : Nat} {pins : Pins}
  {t : Table} {row : Fin t.count → Values} {ds trace : List Producer}

theorem traversed {cs rows}
    (layout : cs.Perm (columns d ids j pins))
    (done : traversePart d j order (inputs d j s pins) fuel = some rows) :
    Represents d ids j s pins (pack cs rows) rows.get :=
  ⟨layout,size cs rows,read_pack cs rows,traversePart_exact done⟩

-- Hidden wires and temporary results may be scheduled, even though
-- their temporary coordinates will not appear in the stored payload.
theorem piece {cs : List Nat} (layout : cs.Perm (columns d ids j pins))
    (covers : ∀ i, p.slots[i]? = some none → d.owner i = j → i ≠ d.wire →
      i ∉ pins.map Prod.fst → i ∈ order) :
    ∃ limit, ∃ t : Table, (∃ row, Represents d ids j s pins t row) ∧
      ∀ fuel ≥ limit, (traversePart d j order (inputs d j s pins) fuel).map (pack cs) = some t := by
  obtain ⟨limit,rows,_,run⟩ := piece_finite d j s pins covers
  refine ⟨limit,pack cs rows,⟨rows.get,traversed layout (run limit (Nat.le_refl _))⟩,?_⟩
  intro fuel enough
  rw [run fuel enough]
  rfl

theorem Represents.stored (queue : Producer.schedule p ds = some trace)
    (table : Represents d (Producer.choices p ds) j s pins t row) :
    Exact (fun data => ∃ v, Row d j (inputs d j s pins) v ∧ t.ids.map v = data) t.read := by
  rw [show t.read = fun i => t.ids.map (row i) from funext table.content]
  apply table.exact.store_part (Producer.layout queue)
  intro x member owner other fresh
  rw [table.layout.mem_iff]
  simp [columns,member,owner,other,fresh]

-- A clamped guard pin can be restored at every row index without
-- moving or rewriting any byte of the stored choices.
theorem Represents.restore {i a y}
    (table : Represents d ids j s ((i,Interval.observe a y)::pins) t row)
    (own : d.owner i = j) (apart : d.wire ≠ i) (slot : p.slots[i]? = some none)
    (fresh : ∀ q ∈ pins, q.1 ≠ i)
    (guards : Guarded p (d.part j) (inputs d j s pins) i a)
    (valid : a.lo ≤ a.hi) (low : a.lo < 2^p.width) (bound : y < 2^p.width) :
    Represents d ids j s ((i,y)::pins) t (fun r => replace (row r) i y) := by
  refine ⟨table.layout,table.size,?_,table.exact.restore own apart slot fresh guards valid low bound⟩
  intro r
  rw [table.content]
  apply List.map_inj_left.mpr
  intro k mem
  have used := table.layout.mem_iff.mp mem
  have ne : k ≠ i := by intro same; subst k; simp [columns] at used
  simp [replace,ne]

private theorem local_pin {i : Nat} (own : d.owner i = j) (apart : i ≠ d.wire) :
    i ∈ (inputs d j s pins).map Prod.fst ↔ i ∈ pins.map Prod.fst := by
  simp only [inputs,List.map_cons,List.mem_cons,List.mem_map,List.mem_filter,beq_iff_eq]
  grind

-- A same-shape tightening checks the changed gates on the old rows.
-- Every surviving index still names its exact original choice tuple.
-- The claim is extensional, allowing a fresh search to reorder survivors.
theorem Represents.filter {before after : Pins} {now : Values}
    (queue : Producer.schedule p ds = some trace)
    (table : Represents d (Producer.choices p ds) j s before t row)
    (edit : Narrower d j (inputs d j s before) (inputs d j s after))
    (same : (inputs d j s after).map Prod.fst ⊆ (inputs d j s before).map Prod.fst)
    (fixed : Pinned (inputs d j s after) now)
    (owned : ∀ i ∈ (inputs d j s after).map Prod.fst,
      (d.owner i = j ∨ i = d.wire) ∧ p.slots[i]? = some none ∧ now i < 2^p.width) :
    Exact (fun data => ∃ v, Row d j (inputs d j s after) v ∧ t.ids.map v = data)
      (fun r : {i // passes (d.part j) (inputs d j s after) now (row i)} => t.read r.val) := by
  have kept := table.exact.filter edit same fixed owned
  have unpinned (i : Nat) (hit : i ∈ t.ids) : i ∉ (inputs d j s after).map Prod.fst := by
    have mem := table.layout.mem_iff.mp hit
    simp only [columns,List.mem_filter,decide_eq_true_eq] at mem
    obtain ⟨_,own,apart,absent⟩ := mem
    exact fun pin => absent ((local_pin own apart).mp (same pin))
  have view (r : Fin t.count) : t.read r = t.ids.map (revise (inputs d j s after) now (row r)) := by
    rw [table.content]
    exact List.map_inj_left.mpr fun i h => (if_neg (unpinned i h)).symm
  simp only [view]
  apply kept.store_part (Producer.layout queue)
  intro i member own apart fresh
  rw [table.layout.mem_iff]
  refine List.mem_filter.mpr ⟨member,decide_eq_true ⟨own,apart,?_⟩⟩
  intro pin
  exact fresh ((local_pin own apart).mp (edit.fields ((local_pin own apart).mpr pin)))

private def lookup (pairs : Pins) (i : Nat) :=
  (pairs.find? (fun q => q.1 == i)).map Prod.snd

private theorem lookup_column {i : Nat} (mem : i ∈ ids) (v : Values) :
    lookup (ids.zip (ids.map v)) i = some (v i) := by
  induction ids with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = i
    · simp [lookup,eq]
    · have hit := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      simpa [lookup,eq] using hit

-- Each signed representative can recover its own coordinate from
-- the same original stored value, even across reflections and repinning.
theorem Represents.view (table : Represents d ids j s pins t row) {i : Nat} (mem : i ∈ t.ids)
    (r : Fin t.count) (f : AffineView.View) (x : Int) :
    ((lookup (t.ids.zip (t.read r)) i).map (fun v : Nat => f.inverse.eval v)) = some x ↔
      (row r i : Int) = f.eval x := by
  rw [table.content,lookup_column mem,Option.map_some,Option.some.injEq,AffineView.View.inv_eq]

theorem Represents.transport {other : Fin t.count → Values} {s' pins'}
    (old : Represents d ids j s pins t row) (new : Represents d ids j s' pins' t other)
    {i : Nat} (mem : i ∈ t.ids) (r : Fin t.count) (f g : AffineView.View) (x : Int)
    (before : (row r i : Int) = f.eval x) :
    g.inverse.eval (other r i) = (g.inverse.comp f).eval x := by
  have same := List.map_inj_left.mp ((new.content r).symm.trans (old.content r)) i mem
  rw [same,before,AffineView.View.comp_eval]

variable (d)
abbrev Position (tables : Fin n → Table) := Cursor (fun j => (tables j).count)

-- The cut, edits and table columns are consulted only at choice
-- positions. A computed cut cannot be supplied by the caller.
private def supply (s : Nat) (pins : Pins) (tables : Fin n → Table)
    (cursor : Position tables) (i : Nat) : Option Nat :=
  if i = d.wire then some s
  else match lookup pins i with
    | some x => some x
    | none =>
      let t := tables (d.owner i)
      lookup (t.ids.zip (t.read (cursor (d.owner i)))) i

private def seed (p : Plan) (ids : List Nat) (read : Nat → Option Nat) : Values :=
  fun i => if i ∈ ids then (read i).getD 0 else p.slots[i]?.join.getD 0

private def shaped (ids : List Nat) (pins : Pins) (tables : Fin n → Table) :=
  (List.finRange n).all fun j =>
    let t := tables j
    decide (t.ids.Perm (columns d ids j pins) ∧ t.data.length = t.count*t.ids.length)

def rebuild (ds : List Producer) (s : Nat) (pins : Pins)
    (tables : Fin n → Table) (cursor : Position tables) : Option Values := do
  let trace ← Producer.schedule p ds
  let read := supply d s pins tables cursor
  let ids := Producer.choices p ds
  guard (shaped d ids pins tables)
  guard (ids.all fun i => (read i).isSome)
  let full ← Producer.replay p.width trace (seed p ids read)
  guard ((List.range p.slots.length).all fun i => decide (full i < 2^p.width))
  guard (full d.wire = s)
  guard (pins.all fun q => full q.1 == q.2)
  guard (p.gates.all (test full))
  return full

variable {d}

-- Even for a table with no provenance proof, successful replay
-- establishes the full original record and the actual cut value.
theorem rebuild_sound {tables : Fin n → Table} {cursor : Position tables} {v}
    (scope : Scoped p) (done : rebuild d ds s pins tables cursor = some v) :
    Checked p pins v ∧ v d.wire = s := by
  simp [rebuild,guard,Option.bind_eq_some_iff] at done
  obtain ⟨trace,queue,_,_,w,run,width,cut,live,gates,eq⟩ := done
  subst w
  have fixed (i : Nat) (h : p.slots[i]? ≠ some none) :
      v i = p.slots[i]?.join.getD 0 := by
    rw [(Producer.drain_ok queue).1.keeps run (Or.inr h),seed]
    exact if_neg fun hit => h (Producer.choice_iff.mp hit).1
  refine ⟨⟨(checked_iff scope v).mpr ⟨?_,fun g hg => (test_iff v g).mp (gates g hg)⟩,?_⟩,cut⟩
  · intro i
    refine ⟨?_,fixed i⟩
    by_cases inside : i < p.slots.length
    · exact width i inside
    · have miss := List.getElem?_eq_none (l:=p.slots) (Nat.le_of_not_lt inside)
      rw [fixed i (by simp [miss])]
      simp [miss,Nat.two_pow_pos]
  · exact fun q h => live _ _ h

private theorem supply_ok {tables : Fin n → Table}
    {rows : ∀ j, Fin (tables j).count → Values}
    (valid : ∀ j, Represents d ids j s pins (tables j) (rows j))
    (cursor : Position tables) (fits : Checked p pins (join d fun j => rows j (cursor j)))
    (same : (join d fun j => rows j (cursor j)) d.wire = s) {i} (hit : i ∈ ids) :
    supply d s pins tables cursor i = some ((join d fun j => rows j (cursor j)) i) := by
  unfold supply
  by_cases cut : i = d.wire
  · rw [if_pos cut,cut,same]
  rw [if_neg cut]
  cases h : lookup pins i with
  | some x =>
    obtain ⟨q,found,rfl⟩ := Option.map_eq_some_iff.mp h
    have atI : q.1 = i := by simpa using List.find?_some found
    subst i
    rw [fits.2 q (List.mem_of_find?_eq_some found)]
  | none =>
    have absent : i ∉ pins.map Prod.fst := by
      intro bad
      obtain ⟨q,mem,rfl⟩ := List.mem_map.mp bad
      simp [lookup] at h
      exact h _ _ mem rfl
    have localId : i ∈ (tables (d.owner i)).ids := by
      rw [(valid _).layout.mem_iff]
      simp [columns,hit,cut,absent]
    dsimp only
    rw [(valid _).content]
    exact lookup_column localId _

-- At each cursor the compact data reconstructs the checked join of
-- the original rows. The checker replays every gate, also those at a
-- computed separator or reading an already bound destination.
theorem rebuild_eq (scope : Scoped p) (queue : Producer.schedule p ds = some trace)
    {tables : Fin n → Table} {rows : ∀ j, Fin (tables j).count → Values}
    (valid : ∀ j, Represents d (Producer.choices p ds) j s pins (tables j) (rows j))
    (cursor : Position tables) :
    rebuild d ds s pins tables cursor = some (join d fun j => rows j (cursor j)) := by
  let v := join d fun j => rows j (cursor j)
  let ids := Producer.choices p ds
  let read := supply d s pins tables cursor
  obtain ⟨checked,same⟩ := (join_exact d scope rows (fun j => (valid j).exact)).sound cursor
  obtain ⟨fits,ok⟩ := (checked_iff scope v).mp checked.1
  have got : ∀ i ∈ ids, read i = some (v i) := fun _ hi =>
    supply_ok valid cursor checked same hi
  have all : (ids.all fun i => (read i).isSome) = true :=
    List.all_eq_true.mpr fun i hi => by simp [got i hi]
  have ready : ∀ i, Producer.Known p ids i → seed p ids read i = v i := by
    intro i known
    unfold seed
    split
    · rename_i hi; simp [got i hi]
    · rename_i hi; exact ((fits i).2 (known.resolve_left hi)).symm
  have run := Producer.replay_ok queue checked scope ready
  have pinned : (pins.all fun q => v q.1 == q.2) = true :=
    List.all_eq_true.mpr fun q h => beq_iff_eq.mpr (checked.2 q h)
  have gates : p.gates.all (test v) = true :=
    List.all_eq_true.mpr fun g h => (test_iff _ _).mpr (ok g h)
  have width : ((List.range p.slots.length).all fun i => decide (v i < 2^p.width)) = true :=
    List.all_eq_true.mpr fun i _ => decide_eq_true (fits i).1
  have shape : shaped d ids pins tables = true :=
    List.all_eq_true.mpr fun j _ => decide_eq_true ⟨(valid j).layout,(valid j).size⟩
  dsimp only [ids,read,v] at all run pinned gates width shape
  simp [rebuild,queue,guard,-List.all_eq_true,shape,all,run,same,pinned,gates,width]

-- Omitting only literal slots gives the output order of the full
-- record, independently of the private column order on each piece.
def record (p : Plan) (v : Values) := (Producer.choices p []).map v

private theorem physical {ws data xs} (h : Binds ws data xs) :
    ((List.range ws.length).filter fun i => decide (ws[i]? = some none)).map (values xs) = data := by
  induction h with
  | nil => rfl
  | constant _ ih | variableSlot _ ih =>
    simp [List.range_succ_eq_map,List.filter_map,List.map_map,Function.comp_def,values] at ih ⊢
    exact ih

theorem record_eq {data xs} (ready : prepare p data = some xs) :
    record p (values xs) = data := by
  simpa [record,Producer.choices] using physical (prepare_iff.mp ready).1

def Valid (p : Plan) (pins : Pins) (output : Option (List Nat)) :=
  ∃ data xs, output = some data ∧ prepare p data = some xs ∧
    check p data = true ∧ Pinned pins (values xs)

private theorem exact_records {row : ι → Values} (table : Exact (Checked p pins) row) :
    Exact (Valid p pins) (fun i => some (record p (row i))) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨⟨data,xs,ready,ok,eq⟩,fixed⟩ := table.sound i
    exact ⟨data,xs,by rw [eq,record_eq ready],ready,ok,eq ▸ fixed⟩
  · rintro _ ⟨data,xs,rfl,ready,ok,fixed⟩
    obtain ⟨i,eq⟩ := table.complete (values xs) ⟨⟨_,_,ready,ok,rfl⟩,fixed⟩
    exact ⟨i,by rw [eq,record_eq ready]⟩
  · intro i j eq
    apply (table.store (Producer.choices p []) (Producer.layout (qs:=[]) rfl)).unique
    exact Option.some.inj eq

variable {keys : List Nat} {budget : Nat}

-- A cursor picks only stored payloads. The meanings of those payloads
-- witness the proof but are absent from the executable reconstruction.
theorem published (scope : Scoped p) (queue : Producer.schedule p ds = some trace)
    (scan : scanKeys d pins budget = some keys)
    {tables : Fin keys.length → Fin n → Table}
    {rows : ∀ k j, Fin (tables k j).count → Values}
    (valid : ∀ k j, Represents d (Producer.choices p ds) j (keys.get k) pins
      (tables k j) (rows k j)) :
    Exact (Valid p pins)
      (fun c : (k : Fin keys.length) × Position (tables k) =>
        (rebuild d ds (keys.get c.1) pins (tables c.1) c.2).map (record p)) := by
  obtain ⟨distinct,cover⟩ := scanKeys_cover scope scan
  have all := enumerate_exact d scope keys.get distinct cover rows
    (fun k j => (valid k j).exact)
  simp only [rebuild_eq scope queue (valid _),Option.map_some]
  exact exact_records all

theorem traversal_records (scope : Scoped p) (queue : Producer.schedule p ds = some trace)
    (scan : scanKeys d pins budget = some keys)
    {orders : Fin keys.length → Fin n → List Nat}
    {limits : Fin keys.length → Fin n → Nat}
    {rows : Fin keys.length → Fin n → List Values}
    {cs : Fin n → List Nat}
    (layout : ∀ j, (cs j).Perm (columns d (Producer.choices p ds) j pins))
    (done : ∀ k j, traversePart d j (orders k j) (inputs d j (keys.get k) pins)
      (limits k j) = some (rows k j)) :
    Exact (Valid p pins)
      (fun c : (k : Fin keys.length) × Cursor (fun j => (rows k j).length) =>
        (rebuild d ds (keys.get c.1) pins (fun j => pack (cs j) (rows c.1 j)) c.2).map
          (record p)) := by
  exact published scope queue scan (tables:=fun k j => pack (cs j) (rows k j))
    (rows:=fun k j => (rows k j).get) (fun k j => traversed (layout j) (done k j))

-- The computed cut is the square of a difference. Neither the cut
-- nor the difference can be supplied in place of the one input.
#guard
  let p : Plan := ⟨3,[none,none,none,some 2],[.mul 2 2 0,.add 2 3 1]⟩
  let d : Cut p 1 := ⟨0,fun _ => 0,fun _ => p.gates,by simp [List.finRange],
    by intro j _ _ _ _; exact .inl (Subsingleton.elim ..)⟩
  let ds : List Producer := [⟨.mul,2,2,0⟩,⟨.sub,1,3,2⟩]
  let check := fun s ps cs xs =>
    (rebuild d ds s ps (fun _ => ⟨cs,1,xs⟩) (fun _ => 0)).map (record p)
  let packed := fun cs ps => (traversePart d 0 [1,2] (inputs d 0 4 ps) 256).map fun rows =>
    ((pack cs rows).count,(pack cs rows).data)
  packed [1] [] == some (1,[4]) && packed [] [(1,4)] == some (1,[]) &&
  packed [] [(1,3)] == some (0,[]) &&
  check 4 [] [1] [4] == some [4,4,2] &&
  check 1 [] [1] [3] == some [1,3,1] &&
  check 4 [(1,4)] [] [] == some [4,4,2] &&
  (check 4 [] [1] [3]).isNone && (check 4 [] [0] [4]).isNone &&
  (check 4 [] [0,1] [4,4]).isNone && (check 4 [] [1] [4,4]).isNone &&
  (check 4 [] [1] [1]).isNone && (check 9 [] [1] [5]).isNone

#print axioms piece
#print axioms Represents.view
#print axioms Represents.transport
#print axioms read_pack
#print axioms traversed
#print axioms Represents.stored
#print axioms Represents.restore
#print axioms Represents.filter
#print axioms rebuild_sound
#print axioms rebuild_eq
#print axioms record_eq
#print axioms published
#print axioms traversal_records
end No.Separator.Stored
