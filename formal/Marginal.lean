import UnitFlow

/- Each time and method has a group of selector lists, one per lane.
   Every list in a group sums to the same fresh target. The first lane
   supplies that target for encoding, never for checking the other lanes. -/
namespace No.Marginal
set_option autoImplicit false
open Record
open UnitFlow (Row cost emit scratch)

abbrev Banks := List (List (List Nat))

structure Block where
  slots : Slots
  gates : List Gate
  inputs : Values → List Nat

def Reads (banks : Banks) (x : Nat) :=
  ∃ bs ∈ banks, ∃ a ∈ bs, x ∈ a

def Aligned (banks : Banks) (v : Values) :=
  ∀ bs ∈ banks, ∀ a ∈ bs, ∀ b ∈ bs, (a.map v).sum = (b.map v).sum

def Small (banks : Banks) (v : Values) :=
  ∀ bs ∈ banks, ∀ a ∈ bs, (a.map v).sum ≤ 1

def rows (banks : Banks) : List Row :=
  banks.zipIdx.flatMap fun p => p.1.map (p.2,·)

private def totals (banks : Banks) (v : Values) :=
  banks.map fun bs => ((bs.headD []).map v).sum

-- All targets precede all scratch cells. Inputs are absolute addresses
-- from earlier blocks, so the shared row emitter uses a zero offset.
private def layout (banks : Banks) (i : Nat) (rs : List Row) : Block :=
  ⟨List.replicate (banks.length + cost rs) none, emit i 0 (i+banks.length) rs,
    fun v => totals banks v ++ scratch v rs⟩

def build (banks : Banks) (i : Nat) : Option Block := do
  guard (i+banks.length ≤ 4096)
  guard ((banks.map List.length).sum ≤ 16384)
  guard (banks.all fun bs => !bs.isEmpty && bs.all fun a => a.all fun x => decide (x < i))
  let rs := rows banks
  let extra := cost rs
  guard (i+banks.length+extra ≤ 4096 ∧ rs.length+extra ≤ 16384)
  return layout banks i rs

variable {banks : Banks} {i k x : Nat} {b : Block} {v w : Values} {a : List Nat}

theorem row_iff : (k,a) ∈ rows banks ↔ ∃ bs, banks[k]? = some bs ∧ a ∈ bs := by
  simp [rows,List.mem_flatMap,List.mem_map,List.mk_mem_zipIdx_iff_getElem?]

private theorem gate_count (t base aux : Nat) (rs : List Row) :
    (emit t base aux rs).length = rs.length + cost rs := by
  induction rs generalizing aux with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,xs⟩ := r
    simp only [emit,List.length_append,List.length_cons,BalancedSum.equation_length,
      List.length_map,ih,cost,List.map_cons,List.sum_cons]
    omega

private theorem built (pass : build banks i = some b) :
    (∀ bs ∈ banks, bs ≠ [] ∧ ∀ a ∈ bs, ∀ x ∈ a, x < i) ∧
    i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧ b = layout banks i (rows banks) := by
  simp [build,guard,Option.bind_eq_some_iff,List.all_eq_true] at pass
  obtain ⟨_,_,valid,⟨small,count⟩,rfl⟩ := pass
  exact ⟨valid,by simpa [layout,Nat.add_assoc] using small,
    by simpa [layout,gate_count] using count,rfl⟩

theorem before (pass : build banks i = some b) : ∀ x, Reads banks x → x < i := by
  rintro x ⟨bs,hb,a,ha,hx⟩
  exact ((built pass).1 bs hb).2 a ha x hx

theorem slots (pass : build banks i = some b) :
    b.slots = List.replicate b.slots.length none := by
  obtain ⟨_,_,_,rfl⟩ := built pass
  simp [layout]

theorem emitted (pass : build banks i = some b) :
    b.gates = emit i 0 (i+banks.length) (rows banks) ∧
    i+b.slots.length = i+banks.length+cost (rows banks) ∧
    ∀ bs ∈ banks, bs ≠ [] := by
  obtain ⟨ok,_,_,rfl⟩ := built pass
  exact ⟨rfl,by simp [layout,Nat.add_assoc],fun bs mem => (ok bs mem).1⟩

theorem limits (pass : build banks i = some b) :
    i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧
    ∀ g ∈ b.gates, ∀ x ∈ g.reads, x < i+b.slots.length := by
  obtain ⟨_,size,count,rfl⟩ := built pass
  refine ⟨size,count,?_⟩
  have safe : PermutationTape.Inside 0 (i+(layout banks i (rows banks)).slots.length)
      (emit i 0 (i+banks.length) (rows banks)) := by
    apply UnitFlow.emit_inside (Nat.zero_le _) (by simp [layout,Nat.add_assoc])
    · rintro ⟨k,a⟩ hr
      obtain ⟨bs,hit,_⟩ := row_iff.mp hr
      have := (List.getElem?_eq_some_iff.mp hit).choose
      simp [layout]; omega
    · rintro ⟨k,a⟩ hr x hx
      obtain ⟨bs,hit,ha⟩ := row_iff.mp hr
      have := before pass x ⟨bs,List.mem_of_getElem? hit,a,ha,hx⟩
      simp [layout]; omega
  exact fun g hg x hx => (safe g hg x hx).2

private theorem first {bs : List (List Nat)} (ne : bs ≠ []) : bs.headD [] ∈ bs := by
  cases bs with
  | nil => contradiction
  | cons => exact List.mem_cons_self

private theorem targets (valid : ∀ bs ∈ banks, bs ≠ []) :
    (∀ r ∈ rows banks, (r.2.map v).sum = v (i+r.1)) ↔
      Aligned banks v ∧ Compare.Stores v i (totals banks v) := by
  constructor
  · intro all
    constructor
    · intro bs hb a ha c hc
      obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp hb
      exact (all _ (row_iff.mpr ⟨_,hit,ha⟩)).trans (all _ (row_iff.mpr ⟨_,hit,hc⟩)).symm
    · rw [Compare.stores_values]
      intro k h
      have lt : k < banks.length := by simpa [totals] using h
      simp only [totals,List.getElem_map]
      exact (all _ (row_iff.mpr ⟨_,List.getElem?_eq_getElem lt,
        first (valid _ (List.getElem_mem lt))⟩)).symm
  · rintro ⟨same,store⟩ ⟨k,a⟩ hr
    obtain ⟨bs,hit,ha⟩ := row_iff.mp hr
    have hb := List.mem_of_getElem? hit
    have total := (Compare.stores_values ..).mp store k (by
      simpa [totals] using (List.getElem?_eq_some_iff.mp hit).choose)
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    simp only [totals,List.getElem_map] at total
    exact (same _ hb _ ha _ (first (valid _ hb))).trans total.symm

theorem exact_iff (pass : build banks i = some b) :
    Accept b.gates v ↔ Aligned banks v ∧ Compare.Stores v i (b.inputs v) := by
  have valid := (emitted pass).2.2
  obtain ⟨_,_,_,rfl⟩ := built pass
  simp only [layout,UnitFlow.emit_iff,Nat.zero_add,targets valid,Compare.stores_append,
    totals,List.length_map,and_assoc]

theorem sound (pass : build banks i = some b) (ok : Accept b.gates v) :
    Aligned banks v ∧ Compare.Stores v i (b.inputs v) :=
  (exact_iff pass).mp ok

theorem complete (pass : build banks i = some b) (same : Aligned banks v)
    (stored : Compare.Stores v i (b.inputs v)) : Accept b.gates v :=
  (exact_iff pass).mpr ⟨same,stored⟩

theorem congr (pass : build banks i = some b)
    (eq : ∀ x, Reads banks x → v x = w x) : b.inputs v = b.inputs w := by
  obtain ⟨valid,_,_,rfl⟩ := built pass
  have same (bs) (hb : bs ∈ banks) (a : List Nat) (ha : a ∈ bs) : a.map v = a.map w :=
    List.map_congr_left fun x hx => eq x ⟨bs,hb,a,ha,hx⟩
  simp only [layout,totals,scratch,List.flatMap_def]
  refine _root_.congr (congrArg List.append (List.map_congr_left ?_)) (congrArg List.flatten (List.map_congr_left ?_))
  · exact fun bs hb => congrArg List.sum (same bs hb _ (first (valid bs hb).1))
  · rintro ⟨k,a⟩ hr
    obtain ⟨bs,hit,ha⟩ := row_iff.mp hr
    exact congrArg BalancedSum.sums (same bs (List.mem_of_getElem? hit) a ha)

theorem binding (pass : build banks i = some b) (v : Values) :
    Binds b.slots (b.inputs v) (b.inputs v) := by
  obtain ⟨_,_,_,rfl⟩ := built pass
  have bind := PermutationTape.variableCells ((layout banks i (rows banks)).inputs v)
  simpa only [layout,List.length_append,UnitFlow.scratch_length,totals,List.length_map] using bind

theorem bound (pass : build banks i = some b) (small : Small banks v) :
    Binds b.slots (b.inputs v) (b.inputs v) ∧ ∀ x ∈ b.inputs v, x ≤ 1 := by
  refine ⟨binding pass v,?_⟩
  obtain ⟨valid,_,_,rfl⟩ := built pass
  simp only [layout,totals,List.forall_mem_append,List.forall_mem_map,
    scratch,List.forall_mem_flatMap]
  constructor
  · exact fun bs hb => small _ hb _ (first (valid bs hb).1)
  · rintro ⟨k,a⟩ hr x hx
    obtain ⟨bs,hit,ha⟩ := row_iff.mp hr
    exact Nat.le_trans (BalancedSum.sums_bound _ x hx) (small bs (List.mem_of_getElem? hit) a ha)

theorem size (pass : build banks i = some b) :
    b.slots.length = banks.length + cost (rows banks) ∧
    b.gates.length = (banks.map List.length).sum + cost (rows banks) := by
  obtain ⟨_,_,_,rfl⟩ := built pass
  simp only [layout,List.length_replicate,gate_count,true_and]
  have count : (rows banks).length = (banks.map List.length).sum := by
    rw [rows,List.length_flatMap]
    conv => rhs; rw [← List.zipIdx_map_fst 0 banks]
    simp only [List.map_map,List.length_map,Function.comp_def]
  rw [count]

theorem canonical (pass : build banks i = some b) (ok : Accept b.gates v) :
    PermutationTape.payload v i b.slots = b.inputs v := by
  apply PermutationTape.bound_words (binding pass v)
  intro k x hk
  obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact (Compare.stores_values ..).mp (sound pass ok).2 k inside

#print axioms canonical
#print axioms size
#print axioms exact_iff
#print axioms sound
#print axioms complete
#print axioms bound
#print axioms limits
#print axioms congr

-- Three lanes can select the same method at different leaf positions.
-- An absent selector forces zero, and both shared targets and all
-- intermediate sums must agree with the encoder.
#guard Id.run do
  let banks : Banks := [[[0,1,2],[3,4,5],[6]],[[7],[],[8]]]
  let some b := build banks 9 | return false
  unless b.slots.length == 4 && b.gates.length == 8 do return false
  for xs in [[1,0,0,0,0,1,1,0,0], [0,0,1,1,0,0,1,0,0],
      [1,0,0,0,0,1,0,0,0], [0,0,0,0,0,0,0,1,1]] do
    let p : Plan := ⟨256,xs.map some ++ b.slots,b.gates⟩
    let valid := xs[6]? == some 1
    let expected := b.inputs (values xs)
    for mask in [:16] do
      let words := (List.range 4).map fun j => (mask.testBit j).toNat
      unless check p words == (valid && words == expected) do return false
  return (build [[]] 1).isNone && (build [[[1]]] 1).isNone &&
    (build banks 4093).isNone && (build [[[]]] 4095).isSome

end No.Marginal
