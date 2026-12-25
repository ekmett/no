import ResidualSweep

/- Fresh nonlinear results occupy the suffix of the affine tape buffer.
   A sparse sweep sees them in gate order, the buffer in declaration order.
   Both orders must count exactly the same changes of natural numbers. -/
namespace No.Boundary
open Record AffineTape ResidualSweep

private theorem same_output {d e : Def} (h : d.gate = e.gate) : d.z = e.z := by
  cases a : d.op <;> cases b : e.op <;> simp [Def.gate,a,b] at h <;> exact h.2.2

private theorem no_definition {slots seen g} (row : Wiring.layout g = none) (mode : Purpose) :
    select mode slots seen g = none := by
  cases h : select mode slots seen g with
  | none => rfl
  | some d =>
    rw [← (selected h).1] at row
    cases op : d.op <;> simp [Def.gate,op,Wiring.layout] at row

-- A comparison advances seen in both projections. A public left
-- multiplier can reverse the operands, so compare destinations only.
private theorem split_outputs (slots j gs seen live) :
    ((scan .affine slots gs seen).map Def.z ++
      ((timeline slots j gs seen live).filterMap Event.product).map Def.z).Perm
        ((scan .opening slots gs seen).map Def.z) := by
  induction gs generalizing seen live with
  | nil => exact .nil
  | cons g gs ih =>
    rw [scan,scan,collectGates,collectGates,timeline]
    cases row : Wiring.layout g with
    | none =>
      rw [no_definition row .opening,no_definition row .affine]
      exact ih _ _
    | some r =>
      specialize ih (seen.insertMany g.reads) (g.reads ++ live)
      cases a : select .affine slots seen g with
      | none =>
        cases select .opening slots seen g with
        | none => exact ih
        | some d => exact List.perm_middle.trans (List.Perm.cons d.z ih)
      | some d =>
        obtain ⟨e,also,eq⟩ := also_defined a
        rw [also]
        simp only [List.map_cons,same_output eq]
        exact List.Perm.cons d.z ih

theorem affine_hidden {p : Plan} {i} (h : i ∈ (definitions .affine p).map Def.z) :
    i ∈ (definitions .opening p).map Def.z :=
  (split_outputs p.slots.toArray .x p.gates ∅ []).subset (List.mem_append_left _ h)

private theorem separate (p : Plan) (j : Extraction.Slot) :
    ((definitions .affine p).map Def.z ++
      ((timeline p.slots.toArray j p.gates ∅ []).filterMap Event.product).map Def.z).Nodup :=
  (split_outputs ..).symm.nodup (ordered .opening p).nodup

theorem product_not_affine {p : Plan} {j : Extraction.Slot} {t : Event} {d : Def}
    (mem : t ∈ timeline p.slots.toArray j p.gates ∅ []) (hit : t.product = some d) :
    d.z ∉ (definitions .affine p).map Def.z := by
  intro overlap
  have prod := List.mem_map_of_mem (f := Def.z) (List.mem_filterMap.mpr ⟨t,mem,hit⟩)
  exact (List.nodup_append.mp (separate p j)).2.2 _ overlap _ prod rfl

private def marked (tx ad : Slots) (i : Nat) : Bool :=
  (tx[i]?.join).isSome && ad[i]? == some none

def cutOrder (p : Plan) : List Nat :=
  (List.range p.slots.length).filter (marked (mask p.slots (definitions .opening p))
    (mask p.slots (definitions .affine p)))

private theorem cuts_map {tx ad : Slots} {xs : List Nat}
    (a : xs.length = tx.length) (b : xs.length = ad.length) :
    cuts tx ad xs = ((List.range xs.length).filter (marked tx ad)).map (values xs) := by
  induction xs generalizing tx ad with
  | nil => cases tx <;> cases ad <;> simp_all [cuts]
  | cons x xs ih =>
    cases tx with
    | nil => simp at a
    | cons u us =>
      cases ad with
      | nil => simp at b
      | cons v vs =>
        have tail := ih (tx := us) (ad := vs) (by simpa using a) (by simpa using b)
        cases u <;> cases v <;>
          simp [List.range_succ_eq_map,List.filter_map,List.map_map,Function.comp_def,
            marked,cuts,values] at tail ⊢ <;> rw [tail] <;> rfl

theorem suffix_map {p : Plan} {xs : List Nat} (h : xs.length = p.slots.length) (data : List Nat) :
    (tapeInputs p data xs).drop data.length = (cutOrder p).map (values xs) := by
  rw [tapeInputs,List.drop_left,cuts_map (by simp [mask,h]) (by simp [mask,h]),h]
  rfl

theorem mem_cutOrder (p : Plan) (i : Nat) :
    i ∈ cutOrder p ↔ i ∈ (definitions .opening p).map Def.z ∧
      i ∉ (definitions .affine p).map Def.z := by
  simp only [cutOrder,List.mem_filter,List.mem_range,marked]
  by_cases op : i ∈ (definitions .opening p).map Def.z
  · have slot := private_slot .opening p i op
    have inside : i < p.slots.length := (List.getElem?_eq_some_iff.mp slot).choose
    simp only [mask,List.getElem?_mapIdx,slot]
    simp [op,inside,-List.mem_map]
  · cases slot : p.slots[i]? with
    | none => simp [mask,slot,op,-List.mem_map]
    | some v =>
      cases v <;> by_cases af : i ∈ (definitions .affine p).map Def.z <;>
        simp [mask,slot,op,af,-List.mem_map]

theorem product_permutation (p : Plan) (j : Extraction.Slot) :
    (cutOrder p).Perm
      (((timeline p.slots.toArray j p.gates ∅ []).filterMap Event.product).map Def.z) := by
  have sep := (List.nodup_append.mp (separate p j)).2
  have sorted : (cutOrder p).Nodup := List.Pairwise.filter _ List.nodup_range
  apply List.perm_iff_count.mpr
  intro i
  have either := (split_outputs p.slots.toArray j p.gates ∅ []).mem_iff (a := i)
  rw [List.mem_append] at either
  rw [sorted.count,sep.1.count]
  have same : i ∈ cutOrder p ↔
      i ∈ ((timeline p.slots.toArray j p.gates ∅ []).filterMap Event.product).map Def.z := by
    rw [mem_cutOrder, definitions, ← either]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun aff => sep.2 _ aff _ h rfl⟩⟩
  simp only [same]

private theorem zip_counts (xs ys : Values) (ids : List Nat) :
    ((ids.map xs).zip (ids.map ys)).countP (fun pair => pair.1 != pair.2) =
      ids.countP (fun i => xs i != ys i) := by
  induction ids with
  | nil => rfl
  | cons i ids ih => simp [List.countP_cons,ih]

private theorem product_counts (f : Nat → Bool) (es : List Event) :
    ((es.filterMap Event.product).map Def.z).countP f =
      es.countP (fun e => e.product.any (fun d => f d.z)) := by
  induction es with
  | nil => rfl
  | cons e es ih => cases h : e.product <;> simp [List.countP_cons,h,ih]

theorem changed_count {p : Plan} {xs ys : List Nat} (h : xs.length = p.slots.length)
    (k : ys.length = p.slots.length) (j : Extraction.Slot) :
    let a := (tapeInputs p (pack p xs) xs).drop (pack p xs).length
    let b := (tapeInputs p (pack p ys) ys).drop (pack p ys).length
    (a.zip b).countP (fun pair => pair.1 != pair.2) =
      (timeline p.slots.toArray j p.gates ∅ []).countP
        (fun e => e.product.any (fun d => values xs d.z != values ys d.z)) := by
  simp only [suffix_map h,suffix_map k,zip_counts,(product_permutation p j).countP_eq,
    product_counts]

#print axioms product_not_affine
#print axioms product_permutation
#print axioms changed_count

end No.Boundary
