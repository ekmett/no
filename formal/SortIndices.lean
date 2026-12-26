import ObservationPool

namespace No.ObservationHorizon
set_option autoImplicit false

-- If the tag is absent, any block witnesses the implication.
-- The row list must be inhabited, but individual widths may be zero.
theorem common_block {α : Type} {rows : List α} {tag : α → Nat} {width : α → Nat}
    (distinct : (rows.map tag).Nodup) (nonempty : rows ≠ []) (k : Nat) :
    ∃ b ∈ sortBlocks (rows.map width), ∀ i : Nat,
      (rows.flatMap (fun r => List.replicate (width r) (tag r)))[i]? = some k → i ∈ b := by
  suffices ∃ b ∈ sortBlocks (rows.map width), ∀ i : Nat,
      (rows.flatMap (fun r => List.replicate (width r) (tag r)))[i]? = some k → 0+i ∈ b by
    simpa using this
  unfold sortBlocks
  generalize 0 = base
  induction rows generalizing base with
  | nil => contradiction
  | cons r rs ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    rw [List.map_cons,List.flatMap_cons]
    by_cases later : k ∈ rs.map tag
    · obtain ⟨b,hit,inside⟩ := ih distinct.2 (by rintro rfl; contradiction) (base+width r)
      refine ⟨b,List.mem_cons_of_mem _ hit,?_⟩
      intro i found
      by_cases early : i < width r
      · rw [List.getElem?_append_left (by simpa using early)] at found
        have same := (List.mem_replicate.mp (List.mem_of_getElem? found)).2
        exact False.elim (distinct.1 (same ▸ later))
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt early),
        List.length_replicate] at found
      rw [show base+i = base+width r+(i-width r) by omega]
      exact inside _ found
    · refine ⟨List.range' base (width r),List.mem_cons_self,?_⟩
      intro i found
      by_cases early : i < width r
      · exact List.mem_range'_1.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left early _⟩
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt early)] at found
      obtain ⟨x,member,here⟩ := List.mem_flatMap.mp (List.mem_of_getElem? found)
      exact False.elim (later (List.mem_map.mpr ⟨x,member,(List.mem_replicate.mp here).2.symm⟩))

#print axioms common_block
end No.ObservationHorizon
