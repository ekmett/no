import Std

/- Grouping by a projection retains every source occurrence, including
   duplicates. Its keys alone forget multiplicity. -/
namespace No.Grouped

variable {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]

theorem lookup (f : α → κ) (xs : List α) (k : κ) :
    (xs.groupByKey f)[k]?.getD [] = xs.filter (fun x => f x == k) := by
  induction xs with
  | nil => simp [List.groupByKey]
  | cons x xs ih =>
    simp only [List.groupByKey,List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getElem?_alter,List.filter_cons]
    split
    · next h => rw [beq_iff_eq.mp h]; simp [ih]
    · exact ih

theorem mem (f : α → κ) (xs : List α) (k : κ) :
    k ∈ (xs.groupByKey f).keys ↔ ∃ x ∈ xs, f x = k := by
  simp only [Std.HashMap.mem_keys]
  induction xs with
  | nil => simp [List.groupByKey]
  | cons x xs ih =>
    simp only [List.groupByKey,List.foldr_cons] at ih ⊢
    rw [Std.HashMap.mem_alter]
    simp [beq_iff_eq,ih]
    grind

theorem size (f : α → κ) (xs : List α) : (xs.groupByKey f).size ≤ xs.length := by
  induction xs with
  | nil => simp [List.groupByKey]
  | cons x xs ih =>
    simp only [List.groupByKey,List.foldr_cons,List.length_cons] at ih ⊢
    rw [Std.HashMap.size_alter]
    split
    · omega
    · split <;> omega

theorem gather {α β : Type} [BEq α] [LawfulBEq α] (key : β → α) (ks : List α)
    (unique : ks.Nodup) (items : List β) (cover : ∀ f ∈ items, key f ∈ ks) :
    (ks.flatMap fun k => items.filter fun f => key f == k).Perm items := by
  induction ks generalizing items with
  | nil =>
    have empty : items = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun f h => List.not_mem_nil (cover f h))
    simp [empty]
  | cons k ks ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp unique
    let rest := items.filter fun f => !(key f == k)
    have right := ih nd rest (by
      intro f h
      simp [rest] at h
      exact (List.mem_cons.mp (cover f h.1)).resolve_left h.2)
    have eq : (ks.flatMap fun k => items.filter fun f => key f == k) =
        (ks.flatMap fun k => rest.filter fun f => key f == k) := by
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro s hs
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro f _
      by_cases h : key f = k
      · have ne : k ≠ s := fun same => miss (same ▸ hs)
        simp [h,ne]
      · simp [h]
    rw [List.flatMap_cons,eq]
    exact (right.append_left _).trans (List.filter_append_perm _ _)

#print axioms gather
#print axioms lookup
#print axioms mem
#print axioms size
end No.Grouped
