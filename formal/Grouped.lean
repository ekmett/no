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

#print axioms lookup
#print axioms mem
#print axioms size
end No.Grouped
