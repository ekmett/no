import PermutationTuples

/- Collapse a nonempty set of aligned rows to one joint typed row.
   The inverse of any member's slot permutation reads back the same
   root order. An explicit member pin therefore fixes the entire row. -/
namespace No.PermutationRelation.Aligned
set_option autoImplicit false
open Permutation

variable {α : Type} {n : Nat} {c : Aligned α} {cs : List (Aligned α)} {xs : List Nat}

def root (c : Aligned α) (js : List Nat) :=
  let back := (inverse c.slots).toArray
  js.map fun j => back[j]?.getD back.size

theorem root_inputs (fit : c.Fits n) (perm : xs.Perm (List.range n)) :
    c.root (c.inputs xs) = xs := by
  unfold root inputs
  simp only [List.map_map,Function.comp_def,List.getElem?_toArray]
  refine Eq.trans (List.map_congr_left ?_) (List.map_id xs)
  intro j mem
  have inside : j < c.slots.length := by
    rw [fit.1.length_eq,List.length_range]
    exact List.mem_range.mp (perm.subset mem)
  have hit := List.getElem?_eq_getElem inside
  simp [hit,inverse_at fit.1 hit]

def joint (n : Nat) (cs : List (Aligned α)) : Row (Column α) :=
  ⟨supplies n cs,demands n cs,none⟩

theorem joint_size (n : Nat) (cs : List (Aligned α)) :
    (joint n cs).supply.length = n := by simp [joint,supplies]

theorem joint_iff (fit : ∀ c ∈ cs, c.Fits n) :
    (joint n cs).Allows xs ↔ Solution n cs xs := by
  simp [Row.Allows,joint,assigned_iff fit]

#print axioms joint_iff
#print axioms root_inputs
end No.PermutationRelation.Aligned
