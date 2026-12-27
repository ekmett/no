import ChoiceSearch

namespace No.ChoiceRelation.Cover
set_option autoImplicit false
open Std (TreeMap)

private structure Ranked (xs : List Nat) (m : TreeMap Nat Nat) : Prop where
  member : ∀ a, a ∈ m ↔ a ∈ xs
  bound : ∀ a ∈ xs, m.getD a 0 < m.size
  unique : ∀ a ∈ xs, ∀ b ∈ xs, m.getD a 0 = m.getD b 0 → a = b

-- A fresh key gets exactly the old size, strictly beyond every
-- previous rank. Repeated labels leave both size and ranks intact.
private theorem Ranked.add {xs : List Nat} {m : TreeMap Nat Nat} (h : Ranked xs m) (k : Nat) :
    Ranked (xs ++ [k]) (m.insertIfNew k m.size) := by
  obtain ⟨mem, bound, unique⟩ := h
  constructor
  · intro a
    simp only [TreeMap.mem_insertIfNew, Std.compare_eq_iff_eq, mem, List.mem_append, List.mem_singleton]
    grind only
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    simp only [TreeMap.getD_insertIfNew, TreeMap.size_insertIfNew, Std.compare_eq_iff_eq, mem]
    grind only
  · intro a ha b hb
    have old := fun (x : a ∈ xs) (y : b ∈ xs) => unique a x b y
    simp only [List.mem_append, List.mem_singleton] at ha hb
    simp only [TreeMap.getD_insertIfNew, Std.compare_eq_iff_eq, mem]
    grind only

private theorem ranked (xs : List Nat) : Ranked xs (ranks xs) := by
  have aux (ys : List Nat) : Ranked ys.reverse (ranks ys.reverse) := by
    induction ys with
    | nil => constructor <;> simp [ranks]
    | cons k ys ih =>
      rw [List.reverse_cons]
      simpa only [ranks, List.foldl_append, List.foldl_cons, List.foldl_nil] using ih.add k
  simpa using aux xs.reverse

theorem rank_lt {xs : List Nat} {a : Nat} (ha : a ∈ xs) :
    (ranks xs).getD a 0 < (ranks xs).size :=
  (ranked xs).bound a ha

theorem rank_eq {xs : List Nat} {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) :
    (ranks xs).getD a 0 = (ranks xs).getD b 0 ↔ a = b :=
  ⟨(ranked xs).unique a ha b hb, fun h => by rw [h]⟩

#print axioms rank_lt
#print axioms rank_eq
end No.ChoiceRelation.Cover
