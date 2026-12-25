import AffineProjection

/- Component sizes count original coordinates, including those whose
   path already goes through a non-root node. Reflections and translations
   affect the reconstructed values but never the membership count. -/
namespace No.AffineView.Forest

def size (f : Forest) (ids : List Nat) (k : Nat) :=
  (ids.filter fun i => f.root i == k).length

theorem size_start {ids : List Nat} (distinct : ids.Nodup) {i : Nat} (hit : i ∈ ids) :
    start.size ids i = 1 := by
  simpa only [size,start,id_eq,List.count_eq_countP,List.countP_eq_length_filter,if_pos hit]
    using distinct.count (a:=i)

theorem size_pos (f : Forest) {ids : List Nat} {i : Nat} (hit : i ∈ ids) :
    0 < f.size ids (f.root i) :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hit,by simp⟩)

theorem size_le (f : Forest) (ids : List Nat) (i : Nat) : f.size ids i ≤ ids.length :=
  List.length_filter_le _ _

theorem owner_attach (f : Forest) (e : Equation) (i : Nat) :
    (f.attach e).root i = e.y ↔ f.root i = e.x ∨ f.root i = e.y := by
  simp only [attach]
  split <;> grind

private theorem size_cons (f : Forest) (ids : List Nat) (i k : Nat) :
    f.size (i::ids) k = f.size ids k + if f.root i = k then 1 else 0 := by
  by_cases h : f.root i = k <;> simp [size,h]

theorem size_attach {e : Equation} (different : e.x ≠ e.y) (f : Forest)
    (ids : List Nat) (k : Nat) :
    (f.attach e).size ids k = if k = e.x then 0 else if k = e.y then
      f.size ids e.x + f.size ids e.y else f.size ids k := by
  induction ids with
  | nil => simp [size]
  | cons i ids ih =>
    rw [size_cons,ih]
    simp only [size_cons,attach]
    grind

theorem sum_le {e : Equation} (different : e.x ≠ e.y) (f : Forest) (ids : List Nat) :
    f.size ids e.x + f.size ids e.y ≤ ids.length := by
  simpa [size_attach different, Ne.symm different] using (f.attach e).size_le ids e.y

theorem size_double {e : Equation} (different : e.x ≠ e.y) (f : Forest) (ids : List Nat)
    (small : f.size ids e.x ≤ f.size ids e.y) :
    2 * f.size ids e.x ≤ (f.attach e).size ids e.y := by
  rw [size_attach different,if_neg (Ne.symm different),if_pos rfl]
  omega

#print axioms size_start
#print axioms size_attach
#print axioms sum_le
#print axioms size_double
end No.AffineView.Forest
