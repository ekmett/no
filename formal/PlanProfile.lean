import PlanMarkers

/- Projecting through distinct source slots moves the entire multiset
   of marker families on a slot. Sorting just that multiset preserves
   multiplicities, including multiple references to the same key. -/
namespace No.Pattern.Markers

variable {refs : List (Nat × Nat)} {xs ys : List Nat}

theorem profile_count (rs : List (Nat × Nat)) (i key : Nat) :
    (profile rs i).count key = rs.count (key,i) := by
  rw [profile,List.perm_iff_count.mp (List.mergeSort_perm ..)]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,j⟩ := r
    by_cases same : j = i <;> simp [List.count_cons,same,ih]

theorem profile_slot {j i} (nd : xs.Nodup) (entry : xs[j]? = some i) :
    profile (project refs xs) i = profile refs j := by
  have found (r : Nat) (hit : xs[r]? = some i) : r = j :=
    List.getElem?_inj (List.getElem?_eq_some_iff.mp hit).choose nd (hit.trans entry.symm)
  unfold profile
  congr 1
  induction refs with
  | nil => rfl
  | cons r refs ih =>
    obtain ⟨k,n⟩ := r
    unfold project at *
    by_cases same : n = j
    · subst n
      simp [entry,ih]
    · cases hit : xs[n]? with
      | none => simp [hit,same,ih]
      | some y =>
        have diff : y ≠ i := fun eq => same (found n (eq ▸ hit))
        simp [hit,same,diff,ih]

theorem project_count {j i} (nd : xs.Nodup) (entry : xs[j]? = some i) (key : Nat) :
    (project refs xs).count (key,i) = refs.count (key,j) := by
  rw [← profile_count,profile_slot nd entry,profile_count]

private theorem through (nd : xs.Nodup) (refs) :
    xs.map (profile (project refs xs)) = (List.range xs.length).map (profile refs) := by
  apply List.ext_getElem (by simp)
  intro i left right
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  exact profile_slot nd (List.getElem?_eq_getElem _)

private theorem profile_eq {rs ss : List (Nat × Nat)} (perm : rs.Perm ss) (i : Nat) :
    profile rs i = profile ss i := by
  have sorted (xs : List Nat) : xs.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.sorted_mergeSort (le:=fun x y : Nat => decide (x ≤ y))
      (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) xs
  apply List.Perm.eq_of_sorted (le:=(· ≤ ·))
    (fun _ _ _ _ => Nat.le_antisymm) (sorted _) (sorted _)
  apply List.perm_iff_count.mpr
  intro key
  change (profile rs i).count key = (profile ss i).count key
  rw [profile_count,profile_count]
  exact List.perm_iff_count.mp perm _

-- Permuted assignments can present the same markers exactly when
-- every slot receives a name with the same marker multiset.
theorem profile_iff (nd : xs.Nodup) (perm : xs.Perm ys) :
    (project refs xs).Perm (project refs ys) ↔
      xs.map (profile (project refs xs)) = ys.map (profile (project refs xs)) := by
  rw [through nd,perm.length_eq,← through (perm.nodup nd),List.map_inj_left]
  constructor
  · exact fun same i _ => (profile_eq same i).symm
  intro same
  apply List.perm_iff_count.mpr
  rintro ⟨key,i⟩
  by_cases present : i ∈ ys
  · rw [← profile_count,← profile_count,same i present]
  · rw [List.count_eq_zero_of_not_mem (fun hit => present (perm.mem_iff.mp (projected hit).2)),
        List.count_eq_zero_of_not_mem (fun hit => present (projected hit).2)]

#print axioms profile_count
#print axioms profile_slot
#print axioms project_count
#print axioms profile_iff
end No.Pattern.Markers
