import Std

/- Exact coverage of a finite list, shared by answer enumeration,
   native pools and public randomness layouts. -/
namespace No.AnswerSupport

-- A cover of a distinct list with the same size has neither omissions
-- nor extra ranks. The independent enumerator may use a different order.
theorem perm_of_cover [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (len : xs.length = ys.length) (cover : xs ⊆ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simp [List.length_eq_zero_iff.mp len.symm]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have h : x ∈ ys := cover (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨h,ih tail (by simp [List.length_erase_of_mem h,← len]) ?_⟩
    intro y hy
    have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (cover (by simp [hy]))

#print axioms perm_of_cover
end No.AnswerSupport
