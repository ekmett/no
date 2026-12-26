import Record

/- Absolute addresses and ordered values of a single one-hot row.
   Even when two positions share a label, their ordinals are distinct. -/
namespace No.OneHot
set_option autoImplicit false

variable {v : Values} {i n j : Nat}

def hot (n j : Nat) := List.replicate j 0 ++ 1 :: List.replicate (n-(j+1)) 0

def wireValues (v : Values) (i n : Nat) := (List.range' i n).map v

theorem wires_add (v : Values) (i n m : Nat) :
    wireValues v i (n+m) = wireValues v i n ++ wireValues v (i+n) m := by
  rw [wireValues,← List.range'_append_1,List.map_append]
  rfl

@[simp] theorem wires_len : (wireValues v i n).length = n := by
  simp [wireValues]

theorem zero_iff {xs : List Nat} :
    xs.sum = 0 ↔ xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,Nat.add_eq_zero,ih,List.length_cons,List.replicate_succ]
    simp

theorem hot_length (h : j < n) : (hot n j).length = n := by
  simp [hot]
  omega

theorem hot_idx (n j : Nat) : (hot n j).idxOf 1 = j := by
  simp [hot,List.idxOf_append,List.mem_replicate]

theorem hot_sum (n j : Nat) : (hot n j).sum = 1 := by
  simp [hot,List.sum_append_nat,List.sum_replicate_nat]

private theorem unit {xs : List Nat} (h : xs.sum = 1) :
    ∃ k < xs.length, xs = hot xs.length k := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons] at h
    by_cases off : x = 0
    · obtain ⟨k,lt,eq⟩ := ih (by omega)
      exact ⟨k+1,by simp [lt],by
        simp only [hot,List.length_cons,List.replicate_succ,List.cons_append,
          Nat.succ_sub_succ_eq_sub]
        rw [List.cons.injEq]; exact ⟨off,eq⟩⟩
    · exact ⟨0,by simp,by
        simp only [hot,List.length_cons,List.replicate_zero,List.nil_append,
          Nat.succ_sub_succ_eq_sub]
        rw [List.cons.injEq]; exact ⟨by omega,zero_iff.mp (by omega)⟩⟩

theorem hot_iff :
    (wireValues v i n).sum = 1 ∧ (wireValues v i n).idxOf 1 = j ↔
      j < n ∧ wireValues v i n = hot n j := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨k,lt,eq⟩ := unit h
    rw [wires_len] at lt eq
    rw [eq,hot_idx]
    exact ⟨lt,rfl⟩
  · rintro ⟨_,eq⟩
    rw [eq,hot_sum,hot_idx]
    trivial

#print axioms hot_iff
#print axioms hot_length
#print axioms wires_add
end No.OneHot
