import LimbLayout

/- Every digit is pinned by an exact small literal or paired with
   its own complement. Complement allocation skips literal slots. -/
namespace No.LimbLayout
open LimbDigits
set_option autoImplicit false

private theorem protected_at (w : Nat) (slots : Record.Slots) (i b j : Nat)
    (hi : j < slots.length * count w) :
    (∃ k, (digitSlots w slots)[j]? = some (some k) ∧ k < 2^120) ∨
      ((digitSlots w slots)[j]? = some none ∧
        ∃ c k, Gate.add (i+j) c k ∈ bounds w slots i b ∧ (k = 3 ∨ k = 4)) := by
  induction slots generalizing i b j with
  | nil => simp at hi
  | cons x slots ih =>
    rw [List.length_cons,Nat.succ_mul] at hi
    cases x with
    | some x =>
      simp only [digitSlots,List.flatMap_cons,bounds]
      by_cases small : j < count w
      · left
        refine ⟨digit x j,?_,Nat.lt_of_lt_of_le (digit_small _ _)
          (Nat.pow_le_pow_right (by decide) (by decide))⟩
        rw [List.getElem?_append_left (by simpa [digits] using small)]
        simp [digits,small]
      · rw [List.getElem?_append_right (by simp [digits]; omega)]
        simp only [List.length_map,digits,List.length_range]
        have prev := ih (i+count w) b (j-count w) (by omega)
        rw [show i+count w+(j-count w) = i+j by omega] at prev
        exact prev
    | none =>
      simp only [digitSlots,List.flatMap_cons,bounds]
      by_cases small : j < count w
      · right
        rw [List.getElem?_append_left (by simpa using small)]
        refine ⟨by simp [small],b+j,_,List.mem_append_left _ (List.mem_map.mpr
          ⟨j,List.mem_range.mpr small,rfl⟩),?_⟩
        split <;> simp
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate]
        have prev := ih (i+count w) (b+count w) (j-count w) (by omega)
        rw [show i+count w+(j-count w) = i+j by omega] at prev
        rcases prev with pin|⟨slot,c,k,mem,index⟩
        · exact Or.inl pin
        · exact Or.inr ⟨slot,c,k,List.mem_append_right _ mem,index⟩

theorem digit_protected {w j : Nat} {slots : Record.Slots} (lo : 6 ≤ j)
    (hi : j < 6 + slots.length * count w) :
    (∃ k, (front w slots)[j]? = some (some k) ∧ k < 2^120) ∨
      ((front w slots)[j]? = some none ∧
        ∃ c k, Gate.add j c k ∈ boundGates w slots ∧ (k = 3 ∨ k = 4)) := by
  unfold front boundGates
  rw [List.getElem?_append_left (by simp [constants,digitSlots_length]; omega),
    List.getElem?_append_right (by simpa [constants] using lo)]
  have h := protected_at w slots 6 (6 + slots.length * count w) (j-6) (by omega)
  rw [Nat.add_sub_of_le lo] at h
  exact h

#print axioms digit_protected
end No.LimbLayout
