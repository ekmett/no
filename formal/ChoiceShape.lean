import ChoiceTape

/- Every live ordinal occupies exactly three slots. Forced choices
   have no row, so they cannot leave an unaccounted slot. -/
namespace No.ChoiceTape
set_option autoImplicit false

theorem row_shape {ns : List Nat} {i : Nat} {b : Block}
    (hit : build ns i = some b) :
    (∀ g ∈ b.gates, ∃ j n, n ∈ ns ∧ 1 < n ∧ g = Gate.add (j+1) (j+2) j ∧
      i ≤ j ∧ b.slots[j-i]? = some (some (n-1))) ∧
    (∀ j, j < b.slots.length → ∃ k n, n ∈ ns ∧ 1 < n ∧ i ≤ k ∧
      Gate.add (k+1) (k+2) k ∈ b.gates ∧ b.slots[k-i]? = some (some (n-1)) ∧
      (j+i = k ∨ j+i = k+1 ∨ j+i = k+2)) := by
  induction ns generalizing i b with
  | nil =>
    simp [build,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨_,rfl⟩ := hit
    exact ⟨(fun _ h => nomatch h), fun j h => False.elim (Nat.not_lt_zero j h)⟩
  | cons n ns ih =>
    simp [build,guard,Option.bind_eq_some_iff,required,variableCount] at hit
    obtain ⟨space,⟨pos,_,valid⟩,rfl⟩ := hit
    have next (j : Nat) (room : j + required ns ≤ 4096) :
        ∃ result, build ns j = some result := by
      simpa [build,guard,Option.bind_eq_some_iff,room] using valid
    match n with
    | 0 => contradiction
    | 1 =>
      obtain ⟨_,ok⟩ := next i (by simpa [required,variableCount,List.countP_cons] using space)
      have tail := ih ok
      simp [build,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,rfl⟩ := ok
      constructor
      · intro g hg
        obtain ⟨j,m,mem,rest⟩ := tail.1 g hg
        exact ⟨j,m,List.mem_cons_of_mem _ mem,rest⟩
      · intro j lt
        obtain ⟨k,m,mem,rest⟩ := tail.2 j lt
        exact ⟨k,m,List.mem_cons_of_mem _ mem,rest⟩
    | n+2 =>
      obtain ⟨_,ok⟩ := next (i+3) (by
        simp at space
        unfold required variableCount
        omega)
      have tail := ih ok
      simp [build,guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,rfl⟩ := ok
      constructor
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|later
        · exact ⟨i,n+2,List.mem_cons_self,by omega,rfl,Nat.le_refl _,by rw [Nat.sub_self]; rfl⟩
        obtain ⟨k,m,mem,live,eq,le,pin⟩ := tail.1 g later
        refine ⟨k,m,List.mem_cons_of_mem _ mem,live,eq,by omega,?_⟩
        rw [show k-i = k-(i+3)+3 by omega]
        exact pin
      · intro j lt
        by_cases first : j < 3
        · exact ⟨i,n+2,List.mem_cons_self,by omega,Nat.le_refl _,List.mem_cons_self,
            by rw [Nat.sub_self]; rfl,by omega⟩
        obtain ⟨k,m,mem,live,le,gate,pin,offset⟩ := tail.2 (j-3) (by
          change j < _ + 1 + 1 + 1 at lt
          omega)
        refine ⟨k,m,List.mem_cons_of_mem _ mem,live,by omega,
          List.mem_cons_of_mem _ gate,?_,by omega⟩
        rw [show k-i = k-(i+3)+3 by omega]
        exact pin

#print axioms row_shape
end No.ChoiceTape
