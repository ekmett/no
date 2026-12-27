import LiteralAddress

/- Rank within the complement of a finite union of closed intervals.
   A cut for a previously offered spelling can be a singleton.
   Sorting by lower endpoint permits ties and arbitrary overlaps. -/
namespace No.LiteralAddress
set_option autoImplicit false

abbrev Cuts := List (Nat × Nat)

def Sorted (xs : Cuts) :=
  xs.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ p ∈ xs, p.1 ≤ p.2

def Free (xs : Cuts) (x : Nat) :=
  ∀ p ∈ xs, x < p.1 ∨ p.2 < x

-- floor is one past the last covered value. Charge only the part
-- above the previous floor, including the final covered value.
def shift (floor rank : Nat) : Cuts → Nat
  | [] => rank
  | (lo,hi)::xs =>
    if rank < lo then rank
    else if hi < floor then shift floor rank xs
    else shift (hi+1) (rank + (hi+1 - max lo floor)) xs

variable {xs : Cuts} {floor rank r x : Nat}

theorem shift_ge (floor rank : Nat) (xs : Cuts) : rank ≤ shift floor rank xs := by
  induction xs generalizing floor rank with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    rw [shift]
    split
    · exact Nat.le_refl _
    split
    · apply ih
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih _ _)

theorem shift_lt (lt : rank < r) (floor : Nat) (xs : Cuts) :
    shift floor rank xs < shift floor r xs := by
  induction xs generalizing floor rank r with
  | nil => exact lt
  | cons p xs ih =>
    by_cases early : rank < p.1
    · rw [shift,if_pos early]
      exact Nat.lt_of_lt_of_le lt (shift_ge _ _ _)
    simp only [shift,if_neg early,if_neg (show ¬ r < p.1 by omega)]
    split <;> apply ih <;> omega

private theorem sorted_cons {p : Nat × Nat} (s : Sorted (p::xs)) :
    p.1 ≤ p.2 ∧ (∀ q ∈ xs, p.1 ≤ q.1) ∧ Sorted xs := by
  obtain ⟨head,rest⟩ := List.pairwise_cons.mp s.1
  exact ⟨s.2 p (by simp),head,rest,fun q h => s.2 q (by simp [h])⟩

theorem shift_free (s : Sorted xs) (ok : floor ≤ rank) :
    Free xs (shift floor rank xs) := by
  induction xs generalizing floor rank with
  | nil => simp [Free]
  | cons p xs ih =>
    obtain ⟨_,low,sorted⟩ := sorted_cons s
    rw [shift]
    simp only [Free,List.forall_mem_cons]
    split
    · exact ⟨Or.inl (by omega),fun q h => Or.inl (Nat.lt_of_lt_of_le (by omega) (low q h))⟩
    split
    · exact ⟨Or.inr (Nat.lt_of_lt_of_le (by omega) (shift_ge _ _ _)),ih sorted ok⟩
    · exact ⟨Or.inr (Nat.lt_of_lt_of_le (by omega) (shift_ge _ _ _)),ih sorted (by omega)⟩

theorem shift_onto (s : Sorted xs) (ok : floor ≤ x) (free : Free xs x) :
    ∃ rank, floor ≤ rank ∧ rank ≤ x ∧ shift floor rank xs = x := by
  induction xs generalizing floor with
  | nil => exact ⟨x,ok,Nat.le_refl _,rfl⟩
  | cons p xs ih =>
    obtain ⟨lo,_,sorted⟩ := sorted_cons s
    have tail : Free xs x := fun q h => free _ (by simp [h])
    rcases free p (by simp) with early | late
    · exact ⟨x,ok,Nat.le_refl _,by rw [shift,if_pos early]⟩
    by_cases overlap : p.2 < floor
    · obtain ⟨r,lb,ub,hit⟩ := ih sorted ok tail
      exact ⟨r,lb,ub,by rw [shift,if_neg (by omega),if_pos overlap,hit]⟩
    obtain ⟨r,lb,ub,hit⟩ := ih (floor:=p.2+1) sorted late tail
    let gap := p.2+1 - max p.1 floor
    refine ⟨r-gap,by unfold gap; omega,by omega,?_⟩
    rw [shift,if_neg (by unfold gap; omega),if_neg overlap]
    rw [show r-gap+(p.2+1 - max p.1 floor) = r by unfold gap; omega,hit]

theorem shift_exact (s : Sorted xs) :
    Free xs x ↔ ∃ rank, rank ≤ x ∧ shift 0 rank xs = x ∧
      ∀ j, shift 0 j xs = x → j = rank := by
  constructor
  · intro free
    obtain ⟨r,_,le,hit⟩ := shift_onto s (Nat.zero_le _) free
    refine ⟨r,le,hit,?_⟩
    intro j h
    rcases Nat.lt_trichotomy j r with lt|eq|gt
    · have := shift_lt lt 0 xs; omega
    · exact eq
    · have := shift_lt gt 0 xs; omega
  · rintro ⟨r,_,rfl,_⟩
    exact shift_free s (Nat.zero_le _)

open RangeBound
open Window (Bits)

-- Every remaining magnitude has a finite address even between
-- weighted menus. Numbering only the gaps can shorten its code.
theorem available {past future : List Request} (before : Address.Legal past)
    (after : Address.Legal future) (s : Sorted xs) (free : Free xs x) :
    ∃ (r : Nat) (input : Bits) (v : Window),
      shift 0 r xs = x ∧ (encode r).length ≤ 2*(x+1).log2+1 ∧
      input.length ≤ 32*(past.length+(encode r).length+future.length+1) ∧
      ∀ tail : Bits, replay (input ++ tail) (past ++ requests (encode r) ++ future) =
        some ⟨v,input,tail⟩ := by
  obtain ⟨r,le,hit,_⟩ := (shift_exact s).mp free
  obtain ⟨input,v,len,read⟩ := between before after (encode r)
  refine ⟨r,input,v,hit,?_,len,read⟩
  have bound : (r+1).log2 < (x+1).log2+1 :=
    (Nat.log2_lt (Nat.succ_ne_zero r)).mpr
      (Nat.lt_of_le_of_lt (Nat.succ_le_succ le) Nat.lt_log2_self)
  rw [depth]
  omega

#guard Id.run do
  let cuts := [(0,0),(0,3),(1,1),(3,6),(9,9),(9,10)]
  return [0,1,2,3].map (fun r => shift 0 r cuts) == [7,8,11,12]
#guard shift 0 0 [(0,2^256)] == 2^256+1

#print axioms shift_lt
#print axioms shift_exact
#print axioms available
end No.LiteralAddress
