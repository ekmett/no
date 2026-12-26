import ObservationHorizon

/- Sum the admissible product sizes over the sorts. All coordinates
   must inhabit a single sort at any one step. -/
namespace No.ObservationHorizon
set_option autoImplicit false

-- A sort with fewer than k elements cannot hold the representatives.
-- Above width one, all but possibly the last falling factor are at
-- least two. Reject excessive depths before running either recurrence.
private def contribution (cap n p k : Nat) :=
  if n < k then 0
  else if p = 0 ∧ k = 0 then 1
  else if n ≤ 1 then n
  else if cap < n ∨ cap.log2 < p + (k-1) then cap+1
  else cappedTerm cap n p k

private def accumulate (cap p k : Nat) (acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | n::ns =>
    let next := acc + contribution cap n p k
    if next ≤ cap then accumulate cap p k next ns else none

-- From the validated tuple dimensions, k counts representatives with
-- distinct outputs and p counts the remaining unconstrained positions.
def boundedSum (cap p k : Nat) (sizes : List Nat) :=
  accumulate cap p k 0 sizes

def sortedTight (widths : List Nat) (obs : Samples) : Nat :=
  let d := (inputs widths.sum obs).length
  let k := min d (outputs obs).size
  (widths.map fun n => n^(d-k) * falling n k).sum

def boundedSorted (cap : Nat) (widths : List Nat) (obs : Samples) : Option Nat := do
  let total := widths.sum
  guard (total ≤ cap)
  let d := (inputs total obs).length
  let k := min d (outputs obs).size
  boundedSum cap (d-k) k widths

theorem falling_zero {n k : Nat} (small : n < k) : falling n k = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [falling]
    cases n with
    | zero => simp
    | succ n => rw [ih (by omega),Nat.mul_zero]

#print axioms falling_zero

private theorem fall_lower {n k : Nat} (fit : k ≤ n) :
    2^(k-1) ≤ falling n k := by
  induction k generalizing n with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling,Nat.succ_sub_one]
    cases k with
    | zero => simp only [Nat.pow_zero,falling,Nat.mul_one]; omega
    | succ k =>
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem sort_lower {n p k : Nat} (fit : k ≤ n) (nonempty : ¬(p = 0 ∧ k = 0)) :
    n ≤ n^p * falling n k := by
  cases k with
  | zero =>
    rw [falling,Nat.mul_one]
    exact Nat.le_pow (by omega)
  | succ k =>
    rw [falling]
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (fall_lower (by omega : k ≤ n-1))
    exact Nat.le_trans (Nat.le_mul_of_pos_right n pos)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem contribution_eq (cap n p k : Nat) :
    contribution cap n p k = min (cap+1) (n^p * falling n k) := by
  unfold contribution
  split
  next lt => simp [falling_zero lt]
  next fit =>
    split
    next empty => simp [empty.1,empty.2,falling]
    next nonempty =>
      split
      next tiny =>
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
        · simp [show k = 0 by omega, Nat.zero_pow (by omega : 0 < p)]
        · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [falling]
      next large =>
        split
        next over =>
          apply (Nat.min_eq_left _).symm
          rcases over with width | depth
          · exact Nat.le_trans width (sort_lower (by omega) nonempty)
          have low : 2^(p+(k-1)) ≤ n^p * falling n k := by
            rw [Nat.pow_add]
            exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (fall_lower (by omega))
          exact Nat.le_trans (Nat.lt_of_lt_of_le Nat.lt_log2_self
            (Nat.pow_le_pow_right (by decide) depth)) low
        exact cappedTerm_eq ..

private theorem accumulate_iff {cap acc p k H : Nat} (fit : acc ≤ cap) (sizes : List Nat) :
    accumulate cap p k acc sizes = some H ↔
      let total := acc + (sizes.map fun n => n^p * falling n k).sum
      total ≤ cap ∧ H = total := by
  induction sizes generalizing acc with
  | nil => simp [accumulate,fit,eq_comm]
  | cons n ns ih =>
    rw [accumulate]
    simp only [contribution_eq,List.map_cons,List.sum_cons]
    split
    · rw [ih (by assumption)]
      omega
    · rename_i over
      refine ⟨nofun,fun h => False.elim (over ?_)⟩
      exact Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.min_le_right ..) (Nat.le_add_right ..)) _) h.1

theorem boundedSum_iff {cap p k H : Nat} {sizes : List Nat} :
    boundedSum cap p k sizes = some H ↔
      (sizes.map fun n => n^p * falling n k).sum ≤ cap ∧
      H = (sizes.map fun n => n^p * falling n k).sum := by
  simp only [boundedSum,accumulate_iff (Nat.zero_le cap),Nat.zero_add]

theorem boundedSorted_iff {cap H : Nat} {widths : List Nat} {obs : Samples} :
    boundedSorted cap widths obs = some H ↔ widths.sum ≤ cap ∧
      sortedTight widths obs ≤ cap ∧ H = sortedTight widths obs := by
  simp [boundedSorted,sortedTight,guard,Option.bind_eq_some_iff,boundedSum_iff]

theorem sorted_single {widths : List Nat} {x y : Nat} (bound : x < widths.sum) :
    sortedTight widths [(x,y)] = widths.sum := by
  have lo := List.length_pos_of_mem
    (mem_inputs.mpr ⟨bound,by simp⟩ : x ∈ inputs widths.sum [(x,y)])
  have hi := length_le widths.sum [(x,y)]
  have one : (inputs widths.sum [(x,y)]).length = 1 := by
    simp only [List.length_cons,List.length_nil] at hi
    omega
  simp only [sortedTight,one]
  generalize eq : min 1 (outputs [(x,y)]).size = k
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [falling]

#print axioms contribution_eq
#print axioms boundedSum_iff
#print axioms boundedSorted_iff
#print axioms sorted_single

#guard boundedSorted 8 [1,2,3] [(0,1),(1,2),(0,1)] == some 8
#guard boundedSorted 7 [1,2,3] [(0,1),(1,2)] == none
#guard boundedSorted 6 [1,2,3] [(0,1)] == some 6
#guard boundedSorted 5 [1,2,3] [(0,1)] == none
#guard boundedSum 0 (2^32) 3 [0,1,2] == some 0
#guard boundedSum 1 (2^32) 1 [1] == some 1
#guard boundedSum 64 (2^32) 0 [2] == none
#guard boundedSum (2^32) 0 (2^30) [2^31] == none

end No.ObservationHorizon
