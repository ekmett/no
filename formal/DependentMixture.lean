import LateMask

/- Choose a position in the index list uniformly, then choose a
   position in that fiber uniformly. Raw concatenation would instead
   give a longer fiber more mass. The populations are symbolic. -/
namespace No.DependentMixture
open Distance LateMask
variable {I A : Type} {k q : Nat}
set_option exponentiation.threshold 520

def width (is : List I) (r : I → List A) :=
  is.foldr (fun i n => Nat.lcm (r i).length n) 1

def pad (n : Nat) (xs : List A) :=
  (List.replicate (n / xs.length) xs).flatten

def mix (is : List I) (r : I → List A) :=
  is.flatMap fun i => pad (width is r) (r i)

private theorem divides {is : List I} (r : I → List A) {i : I} (mem : i ∈ is) :
    (r i).length ∣ width is r := by
  induction is with
  | nil => contradiction
  | cons j js ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih later) (Nat.dvd_lcm_right _ _)

private theorem pad_size (n : Nat) (xs : List A) :
    (pad n xs).length = n / xs.length * xs.length := by
  simp only [pad,List.length_flatten,List.map_replicate,List.sum_replicate_nat]

private theorem pad_count (n : Nat) (xs : List A) (P : A → Prop) :
    count (pad n xs) P = n / xs.length * count xs P := by
  unfold pad
  generalize n / xs.length = m
  induction m with
  | zero => exact (Nat.zero_mul _).symm
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,Proximity.count_append,ih,Nat.succ_mul,
      Nat.add_comm]

-- Each occurrence gets the same mass, even for repeated indices.
-- Repeating a complete fiber leaves every event fraction unchanged.
theorem fiber {is : List I} (r : I → List A) {i : I} (mem : i ∈ is) :
    (pad (width is r) (r i)).length = width is r ∧
    ∀ P, count (pad (width is r) (r i)) P * (r i).length = width is r * count (r i) P := by
  have eq := Nat.div_mul_cancel (divides r mem)
  refine ⟨(pad_size ..).trans eq,fun P => ?_⟩
  rw [pad_count,Nat.mul_right_comm,eq]

theorem size (is : List I) (r : I → List A) :
    (mix is r).length = is.length * width is r := by
  rw [mix,List.length_flatMap,
    List.map_congr_left (g:=fun _ => width is r) (fun _ mem => (fiber r mem).1),
    List.map_const',List.sum_replicate_nat]

theorem positive {is : List I} {r : I → List A} (live : 0 < is.length)
    (rows : ∀ i ∈ is, 0 < (r i).length) : 0 < (mix is r).length := by
  rw [size]
  apply Nat.mul_pos live
  clear live
  induction is with
  | nil => exact Nat.zero_lt_one
  | cons i is ih =>
    exact Nat.lcm_pos (rows i List.mem_cons_self)
      (ih (fun j mem => rows j (List.mem_cons_of_mem _ mem)))

-- If one requested fiber is empty there is no conditional
-- distribution. The construction does not skip that index.
theorem empty_fiber {is : List I} {r : I → List A} {i : I}
    (mem : i ∈ is) (empty : r i = []) : mix is r = [] := by
  have zero := divides r mem
  rw [empty,List.length_nil,Nat.zero_dvd] at zero
  exact List.length_eq_zero_iff.mp (by rw [size,zero,Nat.mul_zero])

-- Cancel the original positive fiber sizes after clearing both
-- event denominators. The padding widths may differ between sides.
private theorem scale {is : List I} {i : I} (mem : i ∈ is) (r s : I → List A)
    (pos : 0 < (r i).length ∧ 0 < (s i).length) (h : Close k q (r i) (s i)) :
    Close k q (pad (width is r) (r i)) (pad (width is s) (s i)) := by
  intro P
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos.1 pos.2)
  have rescale (u v : I → List A) :
      ((u i).length * (v i).length) *
        (B * (width is v * count (pad (width is u) (u i)) P)) =
      (width is u * width is v) * (B * ((v i).length * count (u i) P)) := by
    calc
      _ = B * width is v * (v i).length *
          (count (pad (width is u) (u i)) P * (u i).length) := by ac_rfl
      _ = _ := by rw [(fiber u mem).2]; ac_rfl
  rw [(fiber r mem).1,(fiber s mem).1,Nat.mul_add,rescale r s,
    Nat.mul_comm (r i).length (s i).length,rescale s r]
  have scaled := Nat.mul_le_mul_left (width is r * width is s) (h P)
  rw [Nat.mul_add] at scaled
  exact Nat.le_trans scaled (Nat.le_of_eq (by ac_rfl))

private theorem sum (is : List I) (r s : I → List A) (n m : Nat) (rate : I → Nat)
    (rows : ∀ i ∈ is, (r i).length = n ∧ (s i).length = m ∧ Close k (rate i) (r i) (s i))
    (P : A → Prop) :
    B * (m * count (is.flatMap r) P) ≤ B * (n * count (is.flatMap s) P) +
      (k * total is rate * n) * m := by
  induction is with
  | nil => simp [count,total]
  | cons i is ih =>
    obtain ⟨a,b,h⟩ := rows i List.mem_cons_self
    have one := h P
    rw [a,b] at one
    have rest := ih (fun j mem => rows j (List.mem_cons_of_mem _ mem))
    rw [List.flatMap_cons,List.flatMap_cons,Proximity.count_append,
      Proximity.count_append,total]
    simp only [Nat.mul_add,Nat.add_mul]
    omega

-- Individual errors may vary across positions. Their sum is taken
-- over the original indices, before the respective padding steps.
theorem combine_total (is : List I) (r s : I → List A) (rate : I → Nat)
    (budget : total is rate ≤ q * is.length)
    (positive : ∀ i ∈ is, 0 < (r i).length ∧ 0 < (s i).length)
    (law : ∀ i ∈ is, Close k (rate i) (r i) (s i)) :
    Close k q (mix is r) (mix is s) := by
  intro P
  have bound := sum is (fun i => pad (width is r) (r i)) (fun i => pad (width is s) (s i))
    (width is r) (width is s) rate (fun i mem => ⟨(fiber r mem).1,(fiber s mem).1,
      scale mem r s (positive i mem) (law i mem)⟩) P
  have cost := Nat.mul_le_mul_right (width is s) (Nat.mul_le_mul_right (width is r)
    (Nat.mul_le_mul_left k budget))
  have scaled := Nat.mul_le_mul_left is.length
    (Nat.le_trans bound (Nat.add_le_add_left cost _))
  rw [Nat.mul_add] at scaled
  rw [size,size]
  unfold mix
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans scaled (Nat.le_of_eq (by ac_rfl)))

theorem combine (is : List I) (r s : I → List A)
    (positive : ∀ i ∈ is, 0 < (r i).length ∧ 0 < (s i).length)
    (law : ∀ i ∈ is, Close k q (r i) (s i)) :
    Close k q (mix is r) (mix is s) := by
  apply combine_total is r s (fun _ => q) _ positive law
  clear positive law
  induction is with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [total,List.length_cons,Nat.mul_succ,Nat.add_comm q]
    exact Nat.add_le_add_right ih q

-- Two occurrences of index zero receive two thirds of the mass,
-- even though the other fiber contains three points to their two.
#guard
  let rows := fun i : Nat => if i == 0 then [0,1] else [2,2,2]
  let xs := mix [0,1,0] rows
  xs.length == 18 && xs.count 2 == 6 && xs.count 1 == 6 &&
    mix [] rows == [] && mix [0] rows == [0,1] &&
    mix [0,1] (fun i => if i == 0 then [] else rows i) == []

#print axioms fiber
#print axioms positive
#print axioms combine_total
#print axioms combine
end No.DependentMixture
