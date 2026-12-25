import Air
import Digits
import Selector
import FFT

/- Public Sudoku trace of proof/src/comparison.rs. Logical digits inside the
   field trace have zero-based indices. Clues have the external 1..n
   convention, with zero for a blank cell. -/
namespace No.Sudoku
open No.Digits
variable {F : Type} [Lean.Grind.Field F]

abbrev Grid := Nat → Nat → Nat
abbrev Bits (F : Type) := Nat → Nat → Nat → F
abbrev Acc (F : Type) := Nat → Nat → F

def line (n : Nat) (f : Nat → Nat) := (List.range n).map f

def box (b : Nat) (v : Grid) (r s : Nat) :=
  (List.range b).flatMap (fun j => line b (fun i => v (r*b+i) (s*b+j)))

def Solution (n b : Nat) (clues v : Grid) :=
  (∀ i < n, (line n (v i)).Perm (List.range n)) ∧
  (∀ j < n, (line n (fun i => v i j)).Perm (List.range n)) ∧
  (∀ r < b, ∀ s < b, (box b v r s).Perm (List.range n)) ∧
  (∀ i < n, ∀ j < n, clues i j ≠ 0 → v i j + 1 = clues i j)

variable (f : Air.Encoding F prime)

private theorem cast0 : f.cast 0 = 0 := by
  have h := f.add 0 0
  simp at h
  grind

private theorem cast1 : f.cast 1 = 1 := by
  have h : f.cast 1 ≠ 0 := by
    rw [← cast0 f,Ne,f.eq]
    decide
  have m := f.mul 1 1
  simp at m
  grind

open Classical in
noncomputable def bit (v : F) := if v=1 then 1 else 0

noncomputable def digit (xs : Nat → F) :=
  bit (xs 0) + 2*bit (xs 1) + 4*bit (xs 2) + 8*bit (xs 3)

def factor (k : Nat) (v : F) := 1 + v * f.cast (16^k - 1)

def packed (xs : Nat → F) :=
  factor f 1 (xs 0) * factor f 2 (xs 1) * factor f 4 (xs 2) * factor f 8 (xs 3)

theorem digit_bound (xs : Nat → F) : digit xs < 16 := by
  have le (x : F) : bit x ≤ 1 := by unfold bit; split <;> decide
  have := le (xs 0)
  have := le (xs 1)
  have := le (xs 2)
  have := le (xs 3)
  unfold digit
  omega

theorem factor_eq {v : F} (k : Nat) (ok : Selector.bit v) :
    factor f k v = f.cast (16^(k*bit v)) := by
  rcases Selector.cases_bit ok with rfl | rfl
  · have zero : bit (0:F) = 0 := by unfold bit; split <;> grind
    rw [factor,zero,Nat.mul_zero,Nat.pow_zero,cast1]
    grind
  · have one : bit (1:F) = 1 := by simp [bit]
    have pos := Nat.pow_pos (n:=k) (by decide : 0<16)
    have h := f.add 1 (16^k-1)
    rw [Nat.add_sub_of_le pos,cast1] at h
    rw [factor,one,Nat.mul_one]
    grind

theorem packed_eq {xs : Nat → F} (ok : ∀ i < 4, Selector.bit (xs i)) :
    packed f xs = f.cast (16^digit xs) := by
  rw [packed, factor_eq f 1 (ok 0 (by decide)),factor_eq f 2 (ok 1 (by decide)),
    factor_eq f 4 (ok 2 (by decide)),factor_eq f 8 (ok 3 (by decide)),
    ← f.mul,← f.mul,← f.mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add,Nat.one_mul]
  rfl

private theorem weight_append (xs ys : List Nat) : weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => rw [List.cons_append,weight,ih,weight,Nat.add_assoc]

theorem line_sum (n : Nat) (v : Nat → Nat) :
    FFT.sum n (fun i => f.cast (16^v i)) = f.cast (weight (line n v)) := by
  induction n generalizing v with
  | zero => exact (cast0 f).symm
  | succ n ih =>
    rw [FFT.sum,ih (fun i => v (i+1)),line,line,List.range_succ_eq_map,List.map_cons,
      weight,f.add,List.map_map]
    rfl

theorem telescope {n : Nat} {a : Nat → F} {v : Nat → Nat}
    (steps : ∀ i < n, a (i+1) = a i + f.cast (16^v i)) :
    a n = a 0 + f.cast (weight (line n v)) := by
  induction n with
  | zero => rw [line,List.range_zero,List.map_nil,weight,cast0]; grind
  | succ n ih =>
    have last := steps n (by omega)
    have prev := ih (fun i hi => steps i (by omega))
    rw [last,prev,line,line,List.range_succ,List.map_append,weight_append,f.add]
    simp [weight]
    <;> grind

theorem block_index {b i j : Nat} (hi : i < b) (hj : j < b) :
    i*b+j < b*b := by
  have := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul] at this
  omega

private theorem box_sum (v : Grid) (b r s : Nat) :
    FFT.sum b (fun j => f.cast (weight (line b (fun i => v (r*b+i) (s*b+j))))) =
    f.cast (weight (box b v r s)) := by
  have collect (k : Nat) (xs : Nat → List Nat) :
      FFT.sum k (fun i => f.cast (weight (xs i))) =
      f.cast (weight ((List.range k).flatMap xs)) := by
    induction k generalizing xs with
    | zero => exact (cast0 f).symm
    | succ k ih =>
      rw [FFT.sum, ih (fun i => xs (i+1)), List.range_succ_eq_map,
          List.flatMap_cons,weight_append,f.add,List.flatMap_map]
  exact collect b _

private theorem box_length (v : Grid) (b r s : Nat) : (box b v r s).length = b*b := by
  have eq (xs : List Nat) :
      (xs.flatMap fun j => line b (fun i => v (r*b+i) (s*b+j))).length = xs.length*b := by
    induction xs with
    | nil => simp
    | cons x xs ih => rw [List.flatMap_cons,List.length_append,ih]; simp [line,Nat.succ_mul,Nat.add_comm]
  rw [box,eq,List.length_range]

structure Trace (n b : Nat) (clues : Grid) (bits : Bits F) (acc : Acc F) : Prop where
  side : n = 9 ∨ n = 16
  dimension : n = b*b
  boolean : ∀ i < n, ∀ j < n, ∀ k < 4, Selector.bit (bits i j k)
  start : ∀ j < n, acc 0 j = 0
  finish : ∀ j < n, acc n j = f.cast (target n)
  next : ∀ i < n, ∀ j < n, acc (i+1) j = acc i j + packed f (bits i j)
  rows : ∀ i < n, FFT.sum n (fun j => packed f (bits i j)) = f.cast (target n)
  bands : ∀ r < b, ∀ s < b, FFT.sum b (fun j => acc ((r+1)*b) (s*b+j)) =
    f.cast ((r+1)*target n)
  range : ∀ i < n, ∀ j < n, clues i j ≤ n
  given : ∀ i < n, ∀ j < n, clues i j ≠ 0 → ∀ k < 4,
    bits i j k = f.cast (((clues i j-1)/2^k)%2)

private theorem bit_val (v : Nat) (small : v < 2) : bit (f.cast v) = v := by
  rcases (by omega : v = 0 ∨ v = 1) with rfl|rfl
  · rw [cast0]; unfold bit; split <;> grind
  · rw [cast1]; simp [bit]

theorem solution {n b : Nat} {clues bits acc} (h : Trace f n b clues bits acc) :
    Solution n b clues (fun i j => digit (bits i j)) := by
  let v := fun i j => digit (bits i j)
  have entry (i j) (hi : i < n) (hj : j < n) :
      acc (i+1) j = acc i j + f.cast (16^v i j) := by
    rw [h.next i hi j hj,packed_eq f (h.boolean i hi j hj)]
  have length (g : Nat → Nat) : (line n g).length = n := by simp [line]
  have lineDigits (g : Nat → Nat) (all : ∀ k, g k < 16) :
      ∀ d ∈ line n g, d < 16 := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact all i
  have check (ds : List Nat) (size : ds.length = n) (valid : ∀ x ∈ ds, x < 16)
      (eq : f.cast (weight ds) = f.cast (target n)) : ds.Perm (List.range n) :=
    (permutation h.side size valid).mp ((f.eq _ _).mp eq)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    apply check _ (length _) (lineDigits _ (fun _ => digit_bound _))
    rw [← line_sum,← h.rows i hi]
    exact FFT.sum_congr (fun j hj => (packed_eq f (h.boolean i hi j hj)).symm)
  · intro j hj
    apply check _ (length _) (lineDigits _ (fun _ => digit_bound _))
    have eq := telescope f (a:=fun i => acc i j) (v:=fun i => v i j)
      (fun i hi => entry i j hi hj)
    dsimp only at eq
    rw [h.start j hj, h.finish j hj] at eq
    change f.cast (weight (line n (fun i => v i j))) = _
    grind
  · intro r hr s hs
    apply check _ ((box_length _ _ _ _).trans h.dimension.symm)
    · intro d hd
      obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact digit_bound _
    have before : FFT.sum b (fun j => acc (r*b) (s*b+j)) = f.cast (r*target n) := by
      cases r with
      | zero =>
        rw [Nat.zero_mul,Nat.zero_mul,cast0,← FFT.sum_zero b]
        apply FFT.sum_congr
        intro j hj
        exact h.start _ (h.dimension.symm ▸ block_index hs hj)
      | succ r => exact h.bands r (by omega) s hs
    have diff : FFT.sum b (fun j => acc ((r+1)*b) (s*b+j)) =
        FFT.sum b (fun j => acc (r*b) (s*b+j)) + f.cast (weight (box b v r s)) := by
      rw [← box_sum,← FFT.sum_add]
      apply FFT.sum_congr
      intro j hj
      have bound : s*b+j < n := by rw [h.dimension]; exact block_index hs hj
      have part := telescope f (n:=b) (a:=fun i => acc (r*b+i) (s*b+j))
        (v:=fun i => v (r*b+i) (s*b+j)) (by
          intro i hi
          dsimp only
          rw [← Nat.add_assoc]
          exact entry _ _ (by rw [h.dimension]; exact block_index hr hi) bound)
      rw [Nat.succ_mul]
      exact part
    rw [before,h.bands r hr s hs,Nat.succ_mul r,f.add] at diff
    change f.cast (weight (box b v r s)) = _
    grind
  · intro i hi j hj clue
    have range := h.range i hi j hj
    have side := h.side
    have d (k : Nat) (hk : k < 4) :
        bit (bits i j k) = (clues i j-1)/2^k%2 := by
      rw [h.given i hi j hj clue k hk,bit_val f _ (Nat.mod_lt _ (by decide))]
    dsimp only
    rw [digit,d 0 (by decide),d 1 (by decide),d 2 (by decide),d 3 (by decide)]
    omega

#print axioms solution
#print axioms packed_eq
#print axioms telescope
end No.Sudoku
