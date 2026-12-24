import Std

/- Sudoku digits are zero-based inside the AIR. A digit d contributes
   16^d to its group. The comparison prover uses a fixed 64-bit prime. -/
namespace No.Digits

def weight : List Nat → Nat
  | [] => 0
  | d::ds => 16^d + weight ds

def target : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 16*target n

def peel : List Nat → List Nat
  | [] => []
  | 0::ds => peel ds
  | (d+1)::ds => d::peel ds

theorem peel_count (ds : List Nat) (d : Nat) :
    (peel ds).count d = ds.count (d+1) := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [peel,List.count_cons,ih]

theorem peel_weight (ds : List Nat) :
    weight ds = ds.count 0 + 16*weight (peel ds) ∧
      ds.length = ds.count 0 + (peel ds).length := by
  induction ds with
  | nil => simp [weight,peel]
  | cons x xs ih =>
    cases x <;> simp [weight,peel,Nat.pow_succ] <;> omega

private theorem count_succ (ds : List Nat) (d : Nat) :
    (0::ds.map Nat.succ).count (d+1) = ds.count d := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    simp [List.count_cons] at ih ⊢
    exact ih

theorem packed {n : Nat} {ds : List Nat} (size : ds.length = n)
    (short : n ≤ 16) (sum : weight ds = target n) : ds.Perm (List.range n) := by
  induction n generalizing ds with
  | zero =>
    rw [List.length_eq_zero_iff] at size
    subst ds
    exact .nil
  | succ n ih =>
    have limit := List.count_le_length (a:=0) (l:=ds)
    obtain ⟨eq,len⟩ := peel_weight ds
    rw [target] at sum
    -- Count sixteen cannot be confused with count one modulo sixteen.
    have exactly : ds.count 0 = 1 := by omega
    have sub : (peel ds).Perm (List.range n) := ih (by omega) (by omega) (by omega)
    rw [List.range_succ_eq_map,List.perm_iff_count]
    intro d
    cases d with
    | zero =>
      rw [exactly,List.count_cons_self]
      have absent : 0 ∉ (List.range n).map Nat.succ := by simp
      rw [List.count_eq_zero.mpr absent]
    | succ d =>
      rw [count_succ,← peel_count]
      exact List.perm_iff_count.mp sub d

theorem perm_weight {xs ys} (perm : List.Perm xs ys) : weight xs = weight ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [weight,ih]
  | swap => simp [weight]; omega
  | trans _ _ l r => exact l.trans r

theorem range_weight (n : Nat) : weight (List.range n) = target n := by
  have shift (xs : List Nat) : weight (xs.map Nat.succ) = 16*weight xs := by
    induction xs <;> simp_all [weight,Nat.pow_succ] <;> omega
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ_eq_map,weight,shift,ih,target]

def prime := 2^64 - 2^32 + 1

theorem small (ds : List Nat) (digits : ∀ x ∈ ds, x < 16) :
    weight ds ≤ ds.length * 16^15 := by
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have h := digits x (by simp)
    rw [weight,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => digits y (by simp [hy]))
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem limits {n : Nat} (side : n = 9 ∨ n = 16) :
    target n < prime ∧ n*16^15 < prime + target n := by
  rcases side with rfl | rfl <;> decide +kernel

/-- Even at side 16 the sum might reach the modulus. It cannot reach
    the modulus plus the required target. -/
theorem no_wrap {n z : Nat} (side : n = 9 ∨ n = 16)
    (size : z ≤ n*16^15) (eq : z%prime = target n%prime) : z = target n := by
  obtain ⟨smallTarget,limit⟩ := limits side
  rw [Nat.mod_eq_of_lt smallTarget] at eq
  by_cases low : z < prime
  · rwa [Nat.mod_eq_of_lt low] at eq
  · rw [Nat.mod_eq_sub_mod (by omega : prime ≤ z),
        Nat.mod_eq_of_lt (by omega : z-prime < prime)] at eq
    omega

theorem permutation {n : Nat} {ds : List Nat} (side : n = 9 ∨ n = 16)
    (length : ds.length = n) (digits : ∀ x ∈ ds, x < 16) :
    weight ds%prime = target n%prime ↔ ds.Perm (List.range n) := by
  constructor
  · intro h
    have size := small ds digits
    rw [length] at size
    exact packed length (by omega) (no_wrap side size h)
  · intro h
    rw [perm_weight h,range_weight]

#print axioms packed
#print axioms no_wrap
#print axioms permutation
end No.Digits
