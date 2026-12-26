import LimbDigits

/- Carry equations for nonnegative integers in base 2^117. Column k
   collects exactly the products on diagonal k of the digit array. -/
namespace No.LimbColumns
set_option autoImplicit false
open LimbDigits (base pack)

def terms (mul : Bool) (x y : Nat → Nat) (k : Nat) : List Nat :=
  if mul then (List.range (k+1)).map fun i => x i * y (k-i)
  else [x k,y k]

def carry (mul : Bool) (x y : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ((terms mul x y k).sum + carry mul x y k) / base

def limit (m : Nat) (mul : Bool) := if mul then m*base-1 else 1

def good (m : Nat) (mul : Bool) (x y z : Nat → Nat) : Prop :=
  (mul = true → ∀ i < m, ∀ j < m, m ≤ i+j → x i * y j = 0) ∧
  (∀ k < m, (terms mul x y k).sum + carry mul x y k =
    z k + base * (if k+1 = m then 0 else carry mul x y (k+1))) ∧
  (∀ k < m, carry mul x y k ≤ limit m mul)

variable {m : Nat} {mul : Bool} {x y z : Nat → Nat}

private theorem sum_le {xs : List Nat} {v : Nat} (h : ∀ x ∈ xs, x ≤ v) :
    xs.sum ≤ xs.length * v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp h
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih rest) here

-- Add one incoming carry. Even the fullest multiplication diagonal
-- has at most m products, each bounded above by (base-1)*base.
private theorem column_lt (pos : 0 < m) (hx : ∀ i < m, x i < base)
    (hy : ∀ i < m, y i < base) (mul : Bool) (k : Nat) (hk : k < m)
    {c : Nat} (prior : c ≤ limit m mul) :
    (terms mul x y k).sum + c < (limit m mul + 1)*base := by
  cases mul with
  | false =>
    have a := hx k hk
    have b := hy k hk
    simp [terms,limit] at prior ⊢
    omega
  | true =>
    have positive := Nat.mul_pos pos LimbDigits.base_pos
    simp only [limit,if_true,Nat.sub_add_cancel positive] at prior ⊢
    have bound : (terms true x y k).sum ≤ (k+1)*((base-1)*base) := by
      have size : (terms true x y k).length = k+1 := by simp [terms]
      conv => rhs; rw [← size]
      apply sum_le
      intro v mem
      simp only [terms,if_true] at mem
      obtain ⟨i,range,rfl⟩ := List.mem_map.mp mem
      have lt := List.mem_range.mp range
      exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (hx i (by omega)))
        (Nat.le_of_lt (hy (k-i) (by omega)))
    calc
      _ < m*((base-1)*base) + m*base :=
        Nat.add_lt_add_of_le_of_lt (Nat.le_trans bound (Nat.mul_le_mul_right _ hk)) (by omega)
      _ = m*base*base := by
        rw [← Nat.mul_add,← Nat.succ_mul,Nat.succ_eq_add_one,
            Nat.sub_add_cancel LimbDigits.base_pos,Nat.mul_assoc]

theorem carry_bound (pos : 0 < m) (hx : ∀ i < m, x i < base)
    (hy : ∀ i < m, y i < base) (mul : Bool) (k : Nat) (hk : k ≤ m) :
    carry mul x y k ≤ limit m mul := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [carry,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul LimbDigits.base_pos]
    exact column_lt pos hx hy mul k hk (ih (by omega))

theorem total_bound (pos : 0 < m) (small : m ≤ 5) (hx : ∀ i < m, x i < base)
    (hy : ∀ i < m, y i < base) (mul : Bool) (k : Nat) (hk : k < m) :
    (terms mul x y k).sum + carry mul x y k < 2^240 := by
  apply Nat.lt_of_lt_of_le (column_lt pos hx hy mul k hk
    (carry_bound pos hx hy mul k (by omega)))
  have h := Nat.mul_le_mul_right base small
  have positive := Nat.mul_pos pos LimbDigits.base_pos
  calc
    _ ≤ 5*base*base := Nat.mul_le_mul_right _ (by
      cases mul <;> simp [limit] <;> omega)
    _ ≤ 2^240 := by decide

#print axioms carry_bound
#print axioms total_bound

private def column (mul : Bool) (x y : Nat → Nat) (k : Nat) := (terms mul x y k).sum
private def tail (x : Nat → Nat) (i : Nat) := x (i+1)

private theorem peel (m : Nat) (x : Nat → Nat) :
    pack (m+1) x = x 0 + base * pack m (tail x) := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack,ih,pack,Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rfl

private theorem scale (m a : Nat) (x : Nat → Nat) :
    pack m (fun i => a * x i) = a * pack m x := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack,ih,pack,Nat.mul_add]
    simp only [Nat.mul_left_comm a (base^m)]

private theorem diagonal (x y : Nat → Nat) :
    tail (column true x y) = fun k => x 0 * y (k+1) + column true (tail x) y k := by
  funext k
  unfold tail column terms
  rw [List.range_succ_eq_map]
  simp [Function.comp_def]

private theorem first (m : Nat) (x y : Nat → Nat) :
    pack (m+1) (column true x y) =
      x 0 * pack (m+1) y + base * pack m (column true (tail x) y) := by
  have low : column true x y 0 = x 0 * y 0 := by simp [column,terms]
  rw [peel,diagonal,low,LimbDigits.pack_add,scale,peel m y,Nat.mul_add,Nat.mul_add]
  unfold tail
  rw [Nat.add_assoc,Nat.mul_left_comm (x 0) base]

-- A scalar whose products beyond the chosen prefix vanish gives the
-- same exact contribution on both sides of the truncation.
private theorem drop_high {a q : Nat} (le : m ≤ q)
    (zero : ∀ j < q, m ≤ j → a * y j = 0) :
    a * pack q y = a * pack m y := by
  induction q with
  | zero => have : m = 0 := by omega
            rw [this]
  | succ q ih =>
    by_cases h : m = q+1
    · rw [h]
    rw [pack,Nat.mul_add,Nat.mul_left_comm a (base^q),zero q (by omega) (by omega),
      Nat.mul_zero,Nat.add_zero]
    exact ih (by omega) (fun j hj => zero j (by omega))

private theorem product {q : Nat} (le : m ≤ q)
    (zero : ∀ i < m, ∀ j < q, m ≤ i+j → x i * y j = 0) :
    pack m (column true x y) = pack m x * pack q y := by
  induction m generalizing x with
  | zero => simp [pack]
  | succ m ih =>
    have high : ∀ i < m, ∀ j < q, m ≤ i+j → tail x i * y j = 0 :=
      fun i hi j hj lt => zero (i+1) (by omega) j hj (by omega)
    have low : ∀ j < q, m+1 ≤ j → x 0 * y j = 0 :=
      fun j hj lt => zero 0 (by omega) j hj (by omega)
    rw [first,ih (by omega) high,peel m x,Nat.add_mul,Nat.mul_assoc,drop_high le low]

private theorem included (x : Nat → Nat) {i : Nat} (h : i < m) :
    base^i * x i ≤ pack m x := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rw [pack]
    by_cases same : i = m
    · rw [same]; exact Nat.le_add_left ..
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

-- Any nonzero term on an omitted diagonal alone would take at least
-- the entire range of an m-digit result. No cancellation is possible.
theorem high_zero (hz : ∀ i < m, z i < base) (equal : pack m x * pack m y = pack m z)
    (i : Nat) (hi : i < m) (j : Nat) (hj : j < m) (above : m ≤ i+j) : x i * y j = 0 := by
  by_cases nonzero : x i * y j = 0
  · exact nonzero
  exfalso
  apply Nat.not_le_of_lt (LimbDigits.pack_lt_base hz)
  calc
    base^m ≤ base^(i+j) := Nat.pow_le_pow_right LimbDigits.base_pos above
    _ ≤ base^(i+j) * (x i*y j) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nonzero)
    _ = (base^i * x i) * (base^j * y j) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ pack m x * pack m y := Nat.mul_le_mul (included x hi) (included y hj)
    _ = pack m z := equal

-- Weighting the first k equations cancels every internal carry. The
-- one left at the boundary is paid in full at the next place value.
private theorem balance {c : Nat → Nat} (start : c 0 = 0)
    (steps : ∀ k < m, x k + c k = y k + base*c (k+1)) :
    pack m x = pack m y + base^m*c m := by
  induction m with
  | zero => simp [pack,start]
  | succ m ih =>
    rw [pack,pack,ih (fun k hk => steps k (by omega)),Nat.add_assoc,← Nat.mul_add,
      Nat.add_comm (c m),steps m (by omega),Nat.mul_add,Nat.pow_succ,Nat.mul_assoc,
      Nat.add_assoc]

private def residue (mul : Bool) (x y : Nat → Nat) (k : Nat) :=
  (column mul x y k + carry mul x y k) % base

private theorem propagated (mul : Bool) (x y : Nat → Nat) (k : Nat) :
    column mul x y k + carry mul x y k =
      residue mul x y k + base * carry mul x y (k+1) := by
  rw [residue,carry]
  exact (Nat.mod_add_div _ _).symm

private theorem equations (hz : ∀ i < m, z i < base) :
    (∀ k < m, (terms mul x y k).sum + carry mul x y k =
      z k + base * (if k+1 = m then 0 else carry mul x y (k+1))) ↔
    pack m (column mul x y) = pack m z := by
  constructor
  · intro steps
    let c (k : Nat) := if k = m then 0 else carry mul x y k
    have start : c 0 = 0 := by simp [c,carry]
    have eq : pack m (column mul x y) = pack m z + base^m*c m := by
      apply balance start
      intro k hk
      simpa only [column,c,if_neg (Nat.ne_of_lt hk)] using steps k hk
    simpa [c] using eq
  intro same
  have eq : pack m (column mul x y) =
      pack m (residue mul x y) + base^m * carry mul x y m :=
    balance (c:=carry mul x y) rfl (fun k _ => propagated mul x y k)
  have clear : carry mul x y m = 0 := by
    have lt := LimbDigits.pack_lt_base hz
    by_cases pos : carry mul x y m = 0
    · exact pos
    have ge := Nat.le_mul_of_pos_right (base^m) (Nat.pos_of_ne_zero pos)
    omega
  rw [same,clear,Nat.mul_zero,Nat.add_zero] at eq
  have digits := LimbDigits.pack_inj hz
    (fun k _ => Nat.mod_lt _ LimbDigits.base_pos) eq
  intro k hk
  rw [digits k hk]
  by_cases final : k+1 = m
  · rw [if_pos final,← clear,← final]
    exact propagated mul x y k
  rw [if_neg final]
  exact propagated mul x y k

theorem good_iff (pos : 0 < m) (hx : ∀ i < m, x i < base)
    (hy : ∀ i < m, y i < base) (hz : ∀ i < m, z i < base) :
    good m mul x y z ↔
      (if mul then pack m x * pack m y else pack m x + pack m y) = pack m z := by
  unfold good
  rw [equations hz]
  have bound : ∀ k < m, carry mul x y k ≤ limit m mul :=
    fun k hk => carry_bound pos hx hy mul k (Nat.le_of_lt hk)
  cases mul with
  | false =>
    have sum : pack m (column false x y) = pack m x + pack m y := by
      simpa [column,terms] using LimbDigits.pack_add m x y
    simp [sum]
    exact fun _ => bound
  | true =>
    constructor
    · rintro ⟨high,eq,_⟩
      rw [product (Nat.le_refl m) (high rfl)] at eq
      exact eq
    intro eq
    have high := high_zero hz (x:=x) (y:=y) eq
    exact ⟨fun _ => high,(product (Nat.le_refl m) high).trans eq,bound⟩

#print axioms high_zero
#print axioms good_iff

-- The two low columns of base*base are both zero. Truncation alone
-- would incorrectly accept the zero result for this two-digit product.
#guard Id.run do
  let x := LimbDigits.digit base
  return [0,1].all (fun k => (terms true x x k).sum == 0 && carry true x x k == 0) &&
    x 1 * x 1 == 1

#guard Id.run do
  let x := LimbDigits.digit (base-1)
  return carry true x x 1 == base-2 && carry false x (LimbDigits.digit 1) 1 == 1 &&
    carry false (LimbDigits.digit (base^5-1)) (LimbDigits.digit 1) 5 == 1
end No.LimbColumns
