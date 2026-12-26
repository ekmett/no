/- Fixed-width unsigned values in little-endian order. The last digit
   uses exactly the remaining bits, including a full digit at multiples
   of 117. Indexing and packing are shared by literals and variables. -/
namespace No.LimbDigits
set_option autoImplicit false

def base : Nat := 2^117
def count (w : Nat) := (w+116)/117
def top (w : Nat) := w - 117*(count w - 1)
def limit (w i : Nat) := if i+1 = count w then 2^(top w) else base
def digit (x i : Nat) := x / base^i % base
def addr (m wire j : Nat) := 6 + wire*m + j

def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m+1, x => pack m x + base^m * x m

variable {m w i : Nat} {x y : Nat → Nat}

theorem base_pos : 0 < base := Nat.pow_pos (by decide)
theorem positive (hw : 0 < w) : 0 < count w := by unfold count; omega
theorem count_le (h : w ≤ 512) : count w ≤ 5 := by unfold count; omega
theorem top_pos (hw : 0 < w) : 0 < top w := by unfold top count; omega
theorem top_le (w : Nat) : top w ≤ 117 := by unfold top count; omega
theorem digit_small (x i : Nat) : digit x i < base := Nat.mod_lt _ base_pos

theorem pack_congr (h : ∀ j < m, x j = y j) : pack m x = pack m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pack,pack,ih (fun j hj => h j (by omega)),h m (by omega)]

theorem pack_add (m : Nat) (x y : Nat → Nat) :
    pack m (fun i => x i + y i) = pack m x + pack m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pack,ih,Nat.mul_add]
    ac_rfl

theorem pack_lt_base (digits : ∀ i < m, x i < base) : pack m x < base^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have low := ih (fun i hi => digits i (by omega))
    have hi := Nat.mul_le_mul_left (base^m) (digits m (by omega))
    rw [Nat.mul_succ] at hi
    rw [pack,Nat.pow_succ]
    omega

-- The high quotient and the packed lower digits account for the
-- original number, even before imposing a width.
theorem split (m x : Nat) :
    pack m (digit x) + base^m * (x / base^m) = x := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack,Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.mul_assoc,
      Nat.add_assoc,← Nat.mul_add,digit,Nat.mod_add_div]
    exact ih

theorem pack_digit_base {x : Nat} (hx : x < base^m) :
    pack m (digit x) = x := by
  simpa only [Nat.div_eq_of_lt hx,Nat.mul_zero,Nat.add_zero] using split m x

theorem pack_inj (dx : ∀ i < m, x i < base) (dy : ∀ i < m, y i < base)
    (same : pack m x = pack m y) : ∀ i < m, x i = y i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    have lx : ∀ i < m, x i < base := fun i hi => dx i (by omega)
    have ly : ∀ i < m, y i < base := fun i hi => dy i (by omega)
    rw [pack,pack] at same
    have ht := congrArg (fun z => z / base^m) same
    have pos : 0 < base^m := Nat.pow_pos base_pos
    simp only [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (pack_lt_base lx),
      Nat.div_eq_of_lt (pack_lt_base ly),Nat.zero_add] at ht
    intro i hi
    by_cases eq : i = m
    · exact eq ▸ ht
    · rw [ht] at same
      exact ih lx ly (Nat.add_right_cancel same) i (by omega)

theorem digit_of_pack (digits : ∀ i < m, x i < base) (i : Nat) (hi : i < m) :
    digit (pack m x) i = x i :=
  pack_inj (fun j _ => digit_small _ j) digits (pack_digit_base (pack_lt_base digits)) i hi

theorem two_le : 2^w ≤ base^(count w) := by
  rw [base,← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold count
  omega

theorem pack_digit {x : Nat} (hx : x < 2^w) : pack (count w) (digit x) = x :=
  pack_digit_base (Nat.lt_of_lt_of_le hx two_le)

theorem limit_pos (w i : Nat) : 0 < limit w i := by
  unfold limit
  split
  · exact Nat.pow_pos (by decide)
  · exact base_pos

theorem limit_small (_hw : 0 < w) (_hi : i < count w) : limit w i ≤ base := by
  unfold limit
  split
  · exact Nat.pow_le_pow_right (by decide) (top_le _)
  · exact Nat.le_refl _

theorem width_eq (last : i + 1 = count w) : 2^w = base^i * 2^(top w) := by
  rw [base,← Nat.pow_mul,← Nat.pow_add]
  congr 1
  unfold top
  unfold count at *
  omega

theorem digit_lt {x : Nat} (_hw : 0 < w) (hx : x < 2^w) (_hi : i < count w) :
    digit x i < limit w i := by
  unfold limit
  split
  next h =>
    apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos base_pos)).mpr
    rwa [Nat.mul_comm,← width_eq h]
  next => exact digit_small ..

theorem pack_lt {d : Nat → Nat} (h : ∀ j < count w, d j < limit w j) :
    pack (count w) d < 2^w := by
  cases last : count w with
  | zero => exact Nat.pow_pos (by decide)
  | succ m =>
    have hw : 0 < w := by unfold count at last; omega
    have low : pack m d < base^m := by
      apply pack_lt_base
      intro j hj
      have hj' : j < count w := by omega
      exact Nat.lt_of_lt_of_le (h j hj') (limit_small hw hj')
    have hi := h m (by omega)
    rw [limit,last,if_pos rfl] at hi
    have fit := Nat.mul_le_mul_left (base^m) hi
    rw [Nat.mul_succ] at fit
    rw [pack,width_eq last.symm]
    omega

theorem digit_pack {d : Nat → Nat} (h : ∀ j < count w, d j < limit w j) (hi : i < count w) :
    digit (pack (count w) d) i = d i := by
  have hw : 0 < w := by unfold count at hi; omega
  exact digit_of_pack (fun j hj => Nat.lt_of_lt_of_le (h j hj) (limit_small hw hj)) i hi

theorem addr_lt {a n : Nat} (ha : a < n) (hi : i < m) :
    addr m a i < 6 + n*m := by
  have bound := Nat.mul_le_mul_right m ha
  rw [Nat.succ_mul] at bound
  unfold addr
  omega

theorem addr_inj {a b j : Nat} (hi : i < m) (hj : j < m)
    (h : addr m a i = addr m b j) : a = b ∧ i = j := by
  rcases Nat.lt_trichotomy a b with lt|rfl|gt
  · have bound := addr_lt lt hi
    rw [h,addr] at bound
    omega
  · unfold addr at h
    omega
  · have bound := addr_lt gt hj
    rw [← h,addr] at bound
    omega

#print axioms digit_lt
#print axioms pack_digit
#print axioms pack_lt
#print axioms digit_pack
#print axioms addr_inj
end No.LimbDigits
