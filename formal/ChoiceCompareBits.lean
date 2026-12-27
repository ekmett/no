import ChoiceRows

/- Compare the bits of two finite ranks from low to high. Equal bits
   keep the result on the lower bits. A difference settles strict
   order at this position, and makes disequality permanent. -/
namespace No.ChoiceRelation.Ordered
set_option autoImplicit false

def bit (i n : Nat) := (n.testBit i).toNat

def carry (lt : Bool) (j : Nat) : Nat :=
  if bit 0 j = bit 1 j then bit 2 j else if lt then bit 1 j else 1

def pack (x y c : Nat) := x + 2*y + 4*c

def outcome (lt : Bool) (x y : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => carry lt (pack (bit i x) (bit i y) (outcome lt x y i))

theorem bit_lt (i n : Nat) : bit i n < 2 := Nat.lt_succ_of_le (Bool.toNat_le _)

theorem carry_lt (lt : Bool) (j : Nat) : carry lt j < 2 := by
  unfold carry
  split
  · exact bit_lt ..
  · split
    · exact bit_lt ..
    · decide

theorem outcome_lt (lt : Bool) (x y i : Nat) : outcome lt x y i < 2 := by
  cases i
  · simp [outcome]
  · exact carry_lt ..

private theorem bit_eq (i n : Nat) : bit i n = n / 2^i % 2 := by
  unfold bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases eq : n / 2^i % 2 = 1
  · simp [eq]
  · simp [eq]
    omega

theorem pack_bit {x y c : Nat} (hx : x < 2) (hy : y < 2) (hc : c < 2) :
    pack x y c < 8 ∧ bit 0 (pack x y c) = x ∧ bit 1 (pack x y c) = y ∧
      bit 2 (pack x y c) = c := by
  simp [pack,bit_eq]
  omega

theorem unpack {j : Nat} (h : j < 8) : pack (bit 0 j) (bit 1 j) (bit 2 j) = j := by
  simp [pack,bit_eq]
  omega

theorem bit2_zero {j : Nat} (h : j < 4) : bit 2 j = 0 := by
  simp [bit_eq,Nat.div_eq_of_lt h]

private theorem extend (i n : Nat) :
    n % 2^(i+1) = n % 2^i + 2^i * bit i n := by
  rw [bit_eq,Nat.pow_succ,Nat.mod_mul]

-- The carry after i rows compares exactly the two i-bit residues.
theorem outcome_mod (lt : Bool) (x y i : Nat) :
    outcome lt x y i =
      (if lt then decide (x % 2^i < y % 2^i) else decide (x % 2^i ≠ y % 2^i)).toNat := by
  induction i with
  | zero => simp [outcome,Nat.mod_one]
  | succ i ih =>
    have left := bit_lt i x
    have right := bit_lt i y
    obtain ⟨_,a,b,c⟩ := pack_bit left right (outcome_lt lt x y i)
    rw [outcome,carry,a,b,c,ih,extend i x,extend i y]
    have h : 0 < 2^i := Nat.pow_pos (by decide)
    have hx := Nat.mod_lt x h
    have hy := Nat.mod_lt y h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ left) with l | l <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ right) with r | r <;>
      cases lt <;> symm <;> simp [l,r] <;> omega

theorem outcome_ok {w x y : Nat} (lt : Bool) (hx : x < 2^w) (hy : y < 2^w) :
    outcome lt x y w = (if lt then decide (x < y) else decide (x ≠ y)).toNat := by
  rw [outcome_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

-- The final inactive row uses all three digits, including code 7.
-- At 3 and 4 the high bit reverses the order of the low two bits.
#guard pack 0 0 0 == 0 && pack 1 1 1 == 7
#guard outcome true 0 0 0 == 0 && outcome false 0 0 0 == 0
#guard outcome true 0 7 3 == 1 && outcome true 7 0 3 == 0
#guard outcome true 3 4 2 == 0 && outcome true 3 4 3 == 1
#guard outcome false 4 3 3 == 1 && outcome false 7 7 3 == 0

#print axioms bit_lt
#print axioms carry_lt
#print axioms outcome_lt
#print axioms pack_bit
#print axioms unpack
#print axioms bit2_zero
#print axioms outcome_mod
#print axioms outcome_ok
end No.ChoiceRelation.Ordered
