import Bridge

/- Arithmetic specification of the low-limb cancellation loop. The
   modulus is 1 modulo the limb base. A raw input block may be as
   large as R-1, as in Field::blocks. Its other operand must be below q. -/
namespace No.Montgomery

def digit (b t : Nat) := (b-t%b)%b

def step (b q t : Nat) := (t + digit b t * q) / b

def reduce (b q : Nat) : Nat → Nat → Nat
  | 0, t => t
  | n+1, t => reduce b q n (step b q t)

def canonical (q t : Nat) := if t < q then t else t-q

def mont (b q n x y : Nat) := canonical q (reduce b q n (x*y))

theorem cancel {b q : Nat} (base : 0 < b) (low : q%b = 1) (t : Nat) :
    step b q t * b = t + digit b t * q := by
  apply Nat.div_mul_cancel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mul_mod, low, Nat.mul_one, digit, Nat.mod_mod, Nat.mod_mod]
  have le := Nat.le_of_lt (Nat.mod_lt t base)
  rw [← Nat.mod_mod t b, ← Nat.add_mod, Nat.mod_mod, Nat.add_sub_of_le le, Nat.mod_self]

/-- M is the packed sequence of the low words multiplied into q. -/
theorem packed {b q : Nat} (base : 0 < b) (low : q%b = 1) (n t : Nat) :
    ∃ m < b^n, reduce b q n t * b^n = t + m*q := by
  induction n generalizing t with
  | zero => exact ⟨0, by simp, by simp [reduce]⟩
  | succ n ih =>
    obtain ⟨m, hm, eq⟩ := ih (step b q t)
    refine ⟨digit b t + m*b, ?_, ?_⟩
    · have d := Nat.mod_lt (b-t%b) base
      have hi := Nat.mul_le_mul_right b hm
      rw [Nat.succ_mul] at hi
      rw [Nat.pow_succ, digit]
      omega
    · rw [reduce, Nat.pow_succ, ← Nat.mul_assoc, eq, Nat.add_mul,
        cancel base low, Nat.add_mul]
      simp only [Nat.mul_assoc,Nat.add_assoc,Nat.mul_comm q b]

theorem single_subtraction {q t : Nat} (h : t < 2*q) :
    canonical q t < q ∧ canonical q t = t%q := by
  unfold canonical
  split
  · rename_i small
    exact ⟨small,(Nat.mod_eq_of_lt small).symm⟩
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ t),Nat.mod_eq_of_lt (by omega : t-q < q)]
    omega

theorem bounded {b q t n : Nat} (base : 0 < b) (low : q%b = 1) (size : t < b^n*q) :
    reduce b q n t < 2*q := by
  obtain ⟨m, small, eq⟩ := packed base low n t
  have bound := Nat.mul_le_mul_right q (Nat.le_of_lt small)
  apply Nat.lt_of_mul_lt_mul_left (a:=b^n)
  rw [Nat.mul_comm (b^n),eq,Nat.mul_comm 2 q,Nat.mul_assoc (b^n) q 2 |>.symm]
  omega

theorem correct {b q n x y : Nat} (base : 0 < b) (low : q%b = 1)
    (hx : x < b^n) (hy : y < q) :
    mont b q n x y < q ∧ mont b q n x y * b^n % q = x*y % q := by
  obtain ⟨_,_,eq⟩ := packed base low n (x*y)
  obtain ⟨small,can⟩ := single_subtraction (bounded base low (Nat.mul_lt_mul_of_lt_of_lt hx hy))
  refine ⟨small, ?_⟩
  rw [mont,can,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,eq,Nat.add_mul_mod_self_right]

abbrev limb : Nat := 2^64
abbrev radix : Nat := 2^256

theorem proth_low (k : Nat) : (k*2^128 + 1) % limb = 1 := by
  rw [show k*2^128+1 = 1+(k*limb)*limb by rw [Nat.add_comm,Nat.mul_assoc]; rfl,
      Nat.add_mul_mod_self_right]
  rfl

theorem four_limbs {k x y : Nat}
    (hx : x < radix) (hy : y < k*2^128+1) :
    let q := k*2^128+1
    mont limb q 4 x y < q ∧ mont limb q 4 x y * radix % q = x*y % q :=
  correct (by decide : 0 < limb) (proth_low k) hx hy

-- One multiply-add in accumulate has a 128-bit accumulator. The carry
-- entering the next limb is a 64-bit natural again.
theorem mac_bound {a b word carry : Nat}
    (ha : a < limb) (hb : b < limb) (hw : word < limb) (hc : carry < limb) :
    a*b+word+carry < 2^128 ∧ (a*b+word+carry)/limb < limb := by
  have ab := Nat.mul_le_mul (by omega : a ≤ limb-1) (by omega : b ≤ limb-1)
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < limb)]
  unfold limb at *
  omega

theorem radix_coprime {q b : Nat} (low : q%b = 1) (n : Nat) :
    Nat.Coprime q (b^n) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, low]
  simp

theorem unscale {q b n x y : Nat} (low : q%b = 1) (hx : x < q) (hy : y < q)
    (eq : x*b^n % q = y*b^n % q) : x = y := by
  have h := Bridge.divides eq
  rw [Bridge.gap, ← Nat.mul_sub_right_distrib, ← Nat.mul_sub_right_distrib, ← Nat.add_mul] at h
  have small := (radix_coprime low n).dvd_of_dvd_mul_right h
  have zero := Nat.mod_eq_zero_of_dvd small
  rw [Nat.mod_eq_of_lt (by omega : x-y+(y-x) < q)] at zero
  omega

def encode (b q n a : Nat) := a*b^n % q

theorem encode_block {b q n x : Nat} (base : 0 < b) (low : q%b = 1)
    (positive : 0 < q) (raw : x < b^n) :
    mont b q n x (b^n*b^n % q) = encode b q n x := by
  obtain ⟨small, eq⟩ := correct base low raw (Nat.mod_lt (b^n*b^n) positive)
  apply unscale (n:=n) low small (Nat.mod_lt _ positive)
  rw [eq, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

theorem multiply {b q : Nat} {n : Nat} (base : 0 < b) (low : q%b = 1)
    (positive : 0 < q) (fits : q ≤ b^n) (x y : Nat) :
    mont b q n (encode b q n x) (encode b q n y) = encode b q n (x*y) := by
  obtain ⟨small,eq⟩ := correct base low (Nat.lt_of_lt_of_le (Nat.mod_lt (x*b^n) positive) fits)
    (Nat.mod_lt (y*b^n) positive)
  unfold encode
  apply unscale (n:=n) low small (Nat.mod_lt _ positive)
  rw [eq, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  rw [Nat.mul_assoc x, Nat.mul_left_comm (b^n) y, Nat.mul_assoc x y, Nat.mul_assoc,
      Nat.mul_assoc]

theorem decode {b q n : Nat} (base : 0 < b) (low : q%b = 1)
    (positive : 1 < q) (fits : q ≤ b^n) (x : Nat) :
    mont b q n (encode b q n x) 1 = x%q := by
  have pos : 0 < q := by omega
  obtain ⟨small,eq⟩ := correct base low (Nat.lt_of_lt_of_le (Nat.mod_lt (x*b^n) pos) fits) positive
  apply unscale (n:=n) low small (Nat.mod_lt _ pos)
  rw [eq,Nat.mul_one,Nat.mod_mod,Nat.mod_mul_mod]

theorem add_encoded {q : Nat} (positive : 0 < q) (b n x y : Nat) :
    canonical q (encode b q n x + encode b q n y) = encode b q n (x+y) := by
  have a := Nat.mod_lt (x*b^n) positive
  have c := Nat.mod_lt (y*b^n) positive
  unfold encode
  rw [(single_subtraction (by omega : x*b^n%q+y*b^n%q < 2*q)).2, ← Nat.add_mod, Nat.add_mul]

-- A radix block may be unreduced. The accumulator represents the prefix,
-- so multiplying by encoded R before adding the next block is Horner.
theorem block_step {b q n x : Nat} (base : 0 < b) (low : q%b = 1)
    (positive : 0 < q) (fits : q ≤ b^n) (raw : x < b^n) (prefixValue : Nat) :
    canonical q (mont b q n (encode b q n prefixValue) (b^n*b^n % q)
      + mont b q n x (b^n*b^n % q)) = encode b q n (prefixValue*b^n+x) := by
  rw [encode_block base low positive raw]
  change canonical q (mont b q n (encode b q n prefixValue) (encode b q n (b^n))
      + encode b q n x) = _
  rw [multiply base low positive fits, add_encoded positive]

theorem top_word {x y q : Nat} (low : q%limb = 1)
    (slack : 2*q < radix) (hx : x < radix) (hy : y < q) :
    reduce limb q 4 (x*y) < radix := by
  have sz : x*y < limb^4*q := Nat.mul_lt_mul_of_lt_of_lt hx hy
  exact Nat.lt_trans (bounded (by decide : 0 < limb) low sz) slack

#print axioms encode_block
#print axioms multiply
#print axioms decode
#print axioms add_encoded
#print axioms block_step
#print axioms top_word
#print axioms cancel
#print axioms packed
#print axioms four_limbs
#print axioms mac_bound
end No.Montgomery
