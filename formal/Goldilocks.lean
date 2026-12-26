import PrimeField

/- The early agreement field is fixed. Its certificate is independent
   of the later prime selected for arithmetic projection. -/
namespace No.Goldilocks

def p : Nat := 2^64 - 2^32 + 1
def w : Nat := 1753635133440165772

theorem value : p = 18446744069414584321 := by decide
theorem size : 2 < p := by decide

-- Each step uses a square followed by a small multiplication. In the
-- certificate the accumulated residue always fits in one 64-bit word.
private def chain (q a b : Nat) : Nat → Nat
  | 0 => a % q
  | n+1 => ((chain q a b n)^2 * b) % q

private theorem step (q a b n : Nat) :
    chain q a b n = (a^(2^n) * b^(2^n-1)) % q := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    have e : 2^(n+1)-1 = (2^n-1)*2+1 := by
      have := Nat.two_pow_pos n
      rw [Nat.pow_succ]; omega
    rw [chain,ih,Nat.mul_mod,Nat.pow_mod (_ % q),Nat.mod_mod,← Nat.pow_mod,
      ← Nat.mul_mod,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc,
      ← Nat.pow_succ b,e,Nat.pow_succ 2 n]

private theorem ones (q a n : Nat) : chain q 1 a n = a^(2^n-1) % q := by
  rw [step,Nat.one_pow,Nat.one_mul]

-- Remove the odd factor of p-1 from the order of 7. The kernel
-- checks the residue chain without evaluating the full power.
theorem witness : 7^(2^32-1) % p = w :=
  (ones p 7 32).symm.trans (by decide)

private theorem checked {q x n : Nat} (ok : (chain q x 1 n + 1) % q = 0) :
    Proth.Half q x n := by
  rw [step,Nat.one_pow,Nat.mul_one,Nat.mod_add_mod] at ok
  exact ok

theorem half : Proth.Half p w 31 := checked (by decide)

theorem prime : Proth.Prime p := Proth.prime size (by decide) (by decide) half

theorem order : Proth.Order p w (2^32) := Proth.order size half

theorem radix_order {j : Nat} (le : j ≤ 31) :
    Proth.Order p (w^(2^(31-j)) % p) (2^(j+1)) := Proth.radix size half le

def modulus : PrimeField.Modulus := ⟨p,prime⟩
abbrev F := PrimeField.Residue modulus
def encoding : Air.Encoding F p := PrimeField.encoding modulus
theorem odd : (2:F) ≠ 0 := PrimeField.two_ne_zero modulus size

def root : F := encoding.cast w
theorem root_ok : FFT.root 32 root := PrimeCheck.half_root size half encoding

-- As in PrimeField.radix, the parameter is the log half-domain size.
def radix (j : Nat) : F := root ^ (2^(31-j) : Nat)
theorem radix_ok {j : Nat} (le : j ≤ 31) : FFT.root (j+1) (radix j) := by
  change radix j ^ (2^j : Nat) = -1
  rw [radix,Coset.power_power,← Nat.pow_add,Nat.sub_add_cancel le]
  exact root_ok

private theorem cast_power (a n : Nat) :
    encoding.cast (a^n % p) = encoding.cast a ^ n := by
  have reduce : encoding.cast (a^n % p) = encoding.cast (a^n) :=
    (encoding.eq _ _).mpr (Nat.mod_mod ..)
  exact reduce.trans (Lean.Grind.Semiring.natCast_pow (α:=F) a n)

theorem root_base : root = encoding.cast 7 ^ (2^32-1 : Nat) := by
  rw [← cast_power,witness]
  rfl

theorem radix_val (j : Nat) :
    PrimeField.val modulus (radix j) = w^(2^(31-j)) % p := by
  rw [radix,root,← cast_power]
  exact (PrimeField.val_cast ..).trans (Nat.mod_mod ..)

-- At order four the root is 2^48. Transform [1,2,3,4] in natural order.
#guard PrimeField.val modulus (radix 1) == 281474976710656
#guard Id.run do
  let v := fun i => encoding.cast (i+1)
  return (List.range 4).map (fun i => PrimeField.val modulus (FFT.fft 2 (radix 1) v i)) ==
    [10,18446181119461163007,18446744069414584319,562949953421310]

#print axioms witness
#print axioms prime
#print axioms order
#print axioms radix_order
#print axioms encoding
#print axioms root_ok
#print axioms radix_ok
#print axioms root_base
#print axioms radix_val
end No.Goldilocks
