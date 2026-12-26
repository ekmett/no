import PrimeCheck

/- The canonical residue field of a certified modulus. Keep the type
   separate from Fin so that division always means field division. -/
namespace No.PrimeField

structure Modulus where
  q : Nat
  prime : Proth.Prime q

def Residue (p : Modulus) := Fin p.q

variable (p : Modulus)
attribute [local instance] Lean.Grind.Semiring.natCast

private instance : NeZero p.q := ⟨by have := p.prime.1; omega⟩

instance : DecidableEq (Residue p) := inferInstanceAs (DecidableEq (Fin p.q))

def val (x : Residue p) : Nat := (show Fin p.q from x).val

theorem val_lt (x : Residue p) : val p x < p.q := (show Fin p.q from x).isLt

section
local instance ring : Lean.Grind.CommRing (Residue p) :=
  inferInstanceAs (Lean.Grind.CommRing (Fin p.q))

private theorem cast_eq (a b : Nat) :
    (a : Residue p) = b ↔ a % p.q = b % p.q := by
  change Fin.ofNat p.q a = Fin.ofNat p.q b ↔ _
  simp only [Fin.ofNat, Fin.mk.injEq]

-- Track the coefficients of x modulo q through Euclidean division.
private def coeff (a b : Nat) (u v : Residue p) : Residue p :=
  if a = 0 then v
  else coeff (b % a) a (v - (b/a : Nat) * u) u
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem coeff_ok (x : Residue p) (a b : Nat) (u v : Residue p)
    (ha : x * u = a) (hb : x * v = b) :
    x * coeff p a b u v = (a.gcd b : Residue p) := by
  rw [coeff]
  split
  · subst a; simpa using hb
  · rw [Nat.gcd_rec]
    apply coeff_ok x _ _ _ _ _ ha
    have h := congrArg (fun n : Nat => (n : Residue p)) (Nat.mod_add_div b a)
    simp only [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_mul] at h
    grind
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

section
attribute [local instance] Lean.Grind.Ring.intCast

-- Carry signed coefficients through the same Euclidean quotients.
-- Only the final coefficient needs a residue representative.
private def whole (a b : Nat) (u v : Int) : Int :=
  if a = 0 then v
  else whole (b % a) a (v - (b/a : Nat) * u) u
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem whole_eq (a b : Nat) (u v : Int) :
    coeff p a b u v = (whole a b u v : Residue p) := by
  rw [coeff,whole]
  split
  · rfl
  · rw [← whole_eq (b%a) a (v - (b/a : Nat) * u) u,
      Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_natCast]
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

private def coeffFast (a b : Nat) (u v : Residue p) : Residue p :=
  whole a b (val p u) (val p v)

@[csimp] private theorem coeff_fast : @coeff = @coeffFast := by
  funext p a b u v
  have cast (x : Residue p) : (val p x : Residue p) = x :=
    Fin.ext (Nat.mod_eq_of_lt (val_lt p x))
  rw [coeffFast,← whole_eq,Lean.Grind.Ring.intCast_natCast,
    Lean.Grind.Ring.intCast_natCast,cast,cast]

#print axioms coeff_fast
end

private def inv (x : Residue p) := coeff p (val p x) p.q 1 0

private theorem inv_zero : inv p 0 = 0 := by
  change coeff p 0 p.q 1 0 = 0
  rw [coeff, if_pos rfl]

private theorem cancel {x : Residue p} (h : x ≠ 0) : x * inv p x = 1 := by
  have pos : 0 < val p x := by
    apply Nat.pos_of_ne_zero
    intro eq
    exact h (Fin.ext eq)
  have small := val_lt p x
  have coprime : (val p x).gcd p.q = 1 := by
    rcases p.prime.2 _ (Nat.gcd_dvd_right (val p x) p.q) with one | all
    · exact one
    · have := Nat.gcd_le_left p.q pos
      omega
  have hx : x * 1 = (val p x : Residue p) := by
    rw [Lean.Grind.Semiring.mul_one]
    exact Fin.ext (Nat.mod_eq_of_lt small).symm
  have hq : x * 0 = (p.q : Residue p) := by
    rw [Lean.Grind.Semiring.mul_zero, ← Lean.Grind.Semiring.natCast_zero, cast_eq]
    simp
  rw [inv, coeff_ok p x _ _ _ _ hx hq, coprime, Lean.Grind.Semiring.natCast_one]

private theorem zero_ne_one : (0 : Residue p) ≠ 1 := by
  change ¬ (↑(0 : Nat) : Residue p) = ↑(1 : Nat)
  rw [cast_eq, Nat.zero_mod, Nat.mod_eq_of_lt p.prime.1]
  decide

private theorem inv_inv (x : Residue p) : inv p (inv p x) = x := by
  by_cases h : x = 0
  · rw [h, inv_zero, inv_zero]
  have right := cancel p h
  have nz : inv p x ≠ 0 := by
    intro eq
    rw [eq, Lean.Grind.Semiring.mul_zero] at right
    exact zero_ne_one p right
  rw [← Lean.Grind.Semiring.one_mul (inv p (inv p x)), ← right,
    Lean.Grind.Semiring.mul_assoc, cancel p nz, Lean.Grind.Semiring.mul_one]

-- Fin's default power takes a linear number of steps in the exponent.
private def power (x : Residue p) (n : Nat) : Residue p :=
  if n = 0 then 1 else
    let y := power x (n/2)
    if n%2 = 0 then y*y else y*y*x
termination_by n
decreasing_by omega

private theorem power_eq (x : Residue p) (n : Nat) : power p x n = x^n := by
  rw [power]
  split
  · subst n; exact (Lean.Grind.Semiring.pow_zero x).symm
  · simp only [power_eq x (n/2), ← Lean.Grind.Semiring.pow_add]
    split
    · congr 1; omega
    · rw [← Lean.Grind.Semiring.pow_succ]; congr 1; omega
termination_by n
decreasing_by all_goals omega

private def zpower (x : Residue p) : Int → Residue p
  | .ofNat n => power p x n
  | .negSucc n => inv p (power p x (n+1))

private theorem inv_one : inv p 1 = 1 := by
  simpa only [Lean.Grind.Semiring.one_mul] using cancel p (Ne.symm (zero_ne_one p))

instance field : Lean.Grind.Field (Residue p) where
  toCommRing := { ring p with
    npow := ⟨power p⟩
    pow_zero := fun x => (power_eq p x 0).trans (Lean.Grind.Semiring.pow_zero x)
    pow_succ := fun x n => by
      change power p x (n+1) = power p x n * x
      rw [power_eq, power_eq, Lean.Grind.Semiring.pow_succ] }
  inv := inv p
  div := fun x y => x * inv p y
  zpow := ⟨zpower p⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one p
  inv_zero := inv_zero p
  mul_inv_cancel := cancel p
  zpow_zero x := (power_eq p x 0).trans (Lean.Grind.Semiring.pow_zero x)
  zpow_succ x n := by
    change power p x (n+1) = power p x n * x
    rw [power_eq, power_eq, Lean.Grind.Semiring.pow_succ]
  zpow_neg x n := by
    match n with
    | .ofNat 0 =>
      change power p x 0 = inv p (power p x 0)
      rw [power_eq, Lean.Grind.Semiring.pow_zero, inv_one]
    | .ofNat (_+1) => rfl
    | .negSucc _ => exact (inv_inv p _).symm
end

def encoding : Air.Encoding (Residue p) p.q where
  cast n := (n : Residue p)
  eq := cast_eq p
  add := Lean.Grind.Semiring.natCast_add
  mul := Lean.Grind.Semiring.natCast_mul

theorem val_cast (n : Nat) : val p ((encoding p).cast n) = n % p.q := rfl

theorem cast_val (x : Residue p) : (encoding p).cast (val p x) = x :=
  Fin.ext (Nat.mod_eq_of_lt (val_lt p x))

theorem two_ne_zero (h : 2 < p.q) : (2 : Residue p) ≠ 0 := by
  change (encoding p).cast 2 ≠ (encoding p).cast 0
  rw [Ne, (encoding p).eq, Nat.mod_eq_of_lt h, Nat.zero_mod]
  decide

-- Compare canonical values and the four-limb Montgomery specification.
abbrev toMont (x : Residue p) := PrimeCheck.enc p.q (val p x)

theorem toMont_cast (n : Nat) :
    toMont p ((encoding p).cast n) = PrimeCheck.enc p.q n := by
  exact Nat.mod_mul_mod _ _ _

theorem toMont_add (x y : Residue p) :
    toMont p (x + y) = PrimeCheck.plus p.q (toMont p x) (toMont p y) := by
  rw [← cast_val p x, ← cast_val p y, ← (encoding p).add, toMont_cast,
    toMont_cast, toMont_cast]
  exact (Montgomery.add_encoded (Nat.lt_trans (by decide) p.prime.1) _ _ _ _).symm

theorem toMont_mul (fit : PrimeCheck.Fits p.q) (x y : Residue p) :
    toMont p (x * y) = PrimeCheck.times p.q (toMont p x) (toMont p y) := by
  rw [← cast_val p x, ← cast_val p y, ← (encoding p).mul, toMont_cast,
    toMont_cast, toMont_cast]
  exact (PrimeCheck.times_enc fit _ _).symm

theorem toMont_decode (fit : PrimeCheck.Fits p.q) (x : Residue p) :
    PrimeCheck.times p.q (toMont p x) 1 = val p x := by
  exact (Montgomery.decode (by decide : 0 < Montgomery.limb) fit.low p.prime.1
    fit.width (val p x)).trans (Nat.mod_eq_of_lt (val_lt p x))

variable {k a w : Nat} (passed : PrimeCheck.test k a = some w)

def checked : Modulus := ⟨PrimeCheck.modulus k, (PrimeCheck.accepted passed).1⟩

theorem checked_fits : PrimeCheck.Fits (checked passed).q :=
  (PrimeCheck.range (PrimeCheck.test_iff.mp passed).1).2.2.2

theorem checked_odd : (2 : Residue (checked passed)) ≠ 0 :=
  two_ne_zero _ (checked_fits passed).size

theorem checked_root : FFT.root 128 ((encoding (checked passed)).cast w) :=
  PrimeCheck.fft_root passed _

-- Requested half-domain width 2^j. Exponentiation stays in the field.
def radix (j : Nat) := (encoding (checked passed)).cast w ^ (2^(127-j) : Nat)

theorem checked_radix {j : Nat} (le : j ≤ 127) :
    radix passed j ^ (2^j : Nat) = -1 := by
  rw [radix, Coset.power_power, ← Nat.pow_add, Nat.sub_add_cancel le]
  exact checked_root passed

#print axioms field
#print axioms encoding
#print axioms toMont_add
#print axioms toMont_mul
#print axioms toMont_decode
#print axioms checked_odd
#print axioms checked_root
#print axioms checked_radix
end No.PrimeField
