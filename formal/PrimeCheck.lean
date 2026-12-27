import Proth
import Montgomery
import FFT
import Air

/- Executable arithmetic test for one candidate of Field::select,
   using the four-limb Montgomery reduction specification. -/
namespace No.PrimeCheck
open Montgomery

abbrev modulus (k : Nat) := k * 2^128 + 1
abbrev enc (q : Nat) := encode limb q 4
abbrev times (q : Nat) := mont limb q 4
abbrev plus (q x y : Nat) := canonical q (x+y)

def power (q : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, r, _, _ => r
  | fuel+1,r,x,n =>
    if n=0 then r else
      power q fuel (if n%2=1 then times q r x else r) (times q x x) (n/2)

def loop (mul : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => loop mul n (mul x x)

def squares (q : Nat) := loop (times q)

structure Fits (q : Nat) : Prop where
  low : q % limb = 1
  size : 2 < q
  width : q ≤ limb^4

theorem times_enc {q} (fit : Fits q) (x y) :
    times q (enc q x) (enc q y) = enc q (x*y) :=
  multiply (by decide) fit.low (Nat.lt_trans (by decide) fit.size) fit.width x y

theorem power_ok {q} (fit : Fits q) (fuel x r n : Nat) (small : n < 2^fuel) :
    power q fuel (enc q r) (enc q x) n = enc q (r * x^n) := by
  induction fuel generalizing x r n with
  | zero =>
    have : n = 0 := by simpa using small
    subst n
    simp [power]
  | succ fuel ih =>
    rw [power]
    split
    · subst n; simp
    rw [Nat.pow_succ] at small
    have le : n/2 < 2^fuel := by omega
    have decomp : x^n = x^(n%2) * (x*x)^(n/2) := by
      rw [← Nat.pow_two x,← Nat.pow_mul,← Nat.pow_add,Nat.mod_add_div]
    rw [times_enc fit x x]
    split
    · rename_i odd
      rw [times_enc fit r x, ih _ _ _ le,decomp,odd,Nat.pow_one,Nat.mul_assoc]
    · rename_i even
      rw [ih _ _ _ le,decomp,show n%2=0 by omega,Nat.pow_zero,Nat.one_mul]

private theorem loop_ok (f : Nat → Nat) (mul : Nat → Nat → Nat)
    (step : ∀ x, mul (f x) (f x) = f (x*x)) (n x : Nat) :
    loop mul n (f x) = f (x^(2^n)) := by
  induction n generalizing x with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop,step,ih,← Nat.pow_two x,← Nat.pow_mul,Nat.mul_comm 2,← Nat.pow_succ]

theorem squares_ok {q} (fit : Fits q) (n x : Nat) :
    squares q n (enc q x) = enc q (x^(2^n)) :=
  loop_ok (enc q) (times q) (fun t => times_enc fit t t) n x

theorem zero_iff {q} (fit : Fits q) (x) : enc q x = 0 ↔ x%q = 0 := by
  constructor
  · intro eq
    have dvd : q ∣ x * limb^4 := Nat.dvd_of_mod_eq_zero eq
    exact Nat.mod_eq_zero_of_dvd ((radix_coprime fit.low 4).dvd_of_dvd_mul_right dvd)
  · intro eq
    unfold enc encode
    rw [Nat.mul_mod,eq,Nat.zero_mul,Nat.zero_mod]

def validK (k : Nat) := 2^125 ≤ k ∧ k < 2^126 ∧ k%2 = 1
instance (k : Nat) : Decidable (validK k) := by unfold validK; infer_instance

theorem range {k} (h : validK k) :
    2^253 < modulus k ∧ modulus k < 2^254 ∧ modulus k % 2 = 1 ∧ Fits (modulus k) := by
  obtain ⟨lo,hi,_⟩ := h
  have low := proth_low k
  refine ⟨?_,?_,?_,low,?_,?_⟩ <;> unfold modulus <;> unfold limb at * <;> omega

def testAt (s k a : Nat) : Option Nat :=
  let q := modulus k
  let w := power q 128 (enc q 1) (enc q a) k
  if validK k ∧ 2 ≤ a ∧ a < 2^128 ∧ plus q (squares q s w) (enc q 1) = 0
    then some (times q w 1) else none

private theorem reduce_power (x n q : Nat) :
    ((x%q)^n+1)%q = (x^n+1)%q := by
  rw [Nat.add_mod,Nat.pow_mod (x%q),Nat.mod_mod,← Nat.pow_mod,← Nat.add_mod]

abbrev test := testAt 127

theorem test_iff {s k a w} : testAt s k a = some w ↔
    validK k ∧ 2 ≤ a ∧ a < 2^128 ∧ w = a^k % modulus k ∧ Proth.Half (modulus k) w s := by
  by_cases h : validK k
  · obtain ⟨_,_,_,fit⟩ := range h
    have small : k < 2^128 := Nat.lt_trans h.2.1 (by decide)
    have pos : 1 < modulus k := Nat.lt_trans (by decide) fit.size
    have eq : Proth.Half (modulus k) (a^k % modulus k) s ↔
        ((a^k)^(2^s)+1) % modulus k = 0 := by
      exact iff_of_eq (congrArg (fun y => y = 0) (reduce_power (a^k) (2^s) (modulus k)))
    simp only [testAt,power_ok fit 128 a 1 k small,Nat.one_mul,squares_ok fit,
      plus,enc,add_encoded (Nat.lt_trans (by decide) pos),times,decode (by decide) fit.low pos fit.width]
    split
    · rename_i yes
      have half := eq.mpr ((zero_iff fit _).mp yes.2.2.2)
      constructor
      · intro ok; cases ok; exact ⟨h,yes.2.1,yes.2.2.1,rfl,half⟩
      · rintro ⟨_,_,_,rfl,_⟩; rfl
    · rename_i no
      constructor
      · intro; contradiction
      · rintro ⟨_,lo,hi,rfl,half⟩
        exact False.elim (no ⟨h,lo,hi,(zero_iff fit _).mpr (eq.mp half)⟩)
  · simp [testAt,h]

-- Candidate checks use the same powers and the same rejection test.
-- In compiled Lean reduce a product directly instead of interpreting
-- the four individual Montgomery limbs in unbounded arithmetic.
private def product (q x y : Nat) := x*y%q

private def residue (q a n : Nat) : Nat :=
  if n = 0 then 1%q else
    let y := residue q a (n/2)
    let z := product q y y
    if n%2 = 0 then z else product q z a
termination_by n
decreasing_by all_goals omega

private theorem residue_eq (q a n : Nat) : residue q a n = a^n%q := by
  rw [residue]
  split
  · subst n; rw [Nat.pow_zero]
  · simp only [residue_eq q a (n/2),product,← Nat.mul_mod,← Nat.pow_add]
    split
    · congr 2; omega
    · rw [Nat.mod_mul_mod,← Nat.pow_succ]; congr 2; omega
termination_by n
decreasing_by all_goals omega

private def direct (s k a : Nat) : Option Nat :=
  if validK k ∧ 2 ≤ a ∧ a < 2^128 then
    let q := modulus k
    let w := residue q a k
    if (loop (product q) s w + 1) % q = 0 then some w else none
  else none

private theorem test_direct : testAt = direct := by
  funext s k a
  apply Option.ext
  intro w
  have squares (q x : Nat) : loop (product q) s (x%q) = x^(2^s)%q :=
    loop_ok (· % q) (product q) (fun v => (Nat.mul_mod v v q).symm) s x
  simp only [test_iff,direct,residue_eq,squares,Nat.mod_add_mod,Proth.Half]
  constructor
  · rintro ⟨ok,lo,hi,rfl,half⟩
    rw [reduce_power] at half
    rw [if_pos ⟨ok,lo,hi⟩,if_pos half]
  · intro hit
    split at hit
    · rename_i fit
      split at hit
      · rename_i half
        cases hit
        exact ⟨fit.1,fit.2.1,fit.2.2,rfl,(reduce_power ..).trans half⟩
      · contradiction
    · contradiction

private def candidate := direct 127

@[csimp] private theorem candidate_eq : test = candidate :=
  congrFun test_direct 127

#print axioms candidate_eq

theorem accepted {k a w} (h : test k a = some w) :
    Proth.Prime (modulus k) ∧ Proth.Order (modulus k) w (2^128) ∧
    ∀ j < 128, Proth.Order (modulus k) (w^(2^(127-j)) % modulus k) (2^(j+1)) := by
  obtain ⟨valid,_,_,_,half⟩ := test_iff.mp h
  obtain ⟨_,limit,odd,fit⟩ := range valid
  exact ⟨Proth.prime fit.size odd (Nat.lt_trans limit (by decide)) half,
    Proth.order fit.size half,fun _ le => Proth.radix fit.size half (by omega)⟩

-- The initial 256 doublings compute encoded one. The next 256
-- doublings supply the conversion factor for the 128-bit base.
def twice (q : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => let r := twice q n x; plus q r r

theorem twice_ok {q} (n : Nat) {x : Nat} (small : x < q) :
    twice q n x = x * 2^n % q := by
  induction n with
  | zero => simp [twice,Nat.mod_eq_of_lt small]
  | succ n ih =>
    have lt := Nat.mod_lt (x*2^n) (show 0 < q by omega)
    rw [twice,ih,plus,(single_subtraction (by omega)).2,← Nat.add_mod,Nat.pow_succ,
      ← Nat.mul_assoc,Nat.mul_two]

theorem one_ok {q} (fit : Fits q) : twice q 256 1 = enc q 1 := by
  rw [twice_ok _ (Nat.lt_trans (by decide) fit.size)]
  rfl

theorem convert_ok {q a} (fit : Fits q) (small : a < 2^128) :
    times q a (twice q 256 (twice q 256 1)) = enc q a := by
  have pos : 0 < q := Nat.lt_trans (by decide) fit.size
  have h : twice q 256 1 < q := by
    rw [one_ok fit]; exact Nat.mod_lt _ pos
  rw [twice_ok 256 h,twice_ok 256 (show 1 < q by have := fit.size; omega),
    Nat.one_mul,Nat.mod_mul_mod]
  exact encode_block (by decide) fit.low pos (Nat.lt_trans small (by decide))

-- Transport the exact order certificate to the root condition of the
-- butterfly proofs, assuming a field with the checked residue encoding.
variable {F : Type} [Lean.Grind.Field F]

theorem half_root {q w s} (size : 2 < q) (eq : Proth.Half q w s) (f : Air.Encoding F q) :
    FFT.root (s+1) (f.cast w) := by
  have zero : f.cast 0 = 0 := by have h := f.add 0 0; simp at h; grind
  have one : f.cast 1 = 1 := by
    have h : f.cast 1 ≠ 0 := by
      rw [← zero,Ne,f.eq,Nat.mod_eq_of_lt (show 1 < q by omega),Nat.zero_mod]
      decide
    have m := f.mul 1 1
    simp at m
    grind
  have powers (i : Nat) : f.cast (w^i) = f.cast w ^ i := by
    induction i with
    | zero => rw [Nat.pow_zero,Lean.Grind.Semiring.pow_zero,one]
    | succ i ih => rw [Nat.pow_succ,f.mul,ih,Lean.Grind.Semiring.pow_succ]
  have h : f.cast (w^(2^s)+1) = f.cast 0 := by rw [f.eq,Nat.zero_mod]; exact eq
  rw [f.add,powers,one,zero] at h
  change f.cast w ^ (2^s) = -1
  grind

theorem fft_root {k a w} (passed : test k a = some w) (f : Air.Encoding F (modulus k)) :
    FFT.root 128 (f.cast w) := by
  obtain ⟨valid,_,_,_,half⟩ := test_iff.mp passed
  exact half_root (range valid).2.2.2.size half f

#print axioms power_ok
#print axioms squares_ok
#print axioms test_iff
#print axioms accepted
#print axioms convert_ok
#print axioms fft_root
end No.PrimeCheck
