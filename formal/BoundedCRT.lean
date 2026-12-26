import Bridge
import DigitAgreement

/- A product criterion for a single fixed integer residual. Every test
   uses the same statement, ordered inputs and integer witnesses.
   This argument does not establish the required agreement of inputs. -/
namespace No.BoundedCRT
set_option exponentiation.threshold 300
open Projection Bridge
variable {ps : List Nat}

/-- Only the size of the product matters. The moduli need not have
    the same width or even be prime. -/
theorem zero {r : Nat} (sep : ps.Pairwise Nat.Coprime) (small : r < product ps)
    (tests : ∀ p ∈ ps, p ∣ r) : r = 0 := by
  apply Classical.byContradiction; intro ne
  exact Nat.not_le_of_gt small (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (prod_dvd sep tests))

theorem equal {a b : Nat} (sep : ps.Pairwise Nat.Coprime) (small : gap a b < product ps) :
    a = b ↔ ∀ p ∈ ps, a % p = b % p := by
  constructor
  · rintro rfl _ _; rfl
  · intro tests
    have h := zero sep small (fun p hp => divides (tests p hp))
    unfold gap at h
    omega

-- The divisor count based solely on a common lower bound is a
-- sufficient condition for the exact product test.
theorem capacity {b B : Nat} (positive : 0 < b) (large : ∀ p ∈ ps, 2^b ≤ p)
    (many : (B-1)/b < ps.length) : 2^B ≤ product ps := by
  have h := Nat.lt_mul_of_div_lt many positive
  rw [Nat.mul_comm] at h
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (prod_lower large)

-- At least one pass is required to check order and disequality.
theorem record {gs : List Gate} {v : Values}
    (live : ps ≠ []) (sep : ps.Pairwise Nat.Coprime)
    (small : ∀ g ∈ gs, residual v g < product ps) :
    Accept gs v ↔ ∀ p ∈ ps, ∃ f, Pass gs v f p := by
  constructor
  · intro ok p _
    exact ⟨fun i => v i % p,complete ok (fun _ _ _ _ => rfl)⟩
  · intro tests g hg
    apply Classical.byContradiction; intro bad
    have all (p) (hp : p ∈ ps) : 0 < residual v g ∧ p ∣ residual v g := by
      obtain ⟨f,link,checked⟩ := tests p hp
      exact failed_gate (link g hg) (checked g hg) bad
    obtain ⟨p,hp⟩ := ps.exists_mem_of_ne_nil live
    exact Nat.ne_of_gt (all p hp).1
      (zero sep (small g hg) fun q hq => (all q hq).2)

theorem of_bound {gs : List Gate} {v : Values} {B : Nat}
    (live : ps ≠ []) (sep : ps.Pairwise Nat.Coprime)
    (small : ∀ g ∈ gs, residual v g < 2^B) (room : 2^B ≤ product ps) :
    Accept gs v ↔ ∀ p ∈ ps, ∃ f, Pass gs v f p :=
  record live sep (fun g hg => Nat.lt_of_lt_of_le (small g hg) room)

theorem plan {gs : List Gate} {v : Values} {w : Nat}
    (range : RangeOK gs v w) (live : ps ≠ []) (sep : ps.Pairwise Nat.Coprime)
    (room : 2^(bits w gs) ≤ product ps) :
    Accept gs v ↔ ∀ p ∈ ps, ∃ f, Pass gs v f p := by
  apply of_bound live sep _ room
  intro g hg
  have le := bits_least.mp (Nat.le_refl (bits w gs)) g hg
  exact Nat.lt_of_lt_of_le (bounded (range g hg)) (Nat.pow_le_pow_right (by decide) le)

open DigitAgreement
variable {q y k n : Nat} {x c : Nat → Nat}

theorem sides (size : q < 2^254) (canonical : y < q) (coeff : ∀ i < n, c i < q)
    (small : mass x n < 2^28) (short : k < 2^28) :
    total x c n < 2^282 ∧ y + k*q < 2^282 := by
  have limit : 2^28*q ≤ 2^282 :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt size)) (by decide)
  have pos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) canonical
  constructor
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
      (total_le fun i hi => Nat.le_of_lt (coeff i hi))
      (Nat.mul_lt_mul_of_pos_right small pos)) limit
  · have h := Nat.mul_le_mul_right q (show k+1 ≤ 2^28 from short)
    rw [Nat.succ_mul] at h
    omega

theorem fixed (size : q < 2^254) (canonical : y < q) (coeff : ∀ i < n, c i < q)
    (small : mass x n < 2^28) (short : k < 2^28)
    (sep : ps.Pairwise Nat.Coprime) (room : 2^282 ≤ product ps) :
    total x c n = y + k*q ↔ ∀ p ∈ ps, total x c n % p = (y + k*q) % p := by
  obtain ⟨left,right⟩ := sides size canonical coeff small short
  apply equal sep
  unfold gap
  omega

/-- The quotient is chosen once, outside the quantifier over moduli.
    No test may change a coefficient, an input or the claimed answer. -/
theorem agreement (size : q < 2^254) (canonical : y < q) (coeff : ∀ i < n, c i < q)
    (small : mass x n < 2^28) (sep : ps.Pairwise Nat.Coprime) (room : 2^282 ≤ product ps) :
    total x c n % q = y ↔
      ∃ k < 2^28, ∀ p ∈ ps, total x c n % p = (y + k*q) % p := by
  have pos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) canonical
  rw [DigitAgreement.agreement pos size canonical coeff small,
    packed B 8 (fun i hi => Nat.lt_trans (coeff i hi) (Nat.lt_trans size (by decide)))]
  exact exists_congr fun k => and_congr_right fun short =>
    fixed size canonical coeff small short sep room

theorem five (size : q < 2^254) (canonical : y < q) (coeff : ∀ i < n, c i < q)
    (small : mass x n < 2^28) (sep : ps.Pairwise Nat.Coprime)
    (large : ∀ p ∈ ps, 2^63 ≤ p) (many : 5 ≤ ps.length) :
    total x c n % q = y ↔
      ∃ k < 2^28, ∀ p ∈ ps, total x c n % p = (y + k*q) % p :=
  agreement size canonical coeff small sep (capacity (by decide) large many)

-- The common lower bound 2^2 asks for four tests. Even the sum
-- of the individual floor logs is only seven. The actual product
-- of these three coprime moduli already covers eight bits.
example : [5,7,11].Pairwise Nat.Coprime ∧ 2^8 ≤ product [5,7,11] ∧
    (8-1)/2 = 3 ∧ Nat.log2 5 + Nat.log2 7 + Nat.log2 11 = 7 := by decide

-- Changing the quotient for each test would let 1 = 0 + 3*k pass
-- both moduli, despite the product exceeding every permitted gap.
-- A common quotient of 37 would also pass without the range check.
#guard
  let ps := [5,11]
  let valid := fun (p k : Nat) => 1 % p == (k*3) % p
  ps.all (fun p => valid p 37 && (List.range 5).any (valid p)) &&
    !(List.range 5).any (fun k => ps.all (fun p => valid p k))

#print axioms equal
#print axioms capacity
#print axioms record
#print axioms of_bound
#print axioms plan
#print axioms sides
#print axioms fixed
#print axioms agreement
#print axioms five
end No.BoundedCRT
