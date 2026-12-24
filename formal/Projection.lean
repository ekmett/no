import Std

/- A deterministic counting lemma for integer projection. The sampler
   and the argument that the record is bound before it runs are separate. -/
namespace No.Projection

private def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

private theorem coprime_prod {x : Nat} {qs : List Nat}
    (h : ∀ q ∈ qs, Nat.Coprime x q) : Nat.Coprime x (product qs) := by
  induction qs with
  | nil => simp [product]
  | cons q qs ih =>
    rw [product]
    exact (h q (by simp)).mul_right (ih fun y hy => h y (by simp [hy]))

private theorem prod_dvd {qs : List Nat} {n : Nat}
    (sep : qs.Pairwise Nat.Coprime) (bad : ∀ q ∈ qs, q ∣ n) : product qs ∣ n := by
  induction qs with
  | nil => simp [product]
  | cons q qs ih =>
    obtain ⟨away, tail⟩ := List.pairwise_cons.mp sep
    rw [product]
    exact (coprime_prod away).mul_dvd_of_dvd_of_dvd
      (bad q (by simp)) (ih tail (fun y hy => bad y (by simp [hy])))

private theorem prod_lower {qs : List Nat} {b : Nat}
    (large : ∀ q ∈ qs, 2 ^ b ≤ q) : 2 ^ (b * qs.length) ≤ product qs := by
  induction qs with
  | nil => simp [product]
  | cons q qs ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, Nat.pow_add, product]
    exact Nat.mul_le_mul (large q (by simp)) (ih fun y hy => large y (by simp [hy]))

/-- Take n to be the magnitude of any one nonzero, fixed residual.
    Distinct prime divisors give a pairwise coprime list. -/
theorem bad_count {qs : List Nat} {n B b : Nat} (positive : 0 < n)
    (bounded : n < 2 ^ B) (sep : qs.Pairwise Nat.Coprime)
    (large : ∀ q ∈ qs, 2 ^ b ≤ q) (bad : ∀ q ∈ qs, q ∣ n) :
    b * qs.length < B := by
  have lower := Nat.le_trans (prod_lower large) (Nat.le_of_dvd positive (prod_dvd sep bad))
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lower bounded)

theorem no_nat_count {qs : List Nat} {n B : Nat} (positive : 0 < n)
    (bounded : n < 2 ^ B) (sep : qs.Pairwise Nat.Coprime)
    (large : ∀ q ∈ qs, 2 ^ 253 ≤ q) (bad : ∀ q ∈ qs, q ∣ n) :
    qs.length ≤ (B - 1) / 253 := by
  have := bad_count positive bounded sep large bad
  omega

-- Independently bounded output z. Neither subtraction wraps.
theorem residual_bound {x y z w : Nat} (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) (hz : z < 2 ^ w) :
    (x * y - z) + (z - x * y) < 2 ^ (2 * w) ∧
    (x + y - z) + (z - (x + y)) < 2 ^ (w + 1) ∧
    (x - y) + (y - x) < 2 ^ w := by
  have xy : x * y < 2 ^ (2 * w) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have zw := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ 2 * w)
  rw [Nat.pow_succ]
  omega

example : (2 * 512 - 1) / 253 = 4 := by decide
example : 100000 * 4 * 2 ^ 105 < (2 ^ 124 : Nat) := by decide

#print axioms bad_count
#print axioms no_nat_count
#print axioms residual_bound
end No.Projection
