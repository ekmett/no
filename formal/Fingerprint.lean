import Polynomial
import Link

/- The two lists are fixed before a fresh nonzero challenge is drawn.
   Both use the same implicit zero extension. -/
namespace No.Fingerprint
open No.Polynomial
variable {F : Type} [Lean.Grind.Field F]

theorem horner_degree (n : Nat) (v : Nat → F) :
    Degree n (fun z => horner (n+1) v z) := by
  induction n generalizing v with
  | zero =>
    have eq : (fun z => horner 1 v z) = (fun _ => v 0) := by
      funext z
      simp [horner]
      <;> grind
    rw [eq]
    exact .constant _
  | succ n ih =>
    exact .step (v 0) (ih (fun i => v (i+1)))

theorem trim {n m : Nat} {v : Nat → F} (le : n ≤ m)
    (pad : ∀ i, n ≤ i → i < m → v i = 0) (z : F) :
    horner m v z = horner n v z := by
  induction m generalizing v n with
  | zero =>
    have : n = 0 := by omega
    rw [this]
  | succ m ih =>
    cases n with
    | zero =>
      rw [horner.eq_2, pad 0 (by omega) (by omega),
          ih (n := 0) (v := fun i => v (i+1)) (by omega)
            (fun i _ h => pad (i+1) (by omega) (by omega)), horner, horner]
      grind
    | succ n =>
      rw [horner.eq_2, horner.eq_2]
      rw [ih (n := n) (v := fun i => v (i+1)) (by omega)
            (fun i _ h => pad (i+1) (by omega) (by omega))]

/-- Agreement at n distinct nonzero points implies equality of all n
    entries. Proof by peeling the constant term at each step. -/
theorem recover {n : Nat} {v w : Nat → F} {xs : List F}
    (sep : xs.Nodup) (nz : ∀ x ∈ xs, x ≠ 0) (enough : n ≤ xs.length)
    (same : ∀ x ∈ xs, horner n v x = horner n w x) :
    ∀ i, i < n → v i = w i := by
  induction n generalizing v w with
  | zero => intro i hi; omega
  | succ n ih =>
    have all := ((horner_degree n v).sub (horner_degree n w)).zeros xs sep enough
      (by
        intro x hx
        have := same x hx
        grind)
    have head : v 0 = w 0 := by
      have eq := all 0
      rw [horner.eq_2, horner.eq_2] at eq
      grind
    have tail : ∀ x ∈ xs, horner n (fun i => v (i+1)) x = horner n (fun i => w (i+1)) x := by
      intro x hx
      have eq := same x hx
      have := nz x hx
      rw [horner.eq_2, horner.eq_2, head] at eq
      grind
    intro i hi
    cases i with
    | zero => exact head
    | succ i => exact ih (by omega) tail i (by omega)

/-- Bound the number of accepting points for unequal fixed columns. It
    is the unpadded wire count that controls this term. -/
theorem collisions {depth n : Nat} {v w : Nat → F} {xs : List F}
    (fits : n ≤ 2^depth)
    (padding : ∀ i, n ≤ i → i < 2^depth → v i = 0)
    (diff : ∃ i, i < n ∧ v i ≠ w i)
    (sep : xs.Nodup) (nz : ∀ z ∈ xs, z ≠ 0)
    (outside : ∀ z ∈ xs, domainPower depth z ≠ 1)
    (pass : ∀ z ∈ xs, scale depth z * mle depth v z = horner n w z) :
    xs.length < n := by
  apply Nat.lt_of_not_ge
  intro enough
  have same : ∀ z ∈ xs, horner n v z = horner n w z := by
    intro z hz
    have link := pass z hz
    rw [column_link depth v z (outside z hz), trim fits padding z] at link
    exact link
  obtain ⟨i, hi, bad⟩ := diff
  exact bad (recover sep nz enough same i hi)

#print axioms horner_degree
#print axioms recover
#print axioms collisions
end No.Fingerprint
