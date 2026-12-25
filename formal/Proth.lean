import Std

/- Correctness of the Proth acceptance condition and the radix-two
   roots used by proof/src/variable.rs. All operations in this file
   are on mathematical naturals. -/
namespace No.Proth

def Half (q w s : Nat) := (w ^ (2^s) + 1) % q = 0

def Order (q w n : Nat) :=
  w ^ n % q = 1 ∧ ∀ i, 0 < i → i < n → w ^ i % q ≠ 1

theorem square {q x : Nat} (size : 2 < q) (h : (x+1) % q = 0) : x^2 % q = 1 := by
  have a : (x*x+x) % q = 0 := by
    rw [← Nat.mul_succ,Nat.mul_mod,h]
    simp
  calc
    x^2 % q = (x*x+(x+1)) % q := by rw [Nat.pow_two,Nat.add_mod (x*x),h]; simp
    _ = 1 := by rw [← Nat.add_assoc,Nat.add_mod,a,Nat.mod_eq_of_lt (by omega : 1 < q)]
                simp [Nat.mod_eq_of_lt (by omega : 1 < q)]

theorem half_ne {q w s} (size : 2 < q) (h : Half q w s) : w^(2^s) % q ≠ 1 := by
  intro wrong
  unfold Half at h
  rw [Nat.add_mod,wrong,Nat.mod_eq_of_lt (by omega : 1 < q),
      Nat.mod_eq_of_lt (by omega : 1+1 < q)] at h
  contradiction

theorem full {q w s} (size : 2 < q) (h : Half q w s) : w^(2^(s+1)) % q = 1 := by
  rw [Nat.pow_succ,Nat.pow_mul]
  exact square size h

private theorem periodic {q w n : Nat} (period : w^n % q = 1) (i : Nat) :
    w^(n+i) % q = w^i % q := by
  rw [Nat.pow_add,Nat.mul_mod,period,Nat.one_mul,Nat.mod_mod]

theorem order {q w s} (size : 2 < q) (h : Half q w s) : Order q w (2^(s+1)) := by
  refine ⟨full size h,?_⟩
  induction s generalizing w with
  | zero =>
    intro i pos bound
    have : i = 2^0 := by simp at bound; omega
    subst i
    exact half_ne size h
  | succ s ih =>
    have next : Half q (w^2) s := by
      unfold Half at *
      rw [← Nat.pow_mul,Nat.mul_comm 2,← Nat.pow_succ]
      exact h
    intro i pos bound eq
    have sq : (w^2)^i % q = 1 := by
      rw [← Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul,Nat.pow_mod,eq]
      simp [Nat.mod_eq_of_lt (by omega : 1 < q)]
    rcases Nat.lt_trichotomy i (2^(s+1)) with small | same | large
    · exact ih next i pos small sq
    · exact half_ne size h (same ▸ eq)
    · let j := i - 2^(s+1)
      have short : j < 2^(s+1) := by rw [Nat.pow_succ] at bound; unfold j; omega
      have hit := periodic (full size next) j
      rw [show 2^(s+1)+j=i by unfold j; omega] at hit
      exact ih next j (by unfold j; omega) short (hit.symm.trans sq)

private theorem different {q w n i j : Nat} (ok : Order q w n)
    (lt : i < j) (bound : j < n) : w^i % q ≠ w^j % q := by
  intro eq
  have same : w^(n-i+i) % q = w^(n-i+j) % q := by
    rw [Nat.pow_add,Nat.pow_add w (n-i) j,Nat.mul_mod,eq,← Nat.mul_mod]
  rw [show n-i+i=n by omega,show n-i+j=n+(j-i) by omega,periodic ok.1,ok.1] at same
  exact ok.2 (j-i) (by omega) (by omega) same.symm

theorem distinct {q w n} (ok : Order q w n) :
    ((List.range n).map (fun i => w^i % q)).Nodup := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp_of_mem fun _ hj lt =>
    different ok lt (List.mem_range.mp hj)

private theorem pigeonhole {xs ys : List Nat} (nd : xs.Nodup)
    (incl : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hit := incl x (by simp)
    have pos : 0 < ys.length := List.length_pos_of_mem hit
    have bound : xs.length ≤ (ys.erase x).length := by
      apply ih tail
      intro y hy
      have ne : y ≠ x := by intro eq; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (incl y (by simp [hy]))
    rw [List.length_erase_of_mem hit] at bound
    simp; omega

theorem modulus_bound {q w n} (pos : 0 < q) (ok : Order q w n) : n ≤ q := by
  have h := pigeonhole (ys:=List.range q) (distinct ok) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ pos))
  simpa using h

theorem factor_bound {q w s d} (h : Half q w s) (odd : q%2 = 1) (divides : d ∣ q)
    (nontrivial : 1 < d) : 2^(s+1) ≤ d := by
  have size : 2 < d := by
    by_cases eq : d = 2
    · rw [eq] at divides
      have := Nat.mod_eq_zero_of_dvd divides
      omega
    omega
  have inherited : Half d w s := by
    unfold Half at *
    rw [← Nat.mod_mod_of_dvd _ divides,h,Nat.zero_mod]
  exact modulus_bound (by omega) (order size inherited)

def Prime (q : Nat) := 1 < q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

-- Every nontrivial factor inherits the order witness. Two such factors
-- would exceed the public upper bound for the candidate.
theorem prime {q w s} (size : 2 < q) (odd : q%2 = 1)
    (small : q < 2^(s+1)*2^(s+1)) (h : Half q w s) : Prime q := by
  refine ⟨by omega,?_⟩
  intro d hd
  obtain ⟨e,eq⟩ := hd
  by_cases left : d ≤ 1
  · cases d with
    | zero => simp at eq; omega
    | succ => omega
  by_cases right : e ≤ 1
  · cases e with
    | zero => simp at eq; omega
    | succ e =>
      have : e=0 := by omega
      subst e; simp at eq; omega
  have a := factor_bound h odd (d:=d) ⟨e,eq⟩ (by omega)
  have b := factor_bound h odd (d:=e) ⟨d,eq.trans (Nat.mul_comm d e)⟩ (by omega)
  exact False.elim (Nat.not_le.mpr small (eq.symm ▸ Nat.mul_le_mul a b))

theorem radix {q w s} (size : 2 < q) (h : Half q w s)
    {j : Nat} (le : j ≤ s) :
    Order q (w^(2^(s-j)) % q) (2^(j+1)) := by
  apply order size
  unfold Half at *
  rw [Nat.add_mod,Nat.pow_mod (w^(2^(s-j)) % q),Nat.mod_mod,
      ← Nat.pow_mod,← Nat.pow_mul,← Nat.pow_add,Nat.sub_add_cancel le,← Nat.add_mod]
  exact h

#print axioms order
#print axioms distinct
#print axioms prime
#print axioms radix
end No.Proth
