import Extraction

/- Radix-two domains in physical order. g is the root and s the shift.
   The root certificate states that its half power is -1. -/
namespace No.Coset
open No.Sampling
variable {F : Type} [Lean.Grind.Field F]

def points (m : Nat) (g s : F) := (List.range m).map fun i => s*g^i

theorem length (m : Nat) (g s : F) : (points m g s).length = m := by
  simp [points]

theorem product_power (x y : F) (m : Nat) : (x*y)^m = x^m*y^m := by
  induction m with
  | zero => grind
  | succ k ih => simp only [Lean.Grind.Semiring.pow_succ,ih]; grind

theorem power_power (x : F) (m n : Nat) : (x^m)^n = x^(m*n) := by
  induction n with
  | zero => simp; grind
  | succ k ih => rw [Lean.Grind.Semiring.pow_succ, ih, Nat.mul_succ, Lean.Grind.Semiring.pow_add]

theorem square_half (m : Nat) (g s : F) :
    square (points m g s) = points m (g*g) (s*s) := by
  simp only [square, points, List.map_map]
  apply List.map_inj_left.mpr
  intro i _
  simp only [Function.comp_def, product_power]
  grind

theorem opposite {m : Nat} {g : F} (s : F) (cert : g^m = -1) :
    points (2*m) g s = Combined.domain (points m g s) := by
  rw [Nat.two_mul, points, List.range_add, List.map_append, List.map_map]
  unfold Combined.domain points
  rw [List.map_map]
  congr 1
  apply List.map_inj_left.mpr
  intro i _
  simp only [Function.comp_def, Lean.Grind.Semiring.pow_add, cert]
  grind

theorem squared_certificate {g : F} {m : Nat} (cert : g^(2*m) = -1) :
    (g*g)^m = -1 := by
  rw [product_power, ← Lean.Grind.Semiring.pow_add, ← Nat.two_mul, cert]

theorem fold_order {g : F} {m : Nat} (s : F) (cert : g^(2*m) = -1) :
    square (points (2*m) g s) = Combined.domain (points m (g*g) (s*s)) := by
  rw [square_half, opposite _ (squared_certificate cert)]

theorem cycle {m : Nat} {g : F} (cert : g^m = -1) : g^(2*m) = 1 := by
  rw [Nat.two_mul,Lean.Grind.Semiring.pow_add, cert]
  grind

theorem constant_power {g : F} {m : Nat} (s : F) (cert : g^m = -1)
    (x : F) (hx : x ∈ points (2*m) g s) : x^(2*m) = s^(2*m) := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  rw [product_power,power_power,Nat.mul_comm i, ← power_power g (2*m) i,cycle cert]
  have one : ∀ j : Nat, (1:F)^j = 1 := by
    intro j
    induction j with
    | zero => grind
    | succ i ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind
  rw [one]
  grind

theorem nonzero {g s : F} {m : Nat} (cert : g^m = -1)
    (odd : (2:F) ≠ 0) (shift : s ≠ 0) (x : F) (hx : x ∈ points (2*m) g s) :
    x ≠ 0 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  have gn : g ≠ 0 := by
    cases m with
    | zero => rw [Lean.Grind.Semiring.pow_zero] at cert; grind
    | succ n => rw [Lean.Grind.Semiring.pow_succ] at cert; grind
  have nz : g^i ≠ 0 := by
    induction i with
    | zero => grind
    | succ i ih => rw [Lean.Grind.Semiring.pow_succ]; grind
  grind

-- Recursive halving. If two powers agree, their squares have equal
-- indices in the child domain. The upper half has the opposite sign.
theorem distinct {k : Nat} {g s : F} (cert : g^(2^k) = -1)
    (odd : (2:F) ≠ 0) (shift : s ≠ 0) :
    (points (2*2^k) g s).Nodup := by
  induction k generalizing g s with
  | zero =>
    rw [opposite _ cert]
    simp [Combined.domain, points, Lean.Grind.Semiring.pow_zero]
    <;> grind
  | succ k ih =>
    rw [show 2^(k+1) = 2*2^k by rw [Nat.pow_succ,Nat.mul_comm]] at cert ⊢
    let xs := points (2*2^k) g s
    have sq : (square xs).Nodup := by
      rw [square_half]
      exact ih (squared_certificate cert) (by grind)
    have nz : ∀ x ∈ xs, x ≠ 0 := by
      intro x hx
      apply nonzero cert odd shift
      rw [opposite _ cert]
      exact List.mem_append_left _ hx
    have unique : xs.Nodup := (List.pairwise_map.mp sq).imp
      (by intro a b h eq; subst b; exact h rfl)
    have noNeg : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ -y := by
      have separated : ∀ x ∈ xs, ∀ y ∈ xs, x*x = y*y → x = y := by
        have h := List.pairwise_map.mp sq
        clear nz unique
        generalize xs = ys at h ⊢
        induction ys with
        | nil => simp
        | cons a ys ih =>
          obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
          intro x hx y hy eq
          rcases List.mem_cons.mp hx with rfl | left <;>
            rcases List.mem_cons.mp hy with rfl | right
          · rfl
          · exact False.elim (head y right eq)
          · exact False.elim (head x left eq.symm)
          · exact ih tail x left y right eq
      intro x hx y hy eq
      have same := separated x hx y hy (by grind)
      have := nz x hx
      grind
    rw [opposite _ cert]
    change (xs ++ xs.map (fun x => -x)).Pairwise (· ≠ ·)
    apply List.pairwise_append.mpr
    refine ⟨unique, List.pairwise_map.mpr (unique.imp ?_), ?_⟩
    · intro a b diff; grind
    · intro x hx y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact noNeg x hx z hz

open No.Extraction No.Proximity

theorem count_nonzero (odd : (2:F) ≠ 0) (k : Nat) :
    (Opening.count (2^k) : F) ≠ 0 := by
  have add (a b : Nat) : (Opening.count (a+b) : F) = Opening.count a + Opening.count b := by
    induction b with
    | zero => rw [Nat.add_zero, Opening.count.eq_1]; grind
    | succ b ih =>
      rw [Nat.add_succ, Opening.count.eq_2, ih, Opening.count.eq_2 b]
      grind
  induction k with
  | zero =>
    change (Opening.count 1 : F) ≠ 0
    rw [Opening.count,Opening.count]
    grind
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,add]
    grind

theorem trace_roots {g : F} {k : Nat} (odd : (2:F) ≠ 0)
    (cert : g^(2^k) = -1) : Roots (2*2^k) (points (2*2^k) g 1) := by
  refine ⟨length _ _ _,distinct cert odd (by grind),?_,?_⟩
  · intro x hx
    rw [constant_power _ cert x hx]
    have one : ∀ j : Nat, (1:F)^j = 1 := by
      intro j
      induction j with
      | zero => grind
      | succ j ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind
    exact one _
  · rw [Nat.mul_comm, ← Nat.pow_succ]
    exact count_nonzero odd _

theorem extension {g s : F} {k : Nat} (odd : (2:F) ≠ 0)
    (cert : g^(2^(k+2)) = -1) (shift : s ≠ 0)
    (disjoint : s^(2*2^(k+2)) ≠ 1) :
    Domain (2*2^k) (Combined.domain (points (2^(k+2)) g s)) := by
  rw [← opposite s cert]
  have pos := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  have size : 2*2^(k+2) = 4*(2*2^k) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  refine ⟨by omega, by rw [length,size], distinct cert odd shift, nonzero cert odd shift, ?_⟩
  intro x hx bad
  apply disjoint
  rw [← constant_power _ cert x hx, size, Nat.mul_comm 4, ← power_power, bad]
  grind

omit [Lean.Grind.Field F] in
theorem arity (t : Transcript F) : ∃ k : Nat, bound t + 1 = 2^k := by
  induction t with
  | constant => exact ⟨0,rfl⟩
  | step _ _ _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,by rw [bound, Nat.pow_succ, ← hk]; omega⟩

-- With a certified generator, the only remaining condition in Clean
-- is the exclusion of the exceptional folding challenges.
def avoids (g s : F) : Transcript F → Prop
  | .constant _ => True
  | .step v beta t =>
      ¬ Lucky (points (2*(bound t+1)) g s) v (bound t) ((2*(bound t+1))/6) beta ∧
      avoids (g*g) (s*s) t

theorem clean {t : Transcript F} {g s : F} (odd : (2:F) ≠ 0)
    (cert : g^(bound t + 1) = -1) (shift : s ≠ 0) (ok : avoids g s t) :
    Clean (points (bound t+1) g s) t ((bound t+1)/6) := by
  induction t generalizing g s with
  | constant => exact .last
  | step v beta t ih =>
    rw [bound, show 2*bound t+1+1 = 2*(bound t+1) by omega] at cert ⊢
    have next := squared_certificate cert
    have order := fold_order s cert
    apply Clean.step (ys := points (bound t+1) (g*g) (s*s))
    · intro x hx
      apply nonzero cert odd shift
      rw [opposite _ cert]
      exact List.mem_append_left _ hx
    · rw [square_half]
      obtain ⟨k,hk⟩ := arity t
      rw [hk] at next ⊢
      exact distinct next odd (by grind)
    · exact order
    · rw [length]
      exact room_at_half_rate rfl
    · exact ok.1
    · rw [show 2*(bound t+1)/6/2 = (bound t+1)/6 by omega]
      exact ih next (by grind) ok.2

/-- The implementation reduces the *original* query index modulo half
    the current layer size. It reads i and i+half in physical order. -/
def indexed (g s : F) (i : Nat) : Transcript F → Prop
  | .constant _ => True
  | .step v beta t =>
    let half := 2*(bound t+1)
    let j := i % half
    let left := s*g^j
    let right := s*g^(half+j)
    Fri.pair beta left (v left) (v right) = values t (left*left) ∧
      indexed (g*g) (s*s) i t

theorem paired_index {g s : F} {m : Nat} (cert : g^m = -1) (i : Nat) :
    s*g^(m+i) = -(s*g^i) := by
  rw [Lean.Grind.Semiring.pow_add, cert]
  grind

theorem indexed_iff {t : Transcript F} {g s : F} (cert : g^(bound t+1) = -1) (i : Nat) :
    indexed g s i t ↔ accepts t (s*g^(i % (bound t+1))) := by
  induction t generalizing g s with
  | constant => rfl
  | step v beta t ih =>
    let m := bound t+1
    have rate : bound (.step v beta t)+1 = 2*m := by unfold m; rw [bound]; omega
    rw [rate] at cert ⊢
    let j := i % (2*m)
    have jm : j < 2*m := Nat.mod_lt i (by unfold m; omega)
    have next := squared_certificate cert
    have rem : j % m = i % m := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
    have follow : accepts t ((s*s)*(g*g)^(i%m)) ↔ accepts t ((s*g^j)*(s*g^j)) := by
      have eq : (s*g^j)*(s*g^j) = (s*s)*(g*g)^j := by rw [product_power]; grind
      rw [eq, ← rem]
      by_cases small : j < m
      · rw [Nat.mod_eq_of_lt small]
      · have sub : j % m = j-m := by
          rw [Nat.mod_eq_sub_mod (by omega : m ≤ j), Nat.mod_eq_of_lt (by omega : j-m < m)]
        have sign : (s*s)*(g*g)^j = -((s*s)*(g*g)^(j-m)) := by
          have eq' := paired_index (s:=s*s) next (j-m)
          rwa [Nat.add_sub_of_le (by omega : m ≤ j)] at eq'
        rw [sub, sign, accepts_sign]
    rw [indexed, accepts]
    rw [paired_index cert, ih next]
    exact and_congr Iff.rfl follow

#print axioms indexed_iff
#print axioms trace_roots
#print axioms extension
#print axioms clean
#print axioms distinct
#print axioms fold_order
end No.Coset
