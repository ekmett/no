import Coset
import Fingerprint

/- Functional radix-two butterflies in natural evaluation order.
   Vector indexing is total. Only indices below the stated length matter. -/
namespace No.FFT
open Coset
variable {F : Type} [Lean.Grind.Field F]

def root (k : Nat) (g : F) :=
  match k with
  | 0 => g = 1
  | d+1 => g^(2^d) = -1

theorem down {k : Nat} {g : F} (cert : root (k+1) g) : root k (g*g) := by
  cases k with
  | zero =>
    change g^1 = -1 at cert
    change g*g = 1
    grind
  | succ k =>
    change g^(2^(k+1)) = -1 at cert
    rw [Nat.pow_succ,Nat.mul_comm] at cert
    exact squared_certificate cert

theorem add_horner (n : Nat) (v w : Nat → F) (z : F) :
    horner n (fun i => v i + w i) z = horner n v z + horner n w z := by
  induction n generalizing v w with
  | zero => simp [horner]; grind
  | succ n ih =>
    simp only [horner]
    rw [ih (fun i => v (i+1)) (fun i => w (i+1))]
    grind

-- The recursive strided reads correspond to the bit-reversal permutation.
-- In each output pair the second butterfly subtracts the same odd term.
def fft : Nat → F → (Nat → F) → Nat → F
  | 0, _, v, _ => v 0
  | k+1, g, v, i =>
    let j := i % (2^k)
    let e := fft k (g*g) (fun r => v (2*r)) j
    let o := fft k (g*g) (fun r => v (2*r+1)) j
    if i < 2^k then e + g^j * o else e - g^j * o

theorem forward {k : Nat} {g : F} (cert : root k g) (v : Nat → F)
    {i : Nat} (inside : i < 2^k) : fft k g v i = horner (2^k) v (g^i) := by
  induction k generalizing g v i with
  | zero => simp [fft, horner]; grind
  | succ k ih =>
    have half : g^(2^k) = -1 := cert
    have pos := Nat.pow_pos (n:=k) (by decide : 0 < 2)
    have j := Nat.mod_lt i pos
    have power : g^i = if i < 2^k then g^(i%2^k) else -(g^(i%2^k)) := by
      split
      · rename_i small
        rw [Nat.mod_eq_of_lt small]
      · rename_i large
        rw [Nat.pow_succ] at inside
        rw [Nat.mod_eq_sub_mod (by omega : 2^k ≤ i), Nat.mod_eq_of_lt (by omega : i-2^k < 2^k)]
        have eq := Lean.Grind.Semiring.pow_add g (2^k) (i-2^k)
        rw [Nat.add_sub_of_le (by omega), half] at eq
        grind
    rw [fft, ih (down cert) _ j, ih (down cert) _ j,
      show 2^(k+1) = 2*2^k by rw [Nat.pow_succ, Nat.mul_comm], adjacent]
    have sq : (g*g)^(i%2^k) = g^i*g^i := by
      rw [product_power, power]
      split <;> grind
    rw [sq]
    unfold pairs
    rw [add_horner _ (fun r => v (2*r)) (fun r => g^i * v (2*r+1)),
      ← scale_horner _ (fun r => v (2*r+1))]
    split <;> grind

def sum : Nat → (Nat → F) → F
  | 0, _ => 0
  | n+1, v => v 0 + sum n (fun i => v (i+1))

theorem sum_congr {n : Nat} {u v : Nat → F} (agree : ∀ i, i < n → u i = v i) :
    sum n u = sum n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,agree 0 (by omega)]
    exact congrArg (_ + ·) (ih (fun i hi => agree (i+1) (by omega)))

theorem sum_scale (n : Nat) (c : F) (v : Nat → F) :
    sum n (fun i => c*v i) = c*sum n v := by
  induction n generalizing v with
  | zero => simp [sum]; grind
  | succ n ih =>
    simp only [sum]
    rw [ih _]
    grind

theorem sum_add (n : Nat) (v w : Nat → F) :
    sum n (fun i => v i+w i) = sum n v + sum n w := by
  induction n generalizing v w with
  | zero => simp [sum]; grind
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i => v (i+1)) (fun i => w (i+1))]
    grind

theorem sum_zero (n : Nat) : sum n (fun _ => (0:F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih]; grind

theorem exchange (n m : Nat) (v : Nat → Nat → F) :
    sum n (fun i => sum m (v i)) = sum m (fun j => sum n (fun i => v i j)) := by
  induction n generalizing v with
  | zero => exact sum_zero m |>.symm
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i => v (i+1)), sum_add]

theorem evaluation (n : Nat) (v : Nat → F) (z : F) :
    horner n v z = sum n (fun i => v i*z^i) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [horner, sum, ih, ← sum_scale]
    have eq : (fun i => z*(v (i+1)*z^i)) = (fun i => v (i+1)*z^(i+1)) := by
      funext i
      rw [Lean.Grind.Semiring.pow_succ]
      grind
    rw [eq, Lean.Grind.Semiring.pow_zero]
    grind

private theorem one_pow (i : Nat) : (1:F)^i = 1 := by
  induction i with
  | zero => grind
  | succ i ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind

theorem root_cycle {k : Nat} {g : F} (cert : root k g) : g^(2^k) = 1 := by
  cases k with
  | zero => change g = 1 at cert; rw [cert,one_pow]
  | succ k =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact cycle cert

theorem root_inverse {k : Nat} {g h : F} (cert : root k g) (inv : g*h = 1) :
    root k h := by
  cases k with
  | zero =>
    change g = 1 at cert
    change h = 1
    grind
  | succ k =>
    change g^(2^k) = -1 at cert
    change h^(2^k) = -1
    have eq := product_power g h (2^k)
    rw [inv,one_pow,cert] at eq
    grind

theorem root_injective {k : Nat} {g : F} (cert : root k g) (odd : (2:F) ≠ 0)
    {i j : Nat} (hi : i < 2^k) (hj : j < 2^k) (eq : g^i = g^j) : i=j := by
  cases k with
  | zero => simp at hi hj; omega
  | succ k =>
    have sep := distinct (s:=1) (k:=k) cert odd (by grind)
    have inj : ∀ a ∈ List.range (2*2^k), ∀ b ∈ List.range (2*2^k),
        a < b → (1:F)*g^a ≠ 1*g^b := by
      have h : (List.range (2*2^k)).Pairwise
          (fun x y => (1:F)*g^x ≠ 1*g^y) := List.pairwise_map.mp sep
      clear sep
      suffices ordered : ∀ xs : List Nat, xs.Pairwise (· < ·) →
          xs.Pairwise (fun x y => (1:F)*g^x ≠ 1*g^y) →
          ∀ a ∈ xs, ∀ b ∈ xs, a < b → (1:F)*g^a ≠ 1*g^b from
        ordered _ List.pairwise_lt_range h
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.pairwise_cons, List.pairwise_cons]
        rintro ⟨lt,tail⟩ ⟨neq,rest⟩ a ha b hb less
        rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp hb with rfl | right
        · omega
        · exact neq b right
        · have := lt a left; omega
        · exact ih tail rest a left b right less
    rw [Nat.pow_succ, Nat.mul_comm] at hi hj
    have neq := inj i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
    have rev := inj j (List.mem_range.mpr hj) i (List.mem_range.mpr hi)
    grind

private theorem geometric (n : Nat) (x : F) :
    (1-x)*sum n (fun i => x^i) = 1-x^n := by
  induction n with
  | zero => simp [sum]; grind
  | succ n ih =>
    have eq : (fun i => x^(i+1)) = (fun i => x*x^i) := by
      funext i; rw [Lean.Grind.Semiring.pow_succ]; grind
    rw [sum, eq, sum_scale, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_succ x]
    grind

theorem orthogonal {k : Nat} {g h : F} (cert : root k g) (inv : g*h = 1)
    (odd : (2:F) ≠ 0) {i j : Nat} (hi : i < 2^k) (hj : j < 2^k) :
    sum (2^k) (fun a => (g^j*h^i)^a) = if j=i then Opening.count (2^k) else 0 := by
  have cancel : g^i*h^i = 1 := by rw [← product_power,inv,one_pow]
  split
  · rename_i eq
    rw [eq,cancel]
    simp only [one_pow]
    have ones : ∀ m : Nat, sum m (fun _ => (1:F)) = Opening.count m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [sum,Opening.count,ih]; grind
    exact ones _
  · rename_i neq
    have diff : g^j*h^i ≠ 1 := by
      intro same
      exact neq (root_injective cert odd hj hi (by grind))
    have order : (g^j*h^i)^(2^k) = 1 := by
      rw [product_power, power_power, power_power, Nat.mul_comm j, Nat.mul_comm i,
        ← power_power g (2^k) j, ← power_power h (2^k) i,
        root_cycle cert,root_cycle (root_inverse cert inv),one_pow,one_pow]
      grind
    have := geometric (2^k) (g^j*h^i)
    grind

private theorem spike (n i : Nat) (v : Nat → F) (c : F) :
    sum n (fun j => v j * (if j=i then c else 0)) =
      if i<n then v i*c else 0 := by
  induction n generalizing i v with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum]
    cases i with
    | zero =>
      simp only [Nat.succ_ne_zero, if_false, if_true, Nat.zero_lt_succ]
      have z : (fun j => v (j+1)*0) = fun _ => 0 := by funext j; grind
      rw [z, sum_zero]
      grind
    | succ i =>
      simp only [Nat.zero_ne_add_one, if_false, Nat.succ.injEq, Nat.succ_lt_succ_iff]
      rw [ih i (fun j => v (j+1))]
      grind

theorem inverse {k : Nat} {g h : F} (cert : root k g) (inv : g*h = 1)
    (odd : (2:F) ≠ 0) (v : Nat → F) {i : Nat} (hi : i < 2^k) :
    fft k h (fft k g v) i / Opening.count (2^k) = v i := by
  have expand : fft k h (fft k g v) i =
      sum (2^k) (fun a => sum (2^k) (fun j => v j * (g^j*h^i)^a)) := by
    rw [forward (root_inverse cert inv) _ hi, evaluation]
    apply sum_congr
    intro a ha
    rw [forward cert _ ha, evaluation, show ∀ z : F, z * (h^i)^a = (h^i)^a * z from
      fun z => by grind, ← sum_scale]
    apply sum_congr
    intro j _
    rw [product_power, power_power g a j, Nat.mul_comm a j, ← power_power g j a]
    grind
  rw [expand, exchange _ _ (fun a j => v j * (g^j*h^i)^a)]
  have pick : sum (2^k) (fun j => sum (2^k) (fun a => v j * (g^j*h^i)^a)) =
      sum (2^k) (fun j => v j * (if j=i then Opening.count (2^k) else 0)) := by
    apply sum_congr
    intro j hj
    rw [sum_scale, orthogonal cert inv odd hi hj]
  rw [pick, spike, if_pos hi]
  have := count_nonzero odd k
  grind

def coefficients (k : Nat) (h : F) (v : Nat → F) : Nat → F :=
  fun i => fft k h v i / Opening.count (2^k)

def polynomial (k : Nat) (h : F) (v : Nat → F) : F → F :=
  horner (2^k) (coefficients k h v)

theorem polynomial_degree (k : Nat) (h : F) (v : Nat → F) :
    Polynomial.Degree (2^k-1) (polynomial k h v) := by
  have d := Fingerprint.horner_degree (2^k-1) (coefficients k h v)
  have pos := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  rw [Nat.sub_add_cancel pos] at d
  exact d

theorem original {k : Nat} {g h : F} (cert : root k g) (inv : g*h = 1)
    (odd : (2:F) ≠ 0) (v : Nat → F) {i : Nat} (hi : i < 2^k) :
    polynomial k h v (g^i) = v i := by
  have eq := inverse (root_inverse cert inv) (by grind : h*g = 1) odd v hi
  rw [forward cert _ hi] at eq
  have scale : coefficients k h v = (fun j => (1/Opening.count (2^k)) * fft k h v j) := by
    funext j
    unfold coefficients
    grind
  rw [polynomial, scale, ← scale_horner]
  grind

def padded (k : Nat) (s : F) (coeff : Nat → F) (i : Nat) :=
  if i < 2^k then coeff i * s^i else 0

def extend (k : Nat) (h G s : F) (v : Nat → F) :=
  fft (k+2) G (padded k s (coefficients k h v))

/-- An inverse transform, coset twist, zero extension and forward
    transform evaluate exactly the interpolant at the shifted points. -/
theorem extended {k : Nat} (h G s : F) (v : Nat → F) (cert : root (k+2) G)
    {i : Nat} (inside : i < 2^(k+2)) :
    extend k h G s v i = polynomial k h v (s*G^i) := by
  have less : 2^k ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [extend, forward cert _ inside, Fingerprint.trim less (by
      intro j lo _
      exact if_neg (by omega : ¬j < 2^k)), polynomial, evaluation, evaluation]
  apply sum_congr
  intro j hj
  rw [padded, if_pos hj, product_power]
  grind

#print axioms polynomial_degree
#print axioms original
#print axioms extended
#print axioms orthogonal
#print axioms inverse
#print axioms forward
#print axioms evaluation
end No.FFT
