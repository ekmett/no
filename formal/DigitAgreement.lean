import Std

/- Exact integer arithmetic for a fixed ordered linear request. Public
   coefficients are split into low digits first. The partial sums are
   ordinary naturals, with no reduction at the digit radix. -/
namespace No.DigitAgreement

abbrev B : Nat := 2^32

def digit (base v j : Nat) := v / base^j % base

def pack (base : Nat) (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => pack base s m + s m * base^m

theorem digit_lt {base : Nat} (pos : 0 < base) (v j : Nat) :
    digit base v j < base := Nat.mod_lt _ pos

theorem pack_mod (base v m : Nat) : pack base (digit base v) m = v % base^m := by
  induction m with
  | zero => simp [pack,Nat.mod_one]
  | succ m ih =>
    rw [pack,ih,Nat.pow_succ,Nat.mod_mul,digit,Nat.mul_comm _ (base^m)]

theorem pack_digit (base : Nat) {v m : Nat} (lt : v < base^m) :
    pack base (digit base v) m = v := (pack_mod ..).trans (Nat.mod_eq_of_lt lt)

variable {base m : Nat} {s t : Nat → Nat}

theorem pack_lt (hs : ∀ i < m, s i < base) : pack base s m < base^m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    have lt := ih (fun i hi => hs i (by omega))
    have le := Nat.mul_le_mul_right (base^m) (show s m + 1 ≤ base from hs m (by omega))
    rw [Nat.succ_mul] at le
    rw [pack,Nat.pow_succ,Nat.mul_comm (base^m)]
    omega

theorem pack_injective (hs : ∀ i < m, s i < base) (ht : ∀ i < m, t i < base)
    (eq : pack base s m = pack base t m) : ∀ i < m, s i = t i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have left := fun i (h : i < m) => hs i (by omega)
    have right := fun i (h : i < m) => ht i (by omega)
    have pos : 0 < base^m := Nat.lt_of_le_of_lt (Nat.zero_le _) (pack_lt left)
    rw [pack,pack] at eq
    have high := congrArg (· / base^m) eq
    simp only [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt (pack_lt left),
      Nat.div_eq_of_lt (pack_lt right),Nat.zero_add] at high
    rw [high] at eq
    intro i hi
    by_cases same : i = m
    · exact same.symm ▸ high
    · exact ih left right (Nat.add_right_cancel eq) i (by omega)

-- Nat.fold evaluates in forward order with a single running sum.
def total (x c : Nat → Nat) (n : Nat) :=
  n.fold (fun i _ acc => acc + x i * c i) 0

def mass (x : Nat → Nat) (n : Nat) := total x (fun _ => 1) n
def partialSum (base : Nat) (x c : Nat → Nat) (n j : Nat) :=
  total x (fun i => digit base (c i) j) n

theorem total_succ (x c : Nat → Nat) (n : Nat) :
    total x c (n+1) = total x c n + x n * c n := by rw [total,Nat.fold_succ]; rfl

theorem mass_succ (x : Nat → Nat) (n : Nat) :
    mass x (n+1) = mass x n + x n := by rw [mass,total_succ,Nat.mul_one]; rfl

theorem partial_succ (base : Nat) (x c : Nat → Nat) (n j : Nat) :
    partialSum base x c (n+1) j = partialSum base x c n j + x n * digit base (c n) j :=
  total_succ ..

variable {x c : Nat → Nat} {q y n : Nat}

theorem total_le {cap : Nat} (bound : ∀ i < n, c i ≤ cap) :
    total x c n ≤ mass x n * cap := by
  induction n with
  | zero => simp [mass,total]
  | succ n ih =>
    rw [total_succ,mass_succ,Nat.add_mul]
    exact Nat.add_le_add (ih fun i hi => bound i (by omega))
      (Nat.mul_le_mul_left _ (bound n (by omega)))

theorem mass_le {limit : Nat} (bound : ∀ i < n, x i ≤ limit) : mass x n ≤ limit*n := by
  induction n with
  | zero => simp [mass,total]
  | succ n ih =>
    rw [mass_succ,Nat.mul_succ]
    exact Nat.add_le_add (ih fun i hi => bound i (by omega)) (bound n (by omega))

theorem partial_le (x c : Nat → Nat) (n j : Nat) (pos : 0 < base) :
    partialSum base x c n j ≤ mass x n * (base-1) :=
  total_le fun i _ => Nat.le_pred_of_lt (digit_lt pos (c i) j)

theorem partial_bound (x c : Nat → Nat) (n j : Nat) (small : mass x n < 2^28) :
    partialSum B x c n j ≤ 2^28*(B-1) :=
  Nat.le_trans (partial_le x c n j (by decide)) (Nat.mul_le_mul_right _ (Nat.le_of_lt small))

theorem partial_lt (x c : Nat → Nat) (n j : Nat) (small : mass x n < 2^28) :
    partialSum B x c n j < 2^60 :=
  Nat.lt_of_le_of_lt (partial_bound x c n j small) (by decide)

theorem packed (base m : Nat) (fits : ∀ i < n, c i < base^m) :
    pack base (partialSum base x c n) m = total x c n := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pack,ih (by simp)]
      simp [total,partialSum]
  | succ n ih =>
    have step (j : Nat) : pack base (partialSum base x c (n+1)) j =
        pack base (partialSum base x c n) j + x n * pack base (digit base (c n)) j := by
      induction j with
      | zero => simp [pack]
      | succ j step =>
        rw [pack,pack,pack,step,partial_succ]
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
        omega
    rw [step,pack_digit base (fits n (by omega)),ih (fun i hi => fits i (by omega)),total_succ]

theorem quotient_lt {cap : Nat} (pos : 0 < q) (coeff : ∀ i < n, c i < q)
    (small : mass x n < cap) : total x c n / q < cap := by
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  exact Nat.lt_of_le_of_lt (total_le fun i hi => Nat.le_of_lt (coeff i hi))
    (Nat.mul_lt_mul_of_pos_right small pos)

theorem agreement_for {cap : Nat} (pos : 0 < q) (size : q ≤ base^m) (canonical : y < q)
    (coeff : ∀ i < n, c i < q) (small : mass x n < cap) :
    total x c n % q = y ↔
      ∃ k < cap, pack base (partialSum base x c n) m = y + k*q := by
  rw [packed base m (fun i hi => Nat.lt_of_lt_of_le (coeff i hi) size)]
  constructor
  · intro eq
    refine ⟨_,quotient_lt pos coeff small,?_⟩
    rw [← eq,Nat.mul_comm _ q,Nat.mod_add_div]
  · rintro ⟨k,_,eq⟩
    rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt canonical]

-- Eight 32-bit digits suffice for the selected characteristic. All
-- partial sums are below 2^60, and the quotient is below 2^28.
theorem agreement (pos : 0 < q) (size : q < 2^254) (canonical : y < q)
    (coeff : ∀ i < n, c i < q) (small : mass x n < 2^28) :
    total x c n % q = y ↔
      ∃ k < 2^28, pack B (partialSum B x c n) 8 = y + k*q :=
  agreement_for pos (Nat.le_trans (Nat.le_of_lt size) (by decide)) canonical coeff small

-- Both the low and high digits can be present. A partial sum is
-- deliberately allowed to exceed the radix.
#guard
  let c := fun i => if i = 0 then B^7+1 else B-1
  let x := fun i => if i = 0 then 2 else 3
  let s := partialSum B x c 2
  s 0 == 3*B-1 && s 1 == 0 && s 7 == 2 &&
    pack B s 8 == total x c 2 && pack B (partialSum B x c 0) 8 == 0

-- Exercise a nonzero quotient near the largest allowed coefficient.
#guard
  let q := 2^254 - 1
  let x := fun _ : Nat => 255
  let c := fun _ : Nat => q-1
  total x c 1 % q == q-255 && total x c 1 / q == 254 &&
    pack B (partialSum B x c 1) 8 == (q-255) + 254*q

#print axioms pack_digit
#print axioms pack_injective
#print axioms partial_bound
#print axioms packed
#print axioms quotient_lt
#print axioms agreement
end No.DigitAgreement
