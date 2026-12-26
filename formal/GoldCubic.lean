import GoldCubicRoot

/- Cubic arithmetic in coefficient order 1,t,t², with t³ = t+1.
   All coefficients are values in the certified Goldilocks field. -/
namespace No.GoldCubic
open Goldilocks (F p modulus)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

def embed (a : F) : E := ⟨a,0,0⟩

private def add (x y : E) : E := ⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2⟩
private def neg (x : E) : E := ⟨-x.c0,-x.c1,-x.c2⟩

private def pow (x : E) : Nat → E
  | 0 => embed 1
  | n+1 => mul (pow x n) x

section
private local instance ring : Lean.Grind.CommRing E where
  add := add
  mul := mul
  neg := neg
  sub := fun x y => add x (neg y)
  natCast := ⟨fun n => embed (n : F)⟩
  intCast := ⟨fun i => embed (i : F)⟩
  ofNat := fun n => ⟨embed (n : F)⟩
  nsmul := ⟨fun n x => mul (embed (n : F)) x⟩
  zsmul := ⟨fun i x => mul (embed (i : F)) x⟩
  npow := ⟨pow⟩
  add_zero x := by change add x (embed 0) = x; cases x; simp only [add,embed,E.mk.injEq]; grind
  add_comm x y := by change add x y = add y x; simp only [add,E.mk.injEq]; grind
  add_assoc x y z := by
    change add (add x y) z = add x (add y z)
    simp only [add,E.mk.injEq]; grind
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    simp only [mul,E.mk.injEq]; grind
  mul_one x := by change mul x (embed 1) = x; cases x; simp only [mul,embed,E.mk.injEq]; grind
  left_distrib x y z := by
    change mul x (add y z) = add (mul x y) (mul x z)
    simp only [mul,add,E.mk.injEq]; grind
  zero_mul x := by change mul (embed 0) x = embed 0; simp only [mul,embed,E.mk.injEq]; grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change embed ((n+1 : Nat) : F) = add (embed (n : F)) (embed 1)
    simp only [add,embed,E.mk.injEq]; grind
  neg_add_cancel x := by
    change add (neg x) x = embed 0
    simp only [add,neg,embed,E.mk.injEq]; grind
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i x := by
    change mul (embed ((-i : Int) : F)) x = neg (mul (embed (i : F)) x)
    simp only [mul,neg,embed,E.mk.injEq]; grind
  intCast_neg i := by
    change embed ((-i : Int) : F) = neg (embed (i : F))
    simp only [neg,embed,E.mk.injEq]; grind
  mul_comm x y := by change mul x y = mul y x; simp only [mul,E.mk.injEq]; grind
  one_mul x := by change mul (embed 1) x = x; cases x; simp only [mul,embed,E.mk.injEq]; grind
  right_distrib x y z := by
    change mul (add x y) z = add (mul x z) (mul y z)
    simp only [mul,add,E.mk.injEq]; grind
  mul_zero x := by change mul x (embed 0) = embed 0; simp only [mul,embed,E.mk.injEq]; grind

theorem embed_mul (a b : F) : embed a * embed b = embed (a*b) := by
  change mul _ _ = _
  simp only [mul,embed,E.mk.injEq]
  grind

-- A homogeneous form of the no-root certificate. A vanishing
-- relation with nonzero denominator would give a base field root.
private theorem homogeneous (a b : F) (eq : a*a*a = a*b*b + b*b*b) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · grind
  · exfalso
    apply no_root (a*b⁻¹)
    have := Lean.Grind.Field.mul_inv_cancel hb
    have h := congrArg (· * (b⁻¹*b⁻¹*b⁻¹)) eq
    grind

-- Multiplication by b−ct reduces a+bt+ct² to a linear polynomial.
private theorem reduced (a b c : F) (live : ¬(b = 0 ∧ c = 0)) :
    ¬(a*b-c*c = 0 ∧ b*b-a*c-c*c = 0) := by
  rintro ⟨h,k⟩
  apply live
  apply homogeneous
  grind

private def norm (a b : F) := a*a*a-a*b*b+b*b*b

private def linearInv (a b : F) : E :=
  (⟨a*a-b*b,-a*b,b*b⟩ : E) * embed (norm a b)⁻¹

private theorem linear_cancel (a b : F) (live : ¬(a = 0 ∧ b = 0)) :
    (⟨a,b,0⟩ : E) * linearInv a b = 1 := by
  have nz : norm a b ≠ 0 := by
    intro zero
    unfold norm at zero
    have := homogeneous (-a) b (by grind)
    grind
  have step : (⟨a,b,0⟩ : E) * ⟨a*a-b*b,-a*b,b*b⟩ = embed (norm a b) := by
    change mul _ _ = _
    simp only [mul,embed,norm,E.mk.injEq]; grind
  rw [linearInv,← Lean.Grind.Semiring.mul_assoc,step,embed_mul,
    Lean.Grind.Field.mul_inv_cancel nz]
  rfl

private def inv (x : E) : E :=
  let a := x.c0
  let b := x.c1
  let c := x.c2
  if b = 0 ∧ c = 0 then embed a⁻¹
  else (⟨b,-c,0⟩ : E) * linearInv (a*b-c*c) (b*b-a*c-c*c)

private theorem cancel {x : E} (nx : x ≠ 0) : x * inv x = 1 := by
  obtain ⟨a,b,c⟩ := x
  unfold inv
  dsimp only
  split
  · rename_i live
    obtain ⟨rfl,rfl⟩ := live
    have nz : a ≠ 0 := fun eq => nx (by subst a; rfl)
    change embed a * embed a⁻¹ = _
    rw [embed_mul,Lean.Grind.Field.mul_inv_cancel nz]
    rfl
  · rename_i live
    have step : (⟨a,b,c⟩ : E) * ⟨b,-c,0⟩ = ⟨a*b-c*c,b*b-a*c-c*c,0⟩ := by
      change mul _ _ = _
      simp only [mul,E.mk.injEq]; grind
    rw [← Lean.Grind.Semiring.mul_assoc,step]
    exact linear_cancel _ _ (reduced a b c live)

private theorem zero_ne_one : (0 : E) ≠ 1 := by
  intro h
  exact Lean.Grind.Field.zero_ne_one (α := F) (congrArg E.c0 h)

private theorem inv_zero : inv 0 = 0 := by
  change inv (embed 0) = embed 0
  simp [inv,embed,Lean.Grind.Field.inv_zero]

private theorem inv_one : inv 1 = 1 := by
  change inv (embed 1) = embed 1
  simp [inv,embed,Lean.Grind.Field.inv_one]

private theorem inv_inv (x : E) : inv (inv x) = x := by
  by_cases eq : x = 0
  · rw [eq,inv_zero,inv_zero]
  have hit := cancel eq
  have nz : inv x ≠ 0 := by
    intro bad
    rw [bad,Lean.Grind.Semiring.mul_zero] at hit
    exact zero_ne_one hit
  have solved := cancel nz
  grind

-- Use binary powering for field operations. The ring above gives
-- a direct specification by successive multiplication.
private def power (x : E) (n : Nat) : E :=
  if n = 0 then 1 else
    let y := power x (n/2)
    if n%2 = 0 then y*y else y*y*x
termination_by n
decreasing_by omega

private theorem power_eq (x : E) (n : Nat) : power x n = x^n := by
  rw [power]
  split
  · subst n; exact (Lean.Grind.Semiring.pow_zero x).symm
  · simp only [power_eq x (n/2),← Lean.Grind.Semiring.pow_add]
    split
    · congr 1; omega
    · rw [← Lean.Grind.Semiring.pow_succ]; congr 1; omega
termination_by n
decreasing_by all_goals omega

private def zpower (x : E) : Int → E
  | .ofNat n => power x n
  | .negSucc n => inv (power x (n+1))

instance field : Lean.Grind.Field E where
  toCommRing := { ring with
    npow := ⟨power⟩
    pow_zero := fun x => (power_eq x 0).trans (Lean.Grind.Semiring.pow_zero x)
    pow_succ := fun x n => by
      change power x (n+1) = power x n * x
      rw [power_eq,power_eq,Lean.Grind.Semiring.pow_succ] }
  inv := inv
  div := fun x y => x * inv y
  zpow := ⟨zpower⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := cancel
  zpow_zero x := (power_eq x 0).trans (Lean.Grind.Semiring.pow_zero x)
  zpow_succ x n := by
    change power x (n+1) = power x n * x
    rw [power_eq,power_eq,Lean.Grind.Semiring.pow_succ]
  zpow_neg x n := by
    match n with
    | .ofNat 0 =>
      change power x 0 = inv (power x 0)
      rw [power_eq,Lean.Grind.Semiring.pow_zero,inv_one]
    | .ofNat (_+1) => rfl
    | .negSucc _ => exact (inv_inv _).symm
end

theorem embed_add (a b : F) : embed a + embed b = embed (a+b) := by
  change add _ _ = _
  simp only [add,embed,E.mk.injEq]; grind

theorem embed_inj {a b : F} : embed a = embed b ↔ a = b :=
  ⟨fun eq => congrArg E.c0 eq,congrArg embed⟩

def encoding : Air.Encoding E p where
  cast n := embed (Goldilocks.encoding.cast n)
  eq a b := embed_inj.trans (Goldilocks.encoding.eq a b)
  add a b := by rw [Goldilocks.encoding.add,embed_add]
  mul a b := by rw [Goldilocks.encoding.mul,embed_mul]

theorem odd : (2 : E) ≠ 0 := fun eq => Goldilocks.odd (congrArg E.c0 eq)

theorem embed_pow (x : F) (n : Nat) : embed (x^n) = (embed x)^n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.pow_zero]; rfl
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ,← embed_mul,ih]

theorem radix_ok {j : Nat} (le : j ≤ 31) :
    FFT.root (j+1) (embed (Goldilocks.radix j)) := by
  have base : Goldilocks.radix j ^ (2^j : Nat) = -1 := Goldilocks.radix_ok le
  change embed (Goldilocks.radix j) ^ (2^j : Nat) = -1
  rw [← embed_pow,base]
  change embed (-1) = neg (embed 1)
  simp only [neg,embed,E.mk.injEq]; grind

theorem relation : t*t*t = t+1 := by
  change mul (mul t t) t = add t (embed 1)
  simp only [mul,add,t,embed,E.mk.injEq]; grind

def val (x : E) : Nat × Nat × Nat :=
  (PrimeField.val modulus x.c0,PrimeField.val modulus x.c1,PrimeField.val modulus x.c2)

def ofTriple (v : Nat × Nat × Nat) : E :=
  ⟨Goldilocks.encoding.cast v.1,Goldilocks.encoding.cast v.2.1,Goldilocks.encoding.cast v.2.2⟩

theorem of_val (x : E) : ofTriple (val x) = x := by
  simp only [ofTriple,val,Goldilocks.encoding,PrimeField.cast_val]

theorem val_injective {x y : E} (eq : val x = val y) : x = y := by
  rw [← of_val x,← of_val y,eq]

theorem val_lt (x : E) :
    (val x).1 < p ∧ (val x).2.1 < p ∧ (val x).2.2 < p :=
  ⟨PrimeField.val_lt ..,PrimeField.val_lt ..,PrimeField.val_lt ..⟩

theorem val_ofTriple {a b c : Nat} (ha : a < p) (hb : b < p) (hc : c < p) :
    val (ofTriple (a,b,c)) = (a,b,c) := by
  change (a%p,b%p,c%p) = _
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc]

theorem mul_base (x : E) (a : F) :
    x * embed a = ⟨x.c0*a,x.c1*a,x.c2*a⟩ := by
  change mul _ _ = _
  simp only [mul,embed,E.mk.injEq]; grind

-- The six-product expression in winter-math 0.13.1, f64
-- ExtensibleField<3>::mul, interpreted over canonical residues.
def six (x y : E) : E :=
  let u := x.c0*y.c0
  let v := x.c1*y.c1
  let w := x.c2*y.c2
  let l := (x.c0+x.c1)*(y.c0+y.c1)
  let m := (x.c0+x.c2)*(y.c0+y.c2)
  let n := (x.c1+x.c2)*(y.c1+y.c2)
  ⟨n+(u-v)-w,l+n-(v+v)-u,m-(u-v)⟩

theorem six_eq (x y : E) : six x y = x*y := by
  change _ = mul x y
  simp only [six,mul,E.mk.injEq]; grind

theorem square (x : E) :
    x*x = ⟨x.c0*x.c0+2*(x.c1*x.c2),2*(x.c0*x.c1+x.c1*x.c2)+x.c2*x.c2,
      2*(x.c0*x.c2)+x.c1*x.c1+x.c2*x.c2⟩ := by
  change mul x x = _
  simp only [mul,E.mk.injEq]; grind

-- Compare the two nonconstant columns of the Frobenius matrix
-- with direct binary powering, including their coefficient order.
#guard val (t^p) ==
  (10615703402128488253,10050274602728160328,11746561000929144102)
#guard val ((t*t)^p) ==
  (6700183068485440220,14531223735771536287,8396469466686423992)
#guard
  let x := ofTriple (p-1,p-2,p-3)
  x*x⁻¹ == 1 && t*t⁻¹ == 1 && (0:E)⁻¹ == 0 && t*t*t == t+1

#print axioms field
#print axioms encoding
#print axioms radix_ok
#print axioms relation
#print axioms val_injective
#print axioms six_eq
#print axioms square
end No.GoldCubic
