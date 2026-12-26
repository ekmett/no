import WireSumcheck

/- An integer table is fixed before the characteristic is selected.
   The bounds below are explicit premises about its representatives.
   No commitment or opening mechanism is assumed to enforce them. -/
namespace No.ByteCheck
open Polynomial PrimeField
variable {F : Type} [Lean.Grind.Field F] {q : Nat}

-- Multiply a public support bit into each root. Off the support
-- all factors reduce to x itself.
def factors (cast : Nat → F) (x s : F) : Nat → F
  | 0 => 1
  | n+1 => factors cast x s n * (x - cast n * s)

def constraint (cast : Nat → F) (x s : F) := factors cast x s 256

def selector (active : Bool) : F := if active then 1 else 0

theorem vanishes (cast : Nat → F) (x s : F) (n : Nat) :
    factors cast x s n = 0 ↔ ∃ j < n, x = cast j * s := by
  have zero (u v w : F) : u * (v - w) = 0 ↔ u = 0 ∨ v = w := by grind
  induction n with
  | zero =>
    have : (1 : F) ≠ 0 := by grind
    simp [factors,this]
  | succ n ih =>
    simp only [factors,zero,ih]
    constructor
    · rintro (⟨i,h,eq⟩|eq)
      · exact ⟨i,by omega,eq⟩
      · exact ⟨n,by omega,eq⟩
    · rintro ⟨i,h,eq⟩
      by_cases same : i = n
      · exact .inr (same ▸ eq)
      · exact .inl ⟨i,by omega,eq⟩

-- Both inputs move along the sumcheck path.
theorem factors_degree (cast : Nat → F) {v a : F → F} (dv : Degree 1 v) (da : Degree 1 a)
    (n : Nat) : Degree n (fun r => factors cast (v r) (a r) n) := by
  induction n with
  | zero => exact .constant _
  | succ n ih => exact ih.mul (dv.sub (da.scale (cast n)))

theorem degree (cast : Nat → F) {v a : F → F} (dv : Degree 1 v) (da : Degree 1 a) :
    Degree 256 (fun r => constraint cast (v r) (a r)) :=
  factors_degree cast dv da 256

def Legal (n : Nat) (active : Bool) (x : Nat) :=
  x < n ∧ (active = false → x = 0)

theorem roots (e : Air.Encoding F q) (n : Nat) (active : Bool) (x : F) :
    factors e.cast x (selector active) n = 0 ↔ ∃ j, Legal n active j ∧ x = e.cast j := by
  rw [vanishes]
  cases active
  · constructor
    · rintro ⟨i,h,eq⟩
      refine ⟨0,⟨by omega,fun _ => rfl⟩,?_⟩
      rw [eq,WireOpening.zero_cast e]
      simp only [selector]; grind
    · rintro ⟨j,⟨h,zero⟩,rfl⟩
      refine ⟨j,h,?_⟩
      rw [zero rfl,WireOpening.zero_cast e]
      grind
  · simp [Legal,selector]
    grind

theorem natural (e : Air.Encoding F q) {n : Nat} (large : n ≤ q) (active : Bool)
    {x : Nat} (small : x < q) :
    factors e.cast (e.cast x) (selector active) n = 0 ↔ Legal n active x := by
  rw [roots]
  constructor
  · rintro ⟨j,ok,eq⟩
    rw [e.eq,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ok.1 large)] at eq
    exact eq.symm ▸ ok
  · exact fun ok => ⟨x,ok,rfl⟩

def signed (cast : Nat → F) (x : Int) : F :=
  if x < 0 then -cast x.natAbs else cast x.toNat

-- The sum of the magnitudes rules out wraparound, including when
-- the representative is negative.
theorem signed_eq (e : Air.Encoding F q) {x : Int} {j : Nat}
    (small : x.natAbs + j < q) :
    signed e.cast x = e.cast j ↔ x = (j : Int) := by
  rw [signed]
  split
  · constructor
    · intro eq
      have zero : e.cast (x.natAbs + j) = e.cast 0 := by
        rw [e.add,WireOpening.zero_cast e]; grind
      rw [e.eq,Nat.mod_eq_of_lt small,Nat.zero_mod] at zero
      omega
    · intro h; omega
  · rw [e.eq,Nat.mod_eq_of_lt (by omega : x.toNat < q),Nat.mod_eq_of_lt (by omega)]
    omega

theorem integer (e : Air.Encoding F q) {n : Nat} (large : n ≤ q) (active : Bool)
    {x : Int} (small : x.natAbs + (n-1) < q) :
    factors e.cast (signed e.cast x) (selector active) n = 0 ↔
      0 ≤ x ∧ Legal n active x.toNat := by
  constructor
  · rw [roots]
    rintro ⟨j,ok,eq⟩
    have := ok.1
    rw [signed_eq e (by omega)] at eq
    subst x
    exact ⟨by omega,by simpa using ok⟩
  · rintro ⟨pos,ok⟩
    rw [signed,if_neg (by omega),natural e large active (by omega)]
    exact ok

theorem lower (sel : NativeProjection.Selection) : 2^253 < sel.field.q :=
  (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).1

theorem native (sel : NativeProjection.Selection) (active : Bool) {x : Nat}
    (bound : x ≤ 2^253) :
    constraint (encoding sel.field).cast ((encoding sel.field).cast x) (selector active) = 0 ↔
      Legal 256 active x := by
  have := lower sel
  exact natural _ (by omega) active (by omega)

theorem native_signed (sel : NativeProjection.Selection) (active : Bool) {x : Int}
    (bound : x.natAbs + 255 ≤ 2^253) :
    constraint (encoding sel.field).cast (signed (encoding sel.field).cast x) (selector active) = 0 ↔
      0 ≤ x ∧ Legal 256 active x.toNat := by
  have := lower sel
  exact integer _ (by omega) active (by omega)

-- Evaluate the same polynomial at the alphabet boundaries and in
-- a padding slot. These examples use exact rational arithmetic.
#guard Id.run do
  let f := fun n x s => factors (fun i => (i : Rat)) x s n
  return [2,16,256].all fun n =>
    f n 0 1 == 0 && f n (n-1) 1 == 0 && f n n 1 != 0 &&
    f n (-1) 1 != 0 && f n 0 0 == 0 && f n 1 0 != 0

#print axioms factors_degree
#print axioms degree
#print axioms natural
#print axioms signed_eq
#print axioms integer
#print axioms native
#print axioms native_signed
end No.ByteCheck
