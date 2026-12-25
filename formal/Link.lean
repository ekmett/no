import Std

/-!
The column identity in proof/src/field/link.rs. Indices are physical row numbers.
The function v may be arbitrary beyond the first 2^depth rows.
This statement assumes field laws. It does not model a commitment scheme.
-/

namespace No

variable {F : Type} [Lean.Grind.Field F]

def horner : Nat → (Nat → F) → F → F
  | 0, _, _ => 0
  | n+1, v, z => v 0 + z * horner n (fun i => v (i+1)) z

def pairs (v : Nat → F) (z : F) : Nat → F :=
  fun i => v (2*i) + z * v (2*i+1)

theorem adjacent (n : Nat) (v : Nat → F) (z : F) :
    horner (2*n) v z = horner n (pairs v z) (z*z) := by
  induction n generalizing v with
  | zero => simp [horner]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, horner, horner, ih, horner]
    have shift : pairs (fun i => v (i+1+1)) z = fun i => pairs v z (i+1) := by
      funext i
      simp [pairs, Nat.mul_succ, Nat.add_assoc]
    rw [shift]
    have first : pairs v z 0 = v 0 + z * v 1 := rfl
    rw [first]
    grind

theorem scale_horner (n : Nat) (v : Nat → F) (z c : F) :
    c * horner n v z = horner n (fun i => c * v i) z := by
  induction n generalizing v with
  | zero => simp [horner]; grind
  | succ n ih =>
    rw [horner, horner, ← ih (fun i => v (i+1))]
    grind

def interpolate (v : Nat → F) (r : F) : Nat → F :=
  fun i => v (2*i) + r * (v (2*i+1) - v (2*i))

def mle : Nat → (Nat → F) → F → F
  | 0, v, _ => v 0
  | n+1, v, z => mle n (interpolate v (z / (1+z))) (z*z)

def scale : Nat → F → F
  | 0, _ => 1
  | n+1, z => (1+z) * scale n (z*z)

def domainPower : Nat → F → F
  | 0, z => z
  | n+1, z => domainPower n (z*z)

theorem domain_one (n : Nat) : domainPower n (1:F) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [domainPower,show (1:F)*1=1 by grind,ih]

theorem column_link (depth : Nat) (v : Nat → F) (z : F)
    (outside : domainPower depth z ≠ 1) :
    scale depth z * mle depth v z = horner (2^depth) v z := by
  induction depth generalizing v z with
  | zero =>
    simp [scale,mle,horner]
    grind
  | succ n ih =>
    rw [domainPower] at outside
    have nz : 1+z ≠ 0 := by
      intro bad
      apply outside
      rw [show z*z=1 by grind, domain_one]
    have collapse : (fun i => (1+z) * interpolate v (z / (1+z)) i) = pairs v z := by
      funext i
      unfold interpolate pairs
      have coeff : (1+z)*(z/(1+z))=z := by grind
      grind
    rw [scale,mle,show 2^(n+1)=2*2^n by rw [Nat.pow_succ, Nat.mul_comm],adjacent]
    rw [← collapse, ← scale_horner, ← ih _ _ outside]
    grind

#print axioms column_link
end No
