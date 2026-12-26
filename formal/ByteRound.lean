import ByteCheck

/- Honest low-address-first folds. The byte, public support and public
   weights are each interpolated before evaluating the constraint. -/
namespace No.ByteRound
open WireSumcheck Wiring Polynomial
variable {F : Type} [Lean.Grind.Field F]

def residual (cast : Nat → F) (v a : Vector F) : Vector F :=
  fun i => ByteCheck.constraint cast (v i) (a i)

def round (cast : Nat → F) (v a w : Vector F) (d : Nat) (x : F) :=
  dot (residual cast (No.interpolate v x) (No.interpolate a x)) (No.interpolate w x) (2^d)

abbrev weighted (gate : F → F → F) (v a w : Vector F) (d : Nat) (x : F) :=
  dot (fun i => gate (No.interpolate v x i) (No.interpolate a x i)) (No.interpolate w x) (2^d)

structure Rule (F : Type) [Lean.Grind.Field F] (D : Nat) where
  gate : F → F → F
  two : 2 ≤ D
  degree : ∀ v a w : Vector F, ∀ d : Nat, Degree D (weighted gate v a w d)
  endpoints : ∀ v a w : Vector F, ∀ d : Nat,
    weighted gate v a w d 0 + weighted gate v a w d 1 =
      dot (fun i => gate (v i) (a i)) w (2^(d+1))

private theorem weighted_degree {D : Nat} (gate : F → F → F)
    (deg : ∀ u s : F → F, Degree 1 u → Degree 1 s → Degree D (fun x => gate (u x) (s x)))
    (v a w : Vector F) (d : Nat) : Degree (1+D) (weighted gate v a w d) := by
  have one (u : Vector F) (i : Nat) : Degree 1 (fun x => No.interpolate u x i) :=
    .step _ (.constant _)
  have all (n : Nat) : Degree (1+D) (fun x =>
      dot (fun i => gate (No.interpolate v x i) (No.interpolate a x i))
        (No.interpolate w x) n) := by
    induction n with
    | zero => exact const (1+D) _
    | succ n ih => exact ih.add ((one w n).mul (deg _ _ (one v n) (one a n)))
  exact all _

private theorem weighted_endpoints (gate : F → F → F) (v a w : Vector F) (d : Nat) :
    weighted gate v a w d 0 + weighted gate v a w d 1 =
      dot (fun i => gate (v i) (a i)) w (2^(d+1)) := by
  have lo (u : Vector F) (i : Nat) : No.interpolate u 0 i = u (2*i) := by
    unfold No.interpolate; grind
  have hi (u : Vector F) (i : Nat) : No.interpolate u 1 i = u (2*i+1) := by
    unfold No.interpolate; grind
  have eq (n : Nat) :
      dot (fun i => gate (No.interpolate v 0 i) (No.interpolate a 0 i)) (No.interpolate w 0) n +
      dot (fun i => gate (No.interpolate v 1 i) (No.interpolate a 1 i)) (No.interpolate w 1) n =
      dot (fun i => gate (v i) (a i)) w (2*n) := by
    induction n with
    | zero => simp only [dot]; grind
    | succ n ih =>
      rw [Nat.mul_succ,dot,dot,dot,dot,← ih]
      simp only [lo,hi]
      grind
  rw [Nat.pow_succ']
  exact eq _

def fullRule (cast : Nat → F) : Rule F 257 where
  gate := ByteCheck.constraint cast
  two := by decide
  degree := weighted_degree (D:=256) _ fun _ _ => ByteCheck.degree cast
  endpoints := weighted_endpoints _

-- Use only for a suffix on which *no* byte or zero claim is needed.
-- The public selector now costs one additional degree.
def prefixFor (n : Nat) (cast : Nat → F) : Rule F (1+(1+n)) where
  gate := fun x s => s * ByteCheck.factors cast x 1 n
  two := by omega
  degree := weighted_degree (D:=1+n) _ fun _ _ dv da =>
    da.mul (ByteCheck.factors_degree cast dv (const 1 1) n)
  endpoints := weighted_endpoints _

theorem prefixFor_gate (n : Nat) (cast : Nat → F) (x s : F) :
    (prefixFor n cast).gate x s = s * ByteCheck.factors cast x 1 n := rfl

def prefixGate (cast : Nat → F) (x s : F) := s * ByteCheck.constraint cast x 1

def prefixRule (cast : Nat → F) : Rule F 258 := prefixFor 256 cast

theorem degree (cast : Nat → F) (v a w : Vector F) (d : Nat) :
    Degree 257 (round cast v a w d) := (fullRule cast).degree v a w d

theorem endpoints (cast : Nat → F) (v a w : Vector F) (d : Nat) :
    round cast v a w d 0 + round cast v a w d 1 =
      dot (residual cast v a) w (2^(d+1)) := (fullRule cast).endpoints v a w d

-- Equality polynomial at each Boolean address, low bit first.
def eqWeights : List F → Vector F
  | [] => fun _ => 1
  | x::xs => fun i => (if i%2 = 0 then 1-x else x) * eqWeights xs (i/2)

theorem evaluate (v : Vector F) (r : List F) :
    dot v (eqWeights r) (2^r.length) = WireSumcheck.evaluate v r := by
  induction r generalizing v with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,dot,eqWeights,WireSumcheck.evaluate,List.foldl_nil]
    grind
  | cons x xs ih =>
    have pair (n : Nat) : dot v (eqWeights (x::xs)) (2*n) =
        dot (No.interpolate v x) (eqWeights xs) n := by
      induction n with
      | zero => rfl
      | succ n step =>
        rw [Nat.mul_succ,dot,dot,step,dot]
        simp [eqWeights,Nat.mul_add_div,No.interpolate]
        grind
    rw [List.length_cons,Nat.pow_succ',pair,ih]
    rfl

-- Low address bit first. Both Boolean endpoints encode valid bytes
-- but the round polynomial at a non-Boolean point need not vanish.
#guard (List.range 4).map (eqWeights ([2,3] : List Rat)) == [2,-4,-3,6]
#guard
  let f := round (fun n => (n : Rat)) (fun i => if i = 0 then 0 else 255)
    (fun _ => 1) (fun _ => 1) 0
  f 0 == 0 && f 1 == 0 && f 2 != 0

-- On a selected byte both rules agree. Outside the prefix, only
-- the full check requires zero.
#guard
  let cast := fun n : Nat => (n : Rat)
  let full := (fullRule cast).gate
  let part := (prefixRule cast).gate
  full 255 1 == 0 && part 255 1 == 0 && full 256 1 != 0 && part 256 1 != 0 &&
    full 256 0 != 0 && part 256 0 == 0

#print axioms fullRule
#print axioms prefixRule
#print axioms degree
#print axioms endpoints
#print axioms evaluate
end No.ByteRound
