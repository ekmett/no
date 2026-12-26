import GoldCounts

/- A finite prefix may be too short. Bound this separately on the
   original population, before restricting to successful draws. -/
namespace No.GoldSampler
open Goldilocks (p)
open Encoding

-- m is the requested number of base-field coefficients.
def misses : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, m+1 => p * misses n m + R * misses n (m+1)

private theorem combine {a r b m w x v y : Nat} (left : m + b*w = y)
    (right : x + a*b*v = y) :
    a*m + r*x + a*b*(w + r*v) = (a+r)*y := by
  rw [Nat.add_mul]
  conv => rhs; lhs; rw [← left]
  conv => rhs; rhs; rw [← right]
  simp only [Nat.mul_add,Nat.mul_assoc]
  ac_rfl

theorem balance (n m : Nat) : misses n m + p^m * ways n m = (2^64)^n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => decide
    | succ m => rw [misses,ways,Nat.mul_zero,Nat.add_zero,Nat.pow_zero]
  | succ n ih =>
    cases m with
    | zero => rw [misses,Nat.pow_zero,Nat.one_mul,Nat.zero_add,ways]
    | succ m =>
      have step := ih (m+1)
      rw [Nat.pow_succ'] at step
      rw [misses,ways,Nat.pow_succ',Nat.pow_succ']
      exact (combine (r:=R) (ih m) step).trans (by rw [show p + R = 2^64 by decide])

-- Each missed word has fewer than 2^32 choices. On an exhausted
-- tape at most m words can have been accepted. The factor 2^n
-- overcounts the possible accept/reject patterns.
theorem misses_bound (n m : Nat) : misses n (m+1) ≤ 2^(33*n+32*m) := by
  induction n generalizing m with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    have failed : R * misses n (m+1) ≤ 2^(32+(33*n+32*m)) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (by decide) (ih m)
    have accepted : p * misses n m ≤ 2^(32+(33*n+32*m)) := by
      cases m with
      | zero => simp [misses]
      | succ j =>
        rw [show 32+(33*n+32*(j+1)) = 64+(33*n+32*j) by omega,Nat.pow_add]
        exact Nat.mul_le_mul (by decide) (ih j)
    rw [misses,show 33*(n+1)+32*m = 32+(33*n+32*m)+1 by omega,Nat.pow_succ]
    omega

variable {Ω : Type} {s : List Ω} {bs : Ω → Bytes} {fuel : Nat}

theorem Uniform.refusal (law : Uniform s bs fuel) {n k : Nat} (pos : 0 < n)
    (room : k + (33*fuel + 32*(3*n-1)) ≤ 64*fuel) :
    2^k * Distance.count s (fun ω => challenges n (bs ω) = none) ≤ s.length := by
  let D := (2^64)^fuel
  let bad := Distance.count s (fun ω => challenges n (bs ω) = none)
  have counted : D * bad = s.length * misses fuel (3*n) := by
    have sum := congrArg (s.length * ·) (balance fuel (3*n))
    dsimp only at sum
    rw [Nat.mul_add,Nat.mul_comm s.length ((2^64)^fuel)] at sum
    exact Nat.add_right_cancel ((law.exhausted n).trans sum.symm)
  have fail : misses fuel (3*n) ≤ 2^(33*fuel + 32*(3*n-1)) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 3*n)] using misses_bound fuel (3*n-1)
  have limit : 2^k * misses fuel (3*n) ≤ D := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ fail)
    rw [← Nat.pow_add]
    change _ ≤ (2^64)^fuel
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) room
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2^64) (n:=fuel))
  change D * (2^k*bad) ≤ D * s.length
  rw [Nat.mul_left_comm D,counted,Nat.mul_left_comm,Nat.mul_comm D]
  exact Nat.mul_le_mul_left _ limit

theorem Uniform.single (law : Uniform s bs 256) :
    2^7872 * Distance.count s (fun ω => challenge (bs ω) = none) ≤ s.length := by
  simpa only [one,Option.map_eq_none_iff] using
    law.refusal (n:=1) (k:=7872) (by decide) (by decide)

theorem Uniform.weights (law : Uniform s bs 1024) :
    2^14784 * Distance.count s (fun ω => challenges 177 (bs ω) = none) ≤ s.length :=
  law.refusal (n:=177) (k:=14784) (by decide) (by decide)

#print axioms Uniform.single
#print axioms Uniform.weights
end No.GoldSampler
