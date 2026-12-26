import GoldExtend
import GoldLateCoins

/- Natural-order transform identities for the two evaluation grids.
   They concern field values, independently of array layout and caches. -/
namespace No.InterleavedFFT
open EarlyGeometry (depth outer shift g h)
variable {F : Type} [Lean.Grind.Field F]

-- Column j of the four-wide butterfly at row i has flat index 4*i+j.
def lane (e : Air.Encoding F Goldilocks.p) (P : Nat) (v : Nat → F) (j : Nat) :=
  FFT.fft (depth P) (g e P) fun r =>
    FFT.coefficients (depth P) (h e P) v r * (shift e * outer e P ^ j)^r

theorem interleave (e : Air.Encoding F Goldilocks.p) (P : Nat) (fit : depth P ≤ 30)
    (v : Nat → F) {i : Nat} (hi : i < 2^(depth P+2)) :
    lane e P v (i%4) (i/4) = FFT.extend (depth P) (h e P) (outer e P) (shift e) v i := by
  have inside : i/4 < 2^depth P := by rw [Nat.pow_succ,Nat.pow_succ] at hi; omega
  have point : shift e * outer e P ^ i =
      (shift e * outer e P ^ (i%4)) * g e P ^ (i/4) := by
    rw [EarlyGeometry.g,Coset.power_power,Lean.Grind.Semiring.mul_assoc,
      ← Lean.Grind.Semiring.pow_add,Nat.mod_add_div]
  rw [lane,FFT.forward (EarlyGeometry.root e P fit) _ inside,
    FFT.extended _ _ _ _ (EarlyGeometry.outer_ok e P fit) hi,
    FFT.polynomial,point,FFT.evaluation,FFT.evaluation]
  apply FFT.sum_congr
  intro r _
  rw [Coset.product_power _ (g e P ^ (i/4)),Lean.Grind.Semiring.mul_assoc]

-- The cubic implementation uses the same flat addresses.
theorem lookup {P i : Nat} (v : Nat → GoldCubic.E)
    (fit : depth P ≤ 30) (hi : i < 2^(depth P+2)) :
    lane GoldMerkle.enc P v (i%4) (i/4) = (GoldExtend.table P v)[i]?.getD 0 := by
  rw [interleave _ _ fit _ hi,FFT.extended _ _ _ _ (EarlyGeometry.outer_ok _ _ fit) hi]
  exact (GoldExtend.lookup v fit hi).symm

open PrimeField

-- A mask has 2n coefficients. Keep the shift unchanged when projecting
-- the old 8n grid to its even positions, and square only the root.
theorem mask {a b w k i : Nat} (pass : PrimeCheck.test a b = some w)
    (room : k+2 ≤ 127) (s : Residue (checked pass))
    (cs : MaskSampler.Coeff (Residue (checked pass)) (2^k)) (hi : i < 2^(k+2)) :
    MaskSampler.transform k (radix pass (k+1)) s cs.val i =
      GoldLateCoins.transform (k+3) (radix pass (k+2)) s cs.val (2*i) := by
  have len : cs.val.length ≤ 2^(k+3) := by
    rw [cs.property,← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have atEven : 2*i < 2^(k+3) := by rw [Nat.pow_succ']; omega
  have wide : FFT.root (k+3) (radix pass (k+2)) := checked_radix pass room
  rw [MaskSampler.transformed (checked_radix pass (by omega)) s cs hi,
    GoldLateCoins.transformed s cs.val wide len atEven,
    radix,radix,Coset.power_power,Coset.power_power,← Nat.mul_assoc,← Nat.pow_succ,
    show (127-(k+2)).succ = 127-(k+1) by omega]

#print axioms interleave
#print axioms lookup
#print axioms mask
end No.InterleavedFFT
