import AffineProjection
import RootResidues

/- A signed affine root whose explicit endpoints differ by less than
   64 fits in one mask. Only holes inside those endpoints may clear a
   bit, even if another integer has the same low limb. -/
namespace No.AffineView.Projection.Compact
open RootResidues (Mask residue)

def offset (lo x : Int) :=
  (BitVec.ofInt 32 (residue x) - BitVec.ofInt 32 (residue lo)).toNat % 64

theorem exact_offset {lo hi x : Int} (small : hi - lo < 64)
    (inside : lo ≤ x ∧ x ≤ hi) : offset lo x = (x - lo).toNat := by
  rw [offset,BitVec.sub_eq_add_neg,←BitVec.ofInt_neg,←BitVec.ofInt_add,BitVec.toNat_ofInt,residue,residue]
  omega

def clear (lo hi : Int) (m : Mask) (x : Int) : Mask :=
  if lo ≤ x ∧ x ≤ hi then m &&& ~~~(1#64 <<< offset lo x) else m

def mask (lo hi : Int) (holes : List Int) : Mask :=
  holes.foldl (clear lo hi) (BitVec.allOnes 64 >>> (63 - (hi-lo).toNat))

private theorem kept {lo hi : Int} {i : Nat}
    (small : hi - lo < 64) (bit : i < 64)
    (xs : List Int) (m : Mask) (bound : m.getLsbD i → lo + i ≤ hi) :
    (xs.foldl (clear lo hi) m).getLsbD i ↔ m.getLsbD i ∧ lo + i ∉ xs := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    all_goals
      unfold clear
      split
      · next good =>
        rw [exact_offset small good]
        simp [bit] at bound ⊢
        grind
      · grind

theorem bit_iff {lo hi : Int} (ordered : lo ≤ hi) (small : hi - lo < 64)
    (holes : List Int) {i : Nat} (bit : i < 64) :
    (mask lo hi holes).getLsbD i ↔
      Domain.allows ⟨some lo,some hi,holes⟩ (lo + i) := by
  rw [mask,kept small bit]
  all_goals
    simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_allOnes]
    simp [Domain.allows]
    grind

-- This root need not be the one previously selected for search.
theorem empty {steps ids t d k lo hi holes}
    (cover : Covers ids steps)
    (built : project false (build steps) ids d = some t)
    (domain : read t k = ⟨some lo,some hi,holes⟩)
    (small : hi - lo < 64) (none : mask lo hi holes = 0) :
    ¬ ∃ w : Assignment, (∀ p ∈ steps, p.1.holds w) ∧ ∀ i ∈ ids, (d i).allows (w i) := by
  rintro ⟨w,ok⟩
  obtain ⟨_,r,found,valid,_⟩ := (reconstruct cover d w).mp ok
  cases Option.some.inj (found.symm.trans built)
  have value := valid k
  rw [domain] at value
  have low : lo ≤ r k := value.1 _ rfl
  have high : r k ≤ hi := value.2.1 _ rfl
  let i := (r k - lo).toNat
  have hit := (bit_iff (Int.le_trans low high) small holes (by unfold i;omega : i < 64)).mpr
    (by rwa [show lo + (i:Int) = r k by unfold i;omega])
  simp [none] at hit

#print axioms exact_offset
#print axioms bit_iff
#print axioms empty
end No.AffineView.Projection.Compact
