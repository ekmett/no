import Separator

/- A fixed product input permits an exact inverse in each coordinate
   of a separator summary. Do not divide residue classes or round a
   nonmultiple outward. The original gate and its pins remain in scope. -/
namespace No.Separator
open Record

private theorem lower {k : Int} (pos : 0 < k) (a x : Int) :
    a / k + (if a % k = 0 then 0 else 1) ≤ x ↔ a ≤ k*x := by
  by_cases exact : a % k = 0
  · rw [if_pos exact,Int.add_zero]
    exact Int.ediv_le_iff_of_dvd_of_pos pos ((Int.dvd_iff_emod_eq_zero ..).mpr exact)
  have miss : a ≠ k*x := by
    intro eq
    exact exact (by rw [eq,Int.mul_emod_right])
  rw [if_neg exact]
  have up : a/k < x ↔ a < k*x := by
    rw [Int.ediv_lt_iff_lt_mul pos,Int.mul_comm]
  omega

-- Span::preimage uses Euclidean remainders, even on signed
-- intermediate endpoints. The reversed branch exchanges endpoints
-- and subtracts the rounding adjustment. This is an arithmetic law,
-- independent of which wire comparisons a record language admits.
theorem signed_preimage {k : Int} (nz : k ≠ 0) (lo hi x : Int) :
    let bump := if lo % k = 0 then (0:Int) else 1
    (if k < 0 then hi / k ≤ x ∧ x ≤ lo / k - bump
     else lo / k + bump ≤ x ∧ x ≤ hi / k) ↔ lo ≤ k*x ∧ k*x ≤ hi := by
  intro bump
  split
  · rename_i neg
    have pos : 0 < -k := by omega
    have l := lower pos lo (-x)
    have h := Int.le_ediv_iff_mul_le (a := -x) (b := hi) pos
    simp only [Int.ediv_neg,Int.emod_neg,Int.neg_mul_neg,Int.mul_comm x k] at l h
    unfold bump
    omega
  · have pos : 0 < k := by omega
    exact and_congr (lower pos lo x) (by rw [Int.le_ediv_iff_mul_le pos,Int.mul_comm])

def Interval.unscale (s : Interval) (k : Nat) : Interval :=
  ⟨s.lo / k + (if s.lo % k = 0 then 0 else 1), s.hi / k⟩

private theorem inward {k : Nat} (pos : 0 < k) (s : Interval) (x : Nat) :
    (s.unscale k).lo ≤ x ↔ s.lo ≤ k*x := by
  have bound := lower (k:=k) (by omega) s.lo x
  have carry : (if (s.lo:Int) % k = 0 then (0:Int) else 1) =
      ((if s.lo % k = 0 then 0 else 1 : Nat) : Int) := by
    simp only [← Int.natCast_emod,Int.natCast_eq_zero]
    split <;> rfl
  rw [carry,← Int.natCast_ediv,← Int.natCast_add,← Int.natCast_mul,
    Int.ofNat_le,Int.ofNat_le] at bound
  exact bound

theorem Interval.unscale_iff {k : Nat} (pos : 0 < k) (s : Interval) (x : Nat) :
    (s.unscale k).has x ↔ s.has (k*x) :=
  and_congr (inward pos s x) (by
    change x ≤ s.hi/k ↔ k*x ≤ s.hi
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm])

-- A residue survives precisely when its product bit is present.
-- In particular, an even scale may retain multiple preimages.
def Summary.unscale (s : Summary) (m k : Nat) : Summary :=
  ⟨s.hull.unscale k, (s.spans.map (·.unscale k)).filter (fun r => r.lo ≤ r.hi),
    fun i => s.residues ((k % m * i) % m)⟩

theorem Summary.unscale_iff {k : Nat} (pos : 0 < k) (s : Summary) (m x : Nat) :
    (s.unscale m k).has m x ↔ s.has m (k*x) := by
  simp only [Summary.has,unscale,Interval.unscale_iff pos,← Nat.mul_mod]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  simp only [covered,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨⟨r,inList,rfl⟩,_⟩,hit⟩
    exact ⟨r,inList,(r.unscale_iff pos x).mp hit⟩
  · rintro ⟨r,inList,hit⟩
    have kept := (r.unscale_iff pos x).mpr hit
    exact ⟨_,⟨⟨r,inList,rfl⟩, Nat.le_trans kept.1 kept.2⟩,kept⟩

namespace Summary
variable {k m x : Nat} {input out : Summary}

-- For a single run that contains the whole forward image only the mask
-- can still filter the input. This avoids a pair of large divisions.
theorem mask_only (pos : 0 < k) (one : out.spans = [out.hull])
    (inside : ∀ z, Op.mul.image ⟨k,k⟩ input.hull z → out.hull.has z)
    (hit : input.has m x) :
    (out.unscale m k).has m x ↔ out.residues ((k%m * (x%m))%m) := by
  rw [unscale_iff pos, ← Nat.mul_mod]
  refine ⟨fun h => h.2.2,fun bit => ?_⟩
  have bound := inside (k*x) ⟨Nat.mul_le_mul_left k hit.1.1, Nat.mul_le_mul_left k hit.1.2⟩
  exact ⟨bound, ⟨_,one.symm ▸ List.mem_cons_self,bound⟩, bit⟩

theorem unscale_redundant (pos : 0 < k) (one : out.spans = [out.hull])
    (inside : ∀ z, Op.mul.image ⟨k,k⟩ input.hull z → out.hull.has z)
    (mask : ∀ r, input.residues r → out.residues ((k%m * r)%m))
    (hit : input.has m x) : (out.unscale m k).has m x :=
  (mask_only pos one inside hit).mpr (mask _ hit.2.2)

#print axioms mask_only
#print axioms unscale_redundant
end Summary

-- No resorting or expansion of the ordered span list is needed.
theorem Summary.unscale_order {k : Nat} (pos : 0 < k) (s : Summary) (m : Nat)
    (order : s.spans.Pairwise fun a b => a.hi < b.lo) :
    (s.unscale m k).spans.Pairwise (fun a b => a.hi < b.lo) ∧
    (s.unscale m k).spans.length ≤ s.spans.length := by
  constructor
  · apply List.Pairwise.filter
    apply List.pairwise_map.mpr
    refine order.imp ?_
    intro a b apart
    show a.hi / k < (b.unscale k).lo
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
    exact Nat.lt_of_lt_of_le apart ((inward pos b _).mp (Nat.le_refl _))
  · simpa only [unscale,List.length_map] using
      List.length_filter_le (fun r : Interval => decide (r.lo ≤ r.hi)) (s.spans.map (·.unscale k))

-- Skip division when no nonzero singleton is available or when both
-- operands are already fixed. Forward propagation still checks z.
def Summary.inverse (scale input out : Summary) (m : Nat) : Option Summary :=
  if scale.hull.lo = scale.hull.hi ∧ scale.hull.lo ≠ 0 ∧ input.hull.lo ≠ input.hull.hi
  then some (out.unscale m scale.hull.lo)
  else none

theorem Summary.inverse_iff (scale input out : Summary) (m x : Nat) :
    (∀ pre, scale.inverse input out m = some pre → pre.has m x) ↔
    (scale.hull.lo = scale.hull.hi → scale.hull.lo ≠ 0 → input.hull.lo ≠ input.hull.hi →
      out.has m (scale.hull.lo*x)) := by
  unfold inverse
  split
  · rename_i use
    simp [← use.1,use.2.1,use.2.2,Summary.unscale_iff (Nat.pos_of_ne_zero use.2.1)]
  · rename_i skipped
    simp
    exact fun fixed nz open_ => False.elim (skipped ⟨fixed,nz,open_⟩)

theorem Summary.unit (out : Summary) (m x : Nat) :
    (out.unscale m 1).has m x ↔ out.has m x := by
  rw [Summary.unscale_iff (by decide : 0 < 1),Nat.one_mul]

variable {p : Plan} {gs hs : List Gate} {xs ys : Pins} {gate : Gate}
  {scale input out : Summary} {m i j z : Nat}

-- A singleton can come from a literal, a pin or earlier deductions.
-- Never infer its value from an unrelated witness or cached plan.
theorem Conditional.product_input
    (ordered : gate = .mul i j z ∨ gate = .mul j i z)
    (factor : Conditional p gs xs i (scale.has m))
    (output : Conditional p hs ys z (out.has m))
    (fixed : scale.hull.lo = scale.hull.hi) :
    Conditional p (gate :: (gs ++ hs)) (xs ++ ys) j (fun x => out.has m (scale.hull.lo*x)) := by
  intro v fits ok pinned
  have left := factor v fits (fun g h => ok g (by simp [h])) (fun q h => pinned q (by simp [h]))
  have right := output v fits (fun g h => ok g (by simp [h])) (fun q h => pinned q (by simp [h]))
  have value : scale.hull.lo = v i := by
    obtain ⟨lo,hi⟩ := left.1
    omega
  have product : v i * v j = v z := by
    have accepted := ok gate List.mem_cons_self
    rcases ordered with eq | eq <;> rw [eq] at accepted
    · exact accepted
    · rw [Nat.mul_comm]; exact accepted
  rw [value,product]
  exact right

theorem Conditional.unscale (ordered : gate = .mul i j z ∨ gate = .mul j i z)
    (factor : Conditional p gs xs i (scale.has m))
    (output : Conditional p hs ys z (out.has m))
    (fixed : scale.hull.lo = scale.hull.hi) (pos : 0 < scale.hull.lo) :
    Conditional p (gate :: (gs ++ hs)) (xs ++ ys) j
      ((out.unscale m scale.hull.lo).has m) :=
  (Conditional.product_input ordered factor output fixed).weaken
    (fun x h => (Summary.unscale_iff pos out m x).mpr h)

-- At zero the remaining operand is unrestricted if zero is admitted,
-- and the original result rejects the entire branch otherwise.
theorem Conditional.zero_scale (ordered : gate = .mul i j z ∨ gate = .mul j i z)
    (factor : Conditional p gs xs i (scale.has m))
    (output : Conditional p hs ys z (out.has m))
    (zero : scale.hull = ⟨0,0⟩) :
    Conditional p (gate :: (gs ++ hs)) (xs ++ ys) j (fun _ => out.has m 0) :=
  (Conditional.product_input ordered factor output (by simp [zero])).weaken
    (fun _ h => by simpa [zero] using h)

theorem Conditional.inverse {ts : List Gate} {pins : Pins}
    (ordered : gate = .mul i j z ∨ gate = .mul j i z)
    (factor : Conditional p gs xs i (scale.has m))
    (output : Conditional p hs ys z (out.has m))
    (old : Conditional p ts pins j (input.has m)) :
    Conditional p (ts ++ gate :: (gs ++ hs)) (pins ++ (xs ++ ys)) j
      (fun x => input.has m x ∧ ∀ pre, scale.inverse input out m = some pre → pre.has m x) := by
  apply old.meet
  intro v fits ok pinned
  rw [Summary.inverse_iff]
  exact fun fixed _ _ => Conditional.product_input ordered factor output fixed v fits ok pinned

#print axioms signed_preimage
#print axioms Summary.unscale_iff
#print axioms Summary.unscale_order
#print axioms Conditional.unscale
#print axioms Conditional.zero_scale
#print axioms Conditional.inverse
end No.Separator
