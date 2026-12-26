import LinkedComplete
import FieldDraw
import MaskedView
import SplitReserve

/- At fixed trace size n, the two extension cosets have distinct
   nonunit 4n-th powers. One extra equation excludes the second
   coset when drawing the common opening point. -/
namespace No.TwoCoset
open NativeProjection LinkedComplete PrimeField
variable {F : Type} [Lean.Grind.Field F]

def eligible (n : Nat) (shift scale u : F) :=
  FieldDraw.eligible n shift u ∧ u^(4*n) ≠ scale^(4*n) * shift^(4*n)

structure Geometry (n : Nat) (u scale : F) (xs : List F) : Prop where
  nonzero : scale ≠ 0
  domain : Extraction.Domain n xs
  away : u^n ≠ 1
  outside : ∀ x ∈ xs, x ≠ u ∧ x ≠ u / scale
  shifted : ∀ x ∈ xs, (scale*x)^n ≠ 1 ∧ scale*x ≠ u ∧ scale*x ∉ xs

private theorem pow_ne_zero {x : F} (nz : x ≠ 0) (i : Nat) : x^i ≠ 0 := by
  induction i with
  | zero => grind
  | succ i ih => rw [Lean.Grind.Semiring.pow_succ]; grind

theorem separate {n : Nat} {xs : List F} {shift scale u : F}
    (dom : Extraction.Domain n xs)
    (common : ∀ x ∈ xs, x^(4*n) = shift^(4*n))
    (nz : scale ≠ 0) (other : scale^(4*n) ≠ 1)
    (apart : scale^(4*n) * shift^(4*n) ≠ 1)
    (ok : eligible n shift scale u) : Geometry n u scale xs := by
  obtain ⟨⟨_,away,off⟩,extra⟩ := ok
  have images (x : F) (hx : x ∈ xs) :
      (scale*x)^n ≠ 1 ∧ scale*x ≠ u ∧ scale*x ∉ xs := by
    have power : (scale*x)^(4*n) = scale^(4*n)*shift^(4*n) := by
      rw [Coset.product_power, common x hx]
    refine ⟨?_,fun eq => extra (eq ▸ power),?_⟩
    · intro hit
      apply apart
      rw [← power, Nat.mul_comm 4, ← Coset.power_power, hit]
      grind
    · intro hit
      have h := (common (scale*x) hit).symm.trans power
      have nzH : shift^(4*n) ≠ 0 := common x hx ▸ pow_ne_zero (dom.nonzero x hx) _
      grind
  refine ⟨nz,dom,away,?_,images⟩
  intro x hx
  refine ⟨fun eq => off (eq ▸ common x hx),?_⟩
  intro eq
  apply (images x hx).2.1
  rw [eq, Lean.Grind.Field.div_eq_mul_inv]
  have := Lean.Grind.Field.mul_inv_cancel nz
  grind

-- A shift of order two on 4n-th powers would send H = -1 to 1.
-- In precisely that case use the next larger radix instead.
def scale (sel : Selection) (k : Nat) (shift : Field sel) : Field sel :=
  if shift^(4*size k) = -1 then radix sel.passed (rounds k+2)
  else radix sel.passed (rounds k+1)

private theorem separate_power [DecidableEq F] {n : Nat} {a h : F} (pos : 0 < n)
    (odd : (2:F) ≠ 0) (branch : if h = -1 then (a^n)^2 = -1 else a^n = -1) :
    a ≠ 0 ∧ a^n ≠ 1 ∧ a^n*h ≠ 1 := by
  have nz : a^n ≠ 0 := by split at branch <;> grind
  refine ⟨?_,?_⟩
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [Lean.Grind.Semiring.pow_succ] at nz
    grind
  split at branch <;> grind

theorem scale_ok (sel : Selection) (k : Nat) (shift : Field sel)
    (cap : size k ≤ 2^15) :
    scale sel k shift ≠ 0 ∧ (scale sel k shift)^(4*size k) ≠ 1 ∧
      (scale sel k shift)^(4*size k) * shift^(4*size k) ≠ 1 := by
  have pos : 2 ≤ size k := Nat.le_max_left _ _
  have small : rounds k + 2 ≤ 127 := by
    have lt : (size k).log2 < 16 := by
      apply Nat.lt_of_not_ge
      intro bad
      have := (Nat.le_log2 (by omega : size k ≠ 0)).mp bad
      omega
    unfold rounds depth
    omega
  have width := (dimensions k cap).2.2.1
  apply separate_power (by omega) (checked_odd sel.passed)
  unfold scale
  split
  · rw [Coset.power_power, show 4*size k*2 = 2^(rounds k+2) by
      rw [Nat.pow_succ,Nat.pow_succ,width]; omega]
    exact checked_radix sel.passed small
  · rw [show 4*size k = 2^(rounds k+1) by rw [Nat.pow_succ,width]; omega]
    exact checked_radix sel.passed (by omega)

theorem geometry (sel : Selection) (k : Nat) {shift u : Field sel}
    (cap : size k ≤ 2^15) (nz : shift ≠ 0) (disjoint : shift^(4*size k) ≠ 1)
    (ok : eligible (size k) shift (scale sel k shift) u) :
    Geometry (size k) u (scale sel k shift)
      (CausalFri.extension (size k) (generator sel k) shift) := by
  obtain ⟨rows,bound,width,_⟩ := dimensions k cap
  have cert : generator sel k ^ (2^rounds k : Nat) = -1 := checked_radix sel.passed bound
  unfold rounds at cert width
  have dom := Coset.extension (checked_odd sel.passed) cert nz
    (by rw [width,show 2*(2*size k) = 4*size k by omega]; exact disjoint)
  rw [width,← rows] at dom
  obtain ⟨nonzero,other,apart⟩ := scale_ok sel k shift cap
  apply separate dom _ nonzero other apart ok
  intro x hx
  rw [width] at cert
  rw [← Coset.opposite shift cert] at hx
  rw [show 4*size k = 2*(2*size k) by omega]
  exact Coset.constant_power shift cert x hx

theorem sample_length (g shift : F) (h : Nat) (draws : List Nat) :
    (MaskedView.samples g shift h draws).length = 2*draws.length := by
  simp [MaskedView.samples,List.length_flatMap,List.map_const',Nat.mul_comm]

theorem reserve (sel : Selection) (s : PaddingMask.Schedule (Field sel))
    {b u shift : Field sel} (valid : s.Valid) (hit : b ∈ s.reserve)
    (cap : s.n ≤ 2^15) (nz : shift ≠ 0) (disjoint : shift^(4*s.n) ≠ 1)
    (ok : eligible s.n shift (scale sel (s.active.length+s.reserve.length) shift) u)
    (draws : List Nat) (enough : 1+4*draws.length ≤ s.reserve.length) :
    let k := s.active.length+s.reserve.length
    SplitReserve.Geometry s b u (scale sel k shift)
      (MaskedView.samples (generator sel k) shift (rounds k) draws) := by
  intro k
  have validPair := geometry sel k cap nz disjoint ok
  obtain ⟨_,bound,width,_⟩ := dimensions k cap
  have cert : generator sel k ^ (2^rounds k : Nat) = -1 := checked_radix sel.passed bound
  have every (x) (hx : x ∈ MaskedView.samples (generator sel k) shift (rounds k) draws) :
      x ∈ CausalFri.extension (size k) (generator sel k) shift := by
    rw [← MaskedView.paired_eq cert] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [CausalFri.extension,← width,← Coset.opposite shift cert]
    apply List.mem_map.mpr
    refine ⟨i,List.mem_range.mpr ?_,rfl⟩
    rw [← Nat.pow_succ']
    exact Merkle.Batch.paired_range _ _ _ hi
  refine ⟨valid,hit,validPair.away,?_,?_,?_⟩
  · intro x hx
    exact ⟨validPair.domain.coset x (every x hx), (validPair.outside x (every x hx)).1⟩
  · intro x hx
    obtain ⟨away,off,other⟩ := validPair.shifted x (every x hx)
    exact ⟨away,off,fun h => other (every _ h)⟩
  · rw [sample_length]
    omega

open Distance FreshDraw
variable {Ω : Type} {tapes : List Ω} {read : Ω → F} {q n : Nat}

-- At most one zero, n trace roots, and 4n points on each coset.
theorem excluded (shift scale : F) (law : Fresh tapes read q) (pos : 0 < n) :
    q * count tapes (fun ω => ¬eligible n shift scale (read ω)) ≤
      (1+9*n) * tapes.length := by
  have extra := FieldDraw.powers (n:=4*n) law (scale^(4*n)*shift^(4*n)) (by omega)
  have split (x : F) : ¬eligible n shift scale x ↔
      ¬FieldDraw.eligible n shift x ∨ x^(4*n) = scale^(4*n)*shift^(4*n) := by
    unfold eligible
    grind
  simp only [split]
  apply Nat.le_trans (Nat.mul_le_mul_left q (union tapes))
  rw [Nat.mul_add,show 1+9*n = 1+5*n+4*n by omega,Nat.add_mul]
  exact Nat.add_le_add (FieldDraw.excluded shift law pos) extra

theorem point (shift scale : F) (law : Fresh tapes read q) (pos : 0 < n) (positive : 0 < q) :
    Fresh (FieldDraw.keep tapes (fun ω => eligible n shift scale (read ω))) read
      (q-1-9*n) := by
  rw [Nat.sub_sub]
  exact FieldDraw.restrict positive law _ (excluded shift scale law pos)

#print axioms separate
#print axioms scale_ok
#print axioms geometry
#print axioms reserve
#print axioms excluded
#print axioms point
end No.TwoCoset
