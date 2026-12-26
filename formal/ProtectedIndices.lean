import ProtectedRandom

/- Physical order of the early field draws. Each trace region is
   row-major. Cubic coefficients follow in ascending power order,
   with c0, c1, c2 adjacent for each coefficient. -/
namespace No.ProtectedTape
open Goldilocks (F modulus)
open GoldCubic (E)
open PaddingMask (Column)
open ProtectedRandom (Cell)
noncomputable section
variable {P : Record.Plan} {sel : NativeProjection.Selection}
  (p : ScalarView.Script P sel F E)

abbrev n := 2^EarlyGeometry.depth p.w
abbrev body (P : Record.Plan) := GoldSample.bytes P 1
def bits := 8*(n p - body P)
def helpers := 3*(n p - 231)
def sums := 24*(n p - max (body P) 231)
def free := bits p + helpers p + sums p
def count := free p + 6*n p

private def axis : Column → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

private def lane (k : Nat) : Column :=
  if k = 0 then .x else if k = 1 then .y else .z

private theorem index {k : Nat} (h : k < 3) : (axis (lane k)).val = k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

-- Capture the public block boundaries once when the address function
-- is applied to a script, before reading individual cells.
@[macro_inline] def offset (p : ScalarView.Script P sel F E) : EarlyRows.Column Column → Nat → Nat :=
  let b := body P
  let k := bits p
  let l := helpers p
  fun j i => match j with
    | .bit t => 8*(i-b) + t.val
    | .late c => k + 3*(i-231) + (axis c).val
    | .acc c t => k + l + 24*(i-max b 231) + 8*(axis c).val + t.val

def address (x : Cell p) := offset p x.1 x.2.val

theorem inside (x : Cell p) : address p x < free p := by
  rcases x with ⟨j,⟨i,live⟩⟩
  have bound : i.val < n p := i.isLt
  cases j <;> simp [address,offset,EarlyMasked.count,free,bits,helpers,sums,body,n] at live bound ⊢ <;>
    omega

private theorem fit : max (body P) 231 < n p := by
  have pos := EarlyGeometry.padded p.w
  unfold ScalarView.Script.w EarlyMasked.width at pos
  unfold n ScalarView.Script.w EarlyMasked.width body
  omega

private theorem axis_inj {j k : Column} (eq : (axis j).val = (axis k).val) : j = k := by
  cases j <;> cases k <;> first | rfl | contradiction

private theorem separate {j k : EarlyRows.Column Column} {i r : Nat}
    (a : EarlyMasked.count (body P) j ≤ i) (b : EarlyMasked.count (body P) k ≤ r)
    (x : i < n p) (y : r < n p)
    (same : offset p j i = offset p k r) : j = k ∧ i = r := by
  have large := fit p
  cases j <;> cases k <;> simp only [EarlyMasked.count,offset,bits,helpers] at a b same
  all_goals try omega
  · rename_i l r
    have eq : l = r := Fin.ext (by omega)
    exact ⟨by rw [eq],by omega⟩
  · rename_i l r
    have eq : l = r := axis_inj (by omega)
    exact ⟨by rw [eq],by omega⟩
  · rename_i l c r d
    have eq : l = r := axis_inj (by omega)
    have ec : c = d := Fin.ext (by omega)
    exact ⟨by rw [eq,ec],by omega⟩

theorem injective (x y : Cell p) (eq : address p x = address p y) : x = y := by
  rcases x with ⟨j,⟨i,a⟩⟩
  rcases y with ⟨k,⟨r,b⟩⟩
  obtain ⟨rfl,h⟩ := separate p a b i.isLt r.isLt eq
  cases Fin.ext h
  rfl

theorem onto (i : Nat) (hi : i < free p) : ∃ x : Cell p, address p x = i := by
  have put (j : EarlyRows.Column Column) (r : Nat)
      (lo : EarlyMasked.count (body P) j ≤ r) (small : r < n p) (eq : offset p j r = i) :
      ∃ x : Cell p, address p x = i := ⟨⟨j,⟨⟨r,small⟩,lo⟩⟩,eq⟩
  have large := fit p
  unfold free at hi
  by_cases left : i < bits p
  · unfold bits at left
    apply put (.bit ⟨i%8,by omega⟩) (body P + i/8) (Nat.le_add_right ..) (by omega)
    simp only [offset]; omega
  by_cases middle : i < bits p + helpers p
  · let t := i - bits p
    have bound : t < 3*(n p-231) := by unfold t; unfold helpers at middle; omega
    apply put (.late (lane (t%3))) (231 + t/3) (Nat.le_add_right ..) (by omega)
    simp only [offset,index (show t%3 < 3 by omega)]
    unfold t; omega
  · let t := i - (bits p + helpers p)
    have bound : t < 24*(n p-max (body P) 231) := by unfold t; unfold sums at hi; omega
    apply put (.acc (lane (t%24/8)) ⟨t%8,by omega⟩)
      (max (body P) 231 + t/24) (Nat.le_add_right ..) (by omega)
    simp only [offset,index (show t%24/8 < 3 by omega)]
    unfold t; omega

theorem order : ((ProtectedRandom.cells p).map (address p)).Perm (List.range (free p)) := by
  classical
  have once : (ProtectedRandom.cells p).Nodup := Permutation.nodup_eraseDups _
  have unique : ((ProtectedRandom.cells p).map (address p)).Nodup :=
    List.pairwise_map.mpr (once.imp fun ne eq => ne (injective p _ _ eq))
  apply List.perm_iff_count.mpr
  intro i
  have mem : i ∈ (ProtectedRandom.cells p).map (address p) ↔ i ∈ List.range (free p) := by
    rw [List.mem_range]
    constructor
    · intro h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact inside p x
    · intro h
      obtain ⟨x,rfl⟩ := onto p i h
      exact List.mem_map_of_mem (ProtectedRandom.cover p x)
  by_cases h : i ∈ List.range (free p)
  · have := List.count_pos_iff.mpr h
    have := List.count_pos_iff.mpr (mem.mpr h)
    have := List.nodup_iff_count.mp unique i
    have := List.nodup_iff_count.mp (List.nodup_range (n:=free p)) i
    omega
  rw [List.count_eq_zero.mpr (mt mem.mp h),List.count_eq_zero.mpr h]

theorem length : (ProtectedRandom.cells p).length = free p := by
  simpa using (order p).length_eq

def position (i : Fin (2*n p)) (j : Fin 3) := free p + 3*i.val + j.val

theorem block (i : Fin (2*n p)) (j : Fin 3) :
    free p ≤ position p i j ∧ position p i j < count p := by
  unfold position count
  omega

theorem separate_blocks {i k : Fin (2*n p)} {j l : Fin 3}
    (eq : position p i j = position p k l) : i = k ∧ j = l := by
  unfold position at eq
  constructor <;> omega

theorem after {t : Nat} (first : free p ≤ t) (last : t < count p) :
    ∃ i j, position p i j = t := by
  unfold count at last
  exact ⟨⟨(t-free p)/3,by omega⟩,⟨(t-free p)%3,by omega⟩,by simp only [position]; omega⟩

#print axioms order
#print axioms block
#print axioms separate_blocks
#print axioms after
end
end No.ProtectedTape
