import PermutationSlice
import UnitFlow

/- For each renamed variable there is one demand rank on each side.
   Compare those two powers directly. Distinct address sets contradict
   total use, witnessed by requiring a positive power to be zero. -/
namespace No.PermutationRelation
set_option autoImplicit false
open Permutation

variable {l r : List Nat} {a b : Nat → Nat} {v : Values}

def compatible (l r : List Nat) := l.mergeSort == r.mergeSort

theorem compatible_iff : compatible l r ↔ l.Perm r := by
  have sorted (xs : List Nat) : xs.mergeSort.Pairwise (· ≤ ·) := by
    exact (List.sorted_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) xs).imp (by simp)
  rw [compatible,beq_iff_eq]
  constructor
  · intro eq
    exact (List.mergeSort_perm l _).symm.trans (eq.symm ▸ List.mergeSort_perm r _)
  · intro h
    exact List.Perm.eq_of_sorted (fun _ _ _ _ => Nat.le_antisymm) (sorted l) (sorted r)
      ((List.mergeSort_perm ..).trans (h.trans (List.mergeSort_perm ..).symm))

def links (l r : List Nat) (a b : Nat → Nat) : List Gate :=
  if compatible l r then
    let table := r.zipIdx.groupByKey Prod.fst
    l.zipIdx.flatMap fun p => (table[p.1]?.getD []).map fun q => .eq (a p.2) (b q.2)
  else
    let k := if l = [] then b 0 else a 0
    [.add k k k]

private theorem linked (same : l.Perm r) :
    links l r a b = l.zipIdx.flatMap fun p =>
      (UnitFlow.indices r p.1).map fun k => Gate.eq (a p.2) (b k) := by
  simp [links,compatible_iff.mpr same,Grouped.lookup,UnitFlow.indices,Function.comp_def]

theorem links_length (unique : r.Nodup) :
    (links l r a b).length = if compatible l r then l.length else 1 := by
  split
  · rename_i h
    have same := compatible_iff.mp h
    rw [linked same,List.length_flatMap]
    have sizes : l.zipIdx.map (fun p =>
        ((UnitFlow.indices r p.1).map fun k => Gate.eq (a p.2) (b k)).length) =
        l.zipIdx.map (fun _ => 1) := by
      apply List.map_congr_left
      rintro ⟨x,j⟩ hx
      have mem := same.subset (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hx))
      simp [UnitFlow.indices_length,unique.count,mem]
    simp only [sizes,List.map_const',List.sum_replicate_nat,
      List.length_zipIdx,Nat.mul_one]
  · rename_i h
    simp [links,h]

private theorem missing {P : Nat → Prop} (diff : ¬ l.Perm r)
    (left : ∀ j < l.length, P (a j)) (right : ∀ j < r.length, P (b j)) :
    P (if l = [] then b 0 else a 0) := by
  cases l with
  | nil =>
    cases r with
    | nil => exact False.elim (diff .nil)
    | cons => exact right 0 (by simp)
  | cons => exact left 0 (by simp)

theorem links_inside {n : Nat} (left : ∀ j < l.length, a j < n)
    (right : ∀ j < r.length, b j < n) :
    ∀ g ∈ links l r a b, ∀ j ∈ g.reads, j < n := by
  by_cases same : l.Perm r
  · rw [linked same]
    intro g hg
    obtain ⟨⟨x,j⟩,hx,rest⟩ := List.mem_flatMap.mp hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp rest
    have la := left j (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hx)).choose
    have rb := right k (List.getElem?_eq_some_iff.mp (UnitFlow.member.mp hk)).choose
    simp [Gate.reads,la,rb]
  simp [links,compatible_iff,same,Gate.reads,missing (P:=(· < n)) same left right]

theorem links_iff {α : Type} {s t d e : List α} {x y : List Nat}
    (left : Assigned s d x) (right : Assigned t e y)
    (len : l.length = s.length) (width : r.length = t.length) (unique : r.Nodup)
    (la : Powers v s.length a x) (rb : Powers v t.length b y) :
    Accept (links l r a b) v ↔ addresses l x = addresses r y := by
  by_cases same : l.Perm r
  · rw [linked same,addresses_eq_iff left right len width same unique]
    have edge (j k z : Nat) (lj : l[j]? = some z) (rk : r[k]? = some z) :
        (Gate.eq (a j) (b k)).holds v ↔ (inverse x)[j]? = (inverse y)[k]? := by
      have jl : j < s.length := len ▸ (List.getElem?_eq_some_iff.mp lj).choose
      have kr : k < t.length := width ▸ (List.getElem?_eq_some_iff.mp rk).choose
      have jx : j < (inverse x).length := by
        simpa using Nat.lt_of_lt_of_eq jl (by simpa using left.2.length_eq.symm : s.length = x.length)
      have ky : k < (inverse y).length := by
        simpa using Nat.lt_of_lt_of_eq kr (by simpa using right.2.length_eq.symm : t.length = y.length)
      simp only [Gate.holds,la j jl,rb k kr,List.getElem?_eq_getElem jx,
        List.getElem?_eq_getElem ky,Option.getD_some,Option.some.injEq]
      exact ⟨fun h => by simpa [Nat.log2_two_pow] using congrArg Nat.log2 h,fun h => by rw [h]⟩
    constructor
    · intro ok j k z hj hk
      apply (edge j k z hj hk).mp
      exact ok _ (List.mem_flatMap.mpr ⟨(z,j),List.mk_mem_zipIdx_iff_getElem?.mpr hj,
        List.mem_map.mpr ⟨k,UnitFlow.member.mpr hk,rfl⟩⟩)
    · intro agree g hg
      obtain ⟨⟨z,j⟩,hj,h⟩ := List.mem_flatMap.mp hg
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      have lhit := List.mk_mem_zipIdx_iff_getElem?.mp hj
      have rhit := UnitFlow.member.mp hk
      exact (edge j k z lhit rhit).mpr (agree _ _ _ lhit rhit)
  have nz := missing (a:=a) (b:=b) (P:=fun j => v j ≠ 0) same
    (fun j h => by simp [la j (len ▸ h)])
    (fun j h => by simp [rb j (width ▸ h)])
  have ne : addresses l x ≠ addresses r y :=
    fun eq => same (addresses_perm left right len width eq)
  simp [links,compatible_iff,same,Accept,Gate.holds,ne,nz]

#print axioms links_iff
#print axioms links_length
#print axioms links_inside
end No.PermutationRelation
