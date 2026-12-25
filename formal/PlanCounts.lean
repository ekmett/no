import PlanScope
import Permutation

/- Recover the type multiplicities of a partial capture from evidence.
   Addresses distinguish repeated labels until after the live slots
   have been selected. -/
namespace No.PlanTree
open Index

def counts (labels : List Label) (demand : List Label) : List Nat :=
  labels.map fun a => demand.count a

theorem counts_perm {labels xs ys : List Label}
    (left : xs ⊆ labels) (right : ys ⊆ labels) :
    counts labels xs = counts labels ys ↔ xs.Perm ys := by
  rw [counts,counts,List.map_inj_left,List.perm_iff_count]
  constructor
  · intro eq a
    by_cases hit : a ∈ labels
    · exact eq a hit
    · rw [List.count_eq_zero_of_not_mem (fun h => hit (left h)),
          List.count_eq_zero_of_not_mem (fun h => hit (right h))]
  · exact fun eq a _ => eq a

-- This projection need only read one additive arm. The certificate
-- establishes equality on both arms and discharges the low bit at bind.
private def weight : Usage.Flow → Nat
  | .read i => 2^i
  | .seq l r => weight l + weight r
  | .alt l _ => weight l
  | .bind b => weight b / 2
  | .skip | .blocked | .many _ | .erased _ => 0

private theorem weight_eq {f x} (ok : UseCount.Cert f x) : weight f = x.weight := by
  induction ok with
  | bind _ ih => simp only [weight,ih]; omega
  | seq _ _ l r => rw [weight,l,r]
  | alt _ _ l _ => exact l
  | _ => rfl

-- A key for dispatch, valid on certified evidence.
def uses (labels : List Label) (s : Scope) (e : Proof) : List Nat :=
  let w := weight (e.flow s.grades)
  let slots := (List.range s.supply.length).filter w.testBit
  let supply := s.supply.toArray
  counts labels (slots.filterMap fun j => supply[j]?)

private theorem selected {xs demand : List Label} {js}
    (reads : Permutation.Matches xs demand js) (nd : js.Nodup) :
    ((List.range xs.length).filter (Permutation.mask js).testBit).Perm js := by
  have bound : ∀ j ∈ js, j < xs.length := by
    clear nd
    induction reads with
    | nil => simp
    | cons hit _ ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | rest
      · exact (List.getElem?_eq_some_iff.mp hit).choose
      · exact ih _ rest
  have distinct : ((List.range xs.length).filter (Permutation.mask js).testBit).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  apply List.perm_iff_count.mpr
  intro j
  simp only [distinct.count,nd.count,List.mem_filter,List.mem_range,Permutation.lookup,
    and_iff_right_of_imp (bound j)]

theorem uses_eq (labels : List Label) {s : Scope} {a e demand js}
    (typed : Result s a e ⟨Permutation.powerSum js,js.length⟩)
    (reads : Permutation.Matches s.supply demand js) (nd : js.Nodup) :
    uses labels s e = counts labels demand := by
  have same : weight (e.flow s.grades) = Permutation.mask js :=
    (weight_eq typed.2.2).trans (Permutation.mask_eq nd).symm
  have labels : (js.filterMap fun j => s.supply.toArray[j]?) = demand := by
    have mapped := congrArg (List.filterMap id) (Permutation.matches_iff.mp reads)
    simpa [List.filterMap_map] using mapped
  have perm := (selected reads nd).filterMap (fun j => s.supply.toArray[j]?)
  rw [labels] at perm
  simp only [uses,same,counts,List.map_inj_left]
  exact fun a _ => (List.perm_iff_count.mp perm) a

#print axioms counts_perm
#print axioms uses_eq
end No.PlanTree
