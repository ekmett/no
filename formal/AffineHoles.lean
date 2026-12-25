import AffinePair

/- The integer width of a band can be much larger than the search
   budget. Test coverage by a sorted list of distinct holes instead
   of enumerating the band. A point band needs no sorting. -/
namespace No.AffineView.Pair

private theorem span {xs : List Int} (order : xs.Pairwise (· < ·))
    {i j : Nat} (le : i ≤ j) (bound : j < xs.length) :
    xs[i] + (j : Int) - i ≤ xs[j] := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst i; omega
    · have prior := ih (by omega) (by omega)
      have step := List.pairwise_iff_getElem.mp order j (j+1) (by omega) bound (by omega)
      omega

private theorem run_iff {xs : List Int} (order : xs.Pairwise (· < ·)) (a : Int) (n : Nat) :
    (∃ i, xs[i]? = some a ∧ xs[i+n]? = some (a+n)) ↔
      ∀ y, a ≤ y → y ≤ a+n → y ∈ xs := by
  constructor
  · rintro ⟨i,left,right⟩ y hy h
    obtain ⟨li,l⟩ := List.getElem?_eq_some_iff.mp left
    obtain ⟨ri,r⟩ := List.getElem?_eq_some_iff.mp right
    let j := i+(y-a).toNat
    have jl : i ≤ j := by unfold j; omega
    have jh : j ≤ i+n := by unfold j; omega
    have below := span order jl (by omega)
    have above := span order jh ri
    have val : xs[j] = y := by unfold j at *; omega
    exact val ▸ List.getElem_mem (l:=xs) (n:=j) (by omega)
  · intro all
    obtain ⟨i,li,l⟩ := List.mem_iff_getElem.mp (all a (by omega) (by omega))
    refine ⟨i,List.getElem?_eq_some_iff.mpr ⟨li,l⟩,?_⟩
    induction n with
    | zero => simpa using List.getElem?_eq_some_iff.mpr ⟨li,l⟩
    | succ n ih =>
      obtain ⟨k,left⟩ := List.getElem?_eq_some_iff.mp
        (ih (fun t lo hi => all t lo (by omega)))
      obtain ⟨j,b,endValue⟩ := List.mem_iff_getElem.mp
        (all (a+(n+1:Nat)) (by omega) (by omega))
      have later : i+n < j := by
        apply Nat.lt_of_not_ge
        intro wrong
        have cmp := span order wrong k
        omega
      have step := span order (Nat.le_of_lt later) b
      have eq : i+n.succ = j := by omega
      rw [eq]
      exact List.getElem?_eq_some_iff.mpr ⟨b,endValue⟩

def exclusions (xs : List Int) (n : Nat) (lo : Int) (sum : Bool) : List Int :=
  xs.zipIdx.filterMap fun (y,i) =>
    if xs[i+n]? = some (y+n) then
      some (if sum then lo-y else lo+n+y)
    else none

theorem exclusions_length (xs : List Int) (n : Nat) (lo : Int) (sum : Bool) :
    (exclusions xs n lo sum).length ≤ xs.length := by
  exact Nat.le_trans (List.length_filterMap_le ..) (by simp)

theorem exclusions_iff {xs : List Int} (order : xs.Pairwise (· < ·))
    (n : Nat) (lo : Int) (sum : Bool) (x : Int) :
    x ∈ exclusions xs n lo sum ↔
      ∀ y, lo ≤ (if sum then x+y else x-y) →
        (if sum then x+y else x-y) ≤ lo+n → y ∈ xs := by
  let a := if sum then lo-x else x-(lo+n)
  have covered : x ∈ exclusions xs n lo sum ↔ ∀ y, a ≤ y → y ≤ a+n → y ∈ xs := by
    rw [← run_iff order]
    simp only [exclusions,List.mem_filterMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨b,i,mem,hit⟩
      split at hit
      · next good =>
        have eq := Option.some.inj hit
        have same : a = b := by unfold a; cases sum <;> simp_all <;> omega
        exact ⟨i,by rwa [same],by rwa [same]⟩
      · contradiction
    · rintro ⟨i,l,r⟩
      refine ⟨a,i,l,?_⟩
      rw [if_pos r]
      congr 1
      unfold a
      split <;> omega
  rw [covered]
  unfold a
  cases sum <;> simp <;> constructor <;> intro h y l u <;> exact h y (by omega) (by omega)

theorem too_wide {xs : List Int} {n : Nat} (wide : xs.length ≤ n) (lo : Int) (sum : Bool) :
    exclusions xs n lo sum = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hit
  obtain ⟨⟨y,i⟩,_,h⟩ := List.mem_filterMap.mp hit
  simp [List.getElem?_eq_none (show xs.length ≤ i+n by omega)] at h

-- This transfer uses just the holes on the peer. If some other
-- restriction disallows the surviving value, the delayed test still
-- rejects it. No original witness can be lost by this transfer.
theorem holes_iff {xs : List Int} (order : xs.Pairwise (· < ·)) {peer : Domain}
    (same : ∀ z, z ∈ xs ↔ z ∈ peer.excluded) (n : Nat) (lo : Int) (sum : Bool) (x : Int) :
    x ∉ exclusions xs n lo sum ↔
      ∃ y, lo ≤ (if sum then x+y else x-y) ∧
        (if sum then x+y else x-y) ≤ lo+n ∧ y ∉ peer.excluded := by
  simp only [exclusions_iff order,same]
  constructor
  · intro none
    exact Classical.byContradiction fun witness =>
      none fun y lower upper => Classical.byContradiction fun no =>
        witness ⟨y,lower,upper,no⟩
  · rintro ⟨y,lower,upper,no⟩ all
    exact no (all y lower upper)

#print axioms exclusions_length
#print axioms too_wide
#print axioms holes_iff

end No.AffineView.Pair

namespace No.AffineView.Comparison

-- A fixed gap is an equality between the two original representatives.
-- Carry the existing choice of union direction at every insertion.
def links (t : Gap → Domain) (keys : List (Gap × Bool)) : List Projection.Step :=
  keys.filterMap fun (k,reverse) =>
    (ScalarBounds.singleton (t k)).map fun offset =>
      (⟨k.left,k.right,⟨k.sum,offset⟩⟩,reverse)

theorem links_hold {t : Gap → Domain} {r : Assignment}
    (ok : ∀ k, (t k).allows (gapValue k r)) (keys : List (Gap × Bool)) :
    ∀ p ∈ links t keys, p.1.holds r := by
  intro p mem
  obtain ⟨⟨k,rev⟩,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨z,read,rfl⟩ := Option.map_eq_some_iff.mp hit
  have eq := ScalarBounds.singleton_ok (y:=z) (ok k) (by simp [read])
  cases sign : k.sum <;> simp [gapValue,Equation.holds,View.eval,sign] at eq ⊢ <;> omega

-- Reuse the original affine reconstruction theorem. Fresh constraints
-- and listener locations stay local to the second forest. Its lifted
-- assignment is exactly the assignment to the pre-existing roots.
theorem linked_iff (f : Forest) (cs : List Comparison) (keys : List (Gap × Bool))
    (ids : List Nat) (d : Nat → Domain) (r : Assignment) :
    let t := cs.foldl (addPair f) (fun _ => .unrestricted)
    let steps := links t keys
    let next := Projection.build steps
    Projection.Covers ids steps →
    ((∀ c ∈ cs, c.holds (f.lift r)) ∧ (∀ i ∈ ids, (d i).allows (r i)) ↔
      ∃ m v, Projection.project false next ids d = some m ∧ Projection.Permits m v ∧
        next.forest.lift v = r ∧ ∀ k, (t k).allows (gapValue k (next.forest.lift v))) := by
  intro t steps next cover
  have merged : (∀ k, (t k).allows (gapValue k r)) ↔ ∀ c ∈ cs, c.holds (f.lift r) :=
    (all_pairs f cs (fun _ => .unrestricted) r).trans (and_iff_right (fun _ => Domain.full _))
  constructor
  · rintro ⟨checks,bounds⟩
    have allowed := merged.mpr checks
    obtain ⟨m,v,found,valid,back⟩ := (Projection.reconstruct cover d r).mp
      ⟨links_hold allowed keys,bounds⟩
    exact ⟨m,v,found,valid,back,by rwa [back]⟩
  · rintro ⟨m,v,found,valid,back,allowed⟩
    exact ⟨merged.mp (by rwa [← back]),((Projection.reconstruct cover d r).mpr
      ⟨m,v,found,valid,back⟩).2⟩

#print axioms links_hold
#print axioms linked_iff

end No.AffineView.Comparison
