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

-- Sorting a key and choosing which endpoint to scan use the same
-- reversal. Negate a difference including its holes. A sum is symmetric.
def turn (k : Gap) (d : Domain) (reverse : Bool) : Gap × Domain :=
  if reverse then (⟨k.right,k.left,k.sum⟩, if k.sum then d else d.image ⟨true,0⟩)
  else (k,d)

theorem turn_iff (k : Gap) (d : Domain) (reverse : Bool) (v : Assignment) :
    (turn k d reverse).2.allows (gapValue (turn k d reverse).1 v) ↔
      d.allows (gapValue k v) := by
  cases reverse <;> cases sign : k.sum <;>
    simp [turn,gapValue,sign,Domain.image_iff,View.inverse,View.eval,Int.add_comm,Int.neg_sub]

-- For a sum, subtract the negated right view. The relative view gives
-- both the new sign and the displacement of the old gap domain.
def rekey (f : Forest) (k : Gap) (d : Domain) : Gap × Domain :=
  let left := f.view k.left
  let right := (⟨k.sum,0⟩ : View).comp (f.view k.right)
  let h := relative left right
  let i := f.root k.left
  let j := f.root k.right
  turn ⟨i,j,h.reflected⟩ (d.image ⟨left.reflected,h.offset⟩) (i > j)

theorem rekey_iff (f : Forest) (k : Gap) (d : Domain) (v : Assignment) :
    (rekey f k d).2.allows (gapValue (rekey f k d).1 v) ↔
      d.allows (gapValue k (f.lift v)) := by
  simp only [rekey,turn_iff,Domain.image_iff]
  simp only [relative_eq,gapValue,Forest.lift]
  have sign (s : Bool) (x : Int) : (if s then -x else x) = (⟨s,0⟩ : View).eval x := by
    cases s <;> simp [View.eval]
  rw [sign k.sum,← View.comp_eval,View.comparison_delta]
  apply iff_of_eq
  congr 1
  cases a : (f.view k.left).reflected <;> simp [View.inverse,View.eval,a] <;> omega

def regroup (f : Forest) (t : Gap → Domain) (keys : List Gap) (k : Gap) : Domain :=
  keys.foldr (fun j acc =>
    let p := rekey f j (t j)
    (if p.1 = k then p.2 else Domain.unrestricted).intersect acc) .unrestricted

-- A bound and its opposite can now come from different old pairs.
theorem regroup_iff (f : Forest) (t : Gap → Domain) (keys : List Gap) (v : Assignment) :
    (∀ k, (regroup f t keys k).allows (gapValue k v)) ↔
      ∀ j ∈ keys, (t j).allows (gapValue j (f.lift v)) := by
  induction keys with
  | nil => simp [regroup]
  | cons j keys ih =>
    rw [List.forall_mem_cons,← ih,← rekey_iff]
    simp only [regroup,List.foldr_cons,Domain.intersect_iff,forall_and]
    refine and_congr ?_ Iff.rfl
    generalize rekey f j (t j) = p
    exact ⟨fun h => by simpa using h p.1,fun h k => by split <;> simp_all⟩

-- At one representative the difference must admit zero. The sum
-- contributes inward-rounded bounds and just the even holes.
def joinedRoot (m : Projection.Table) (u : Gap → Domain) (i : Nat) : Domain :=
  (Projection.read m i).intersect (u ⟨i,i,true⟩).half

theorem alias_iff (m : Projection.Table) (u : Gap → Domain) (i : Nat) (v : Assignment) :
    (joinedRoot m u i).allows (v i) ∧ (u ⟨i,i,false⟩).allows 0 ↔
      (Projection.read m i).allows (v i) ∧ ∀ s, (u ⟨i,i,s⟩).allows (gapValue ⟨i,i,s⟩ v) := by
  simp [joinedRoot,Domain.intersect_iff,Domain.half_iff,gapValue,Bool.forall_bool,
    Int.two_mul,and_left_comm,and_comm]

-- Any subset of the old gaps may be carried over after linking.
-- Keep the original witness and use its actual peer as the survivor
-- in the sorted-hole scan, in either direction of every merged band.
theorem linked_holes (f : Forest) (cs : List Comparison) (keys : List (Gap × Bool))
    (residual : List Gap) (ids : List Nat) (d : Nat → Domain) (r : Assignment)
    (checks : ∀ c ∈ cs, c.holds (f.lift r)) (bounds : ∀ i ∈ ids, (d i).allows (r i)) :
    let t := cs.foldl (addPair f) (fun _ => .unrestricted)
    let steps := links t keys
    let next := Projection.build steps
    let u := regroup next.forest t residual
    Projection.Covers ids steps →
    ∃ m v, Projection.project false next ids d = some m ∧ next.forest.lift v = r ∧
      (∀ k, (u k).allows (gapValue k v)) ∧
      (∀ i, (joinedRoot m u i).allows (v i) ∧ (u ⟨i,i,false⟩).allows 0) ∧
      ∀ k reverse, let (g,band) := turn k (u k) reverse
        ∀ lo (n : Nat), band.low = some lo → band.high = some (lo+n) →
        ∀ xs : List Int, xs.Pairwise (· < ·) →
          (∀ z, z ∈ xs ↔ z ∈ (joinedRoot m u g.right).excluded) →
          v g.left ∉ Pair.exclusions xs n lo g.sum := by
  intro t steps next u cover
  obtain ⟨m,v,found,valid,back,allowed⟩ :=
    (linked_iff f cs keys ids d r cover).mp ⟨checks,bounds⟩
  have gaps := (regroup_iff next.forest t residual v).mpr (fun j _ => allowed j)
  have roots := fun i => (alias_iff m u i v).mpr ⟨valid i,fun _ => gaps _⟩
  refine ⟨m,v,found,back,gaps,roots,?_⟩
  intro k reverse
  have ok := (turn_iff k (u k) reverse v).mpr (gaps k)
  generalize turn k (u k) reverse = p at ok ⊢
  obtain ⟨g,band⟩ := p
  intro lo n low high xs order same
  apply (Pair.holes_iff order same n lo g.sum (v g.left)).mpr
  have eq : gapValue g v = if g.sum then v g.left + v g.right else v g.left - v g.right := by
    cases h : g.sum <;> simp [gapValue,h]
  simp only [eq] at ok
  exact ⟨v g.right,ok.1 lo low,ok.2.1 _ high,(roots g.right).1.2.2⟩

#print axioms links_hold
#print axioms linked_iff
#print axioms rekey_iff
#print axioms regroup_iff
#print axioms alias_iff
#print axioms linked_holes

end No.AffineView.Comparison
