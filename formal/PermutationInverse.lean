import Permutation

/- An order names the original supply slot at each demand position.
   Its inverse names the demand position at each original supply slot.
   Neither direction ranks the occurrences within a type class. -/
namespace No.Permutation
set_option autoImplicit false

variable {α : Type} {supply demand : List α} {xs : List Nat} {n i j : Nat}

-- Fill from the right. The out-of-range sentinel cannot represent a
-- demand position, including when a malformed order omits an input.
private def place (n : Nat) : List Nat → Nat → Array Nat
  | [],_ => Array.replicate n n
  | x::rest,k => (place n rest (k+1)).setIfInBounds x k

private theorem size (n : Nat) (ys : List Nat) (k : Nat) : (place n ys k).size = n := by
  induction ys generalizing k <;> simp_all [place]

def inverse (xs : List Nat) : List Nat := (place xs.length xs 0).toList

@[simp] theorem inverse_length (xs : List Nat) : (inverse xs).length = xs.length := by
  simp [inverse,size]

private theorem placed (nd : xs.Nodup) (lt : j < n) (hit : xs[i]? = some j) (k : Nat) :
    (place n xs k)[j]? = some (k+i) := by
  induction xs generalizing i k with
  | nil => contradiction
  | cons x rest ih =>
    rw [place]
    cases i with
    | zero =>
      cases hit
      rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa [size] using lt)]
      rfl
    | succ i =>
      obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
      have diff : x ≠ j := fun h => fresh (h.symm ▸ List.mem_of_getElem? (l := rest) hit)
      rw [Array.getElem?_setIfInBounds_ne diff,ih distinct hit]
      simp [Nat.add_assoc,Nat.add_comm 1]

private theorem origin (k : Nat) (inside : i < n) (hit : (place n xs k)[j]? = some i) :
    ∃ d, i = k+d ∧ xs[d]? = some j := by
  induction xs generalizing k with
  | nil => simp [place, Array.getElem?_replicate] at hit; omega
  | cons x rest ih =>
    rw [place,Array.getElem?_setIfInBounds] at hit
    split at hit
    · subst x
      split at hit <;> cases hit
      exact ⟨0,rfl,rfl⟩
    obtain ⟨d,eq,h⟩ := ih _ hit
    exact ⟨d+1,by omega,h⟩

private theorem unplace (inside : i < xs.length) (hit : (inverse xs)[j]? = some i) :
    xs[i]? = some j := by
  rw [inverse,Array.getElem?_toList] at hit
  obtain ⟨d,eq,h⟩ := origin _ inside hit
  simpa [eq] using h

theorem inverse_at (perm : xs.Perm (List.range n)) (hit : xs[i]? = some j) :
    (inverse xs)[j]? = some i := by
  have lt := List.mem_range.mp (perm.subset (List.mem_of_getElem? hit))
  have len : xs.length = n := by simpa using perm.length_eq
  rw [inverse,Array.getElem?_toList,len]
  simpa using placed (perm.nodup_iff.mpr List.nodup_range) lt hit 0

theorem inverse_perm (perm : xs.Perm (List.range n)) :
    (inverse xs).Perm (List.range n) := by
  let f := fun j : Nat => (inverse xs)[j]?.getD 0
  have len : xs.length = n := by simpa using perm.length_eq
  have back : (List.range n).map f = inverse xs := by
    apply List.ext_getElem (by simp [len])
    intro k _ h
    simp [f,List.getElem?_eq_getElem h]
  have direct : xs.map f = List.range n := by
    apply List.ext_getElem (by simp [len])
    intro k h _
    have atKey : k < xs.length := by simpa using h
    simp only [List.getElem_map,List.getElem_range,f,inverse_at perm (List.getElem?_eq_getElem atKey)]
    rfl
  simpa only [back,direct] using (perm.map f).symm

theorem Assigned.invert (ok : Assigned supply demand xs) :
    Assigned demand supply (inverse xs) := by
  have len : xs.length = supply.length := by simpa using ok.2.length_eq
  have perm := inverse_perm ok.2
  refine ⟨matches_iff.mpr ?_,by rwa [← ok.1.length_eq,len]⟩
  apply List.ext_getElem (by simp [len])
  intro k h _
  have here : k < supply.length := by simpa [len] using h
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (ok.2.mem_iff.mpr (List.mem_range.mpr here))
  have pos := (List.getElem?_eq_some_iff.mp hit).choose
  have atDemand := List.getElem?_eq_getElem (l := demand) (i := i) (by rwa [← ok.1.length_eq])
  have same := ok.1.hit atDemand
  simp [hit] at same
  rw [List.getElem_map,List.getElem_map,(List.getElem?_eq_some_iff.mp (inverse_at ok.2 hit)).choose_spec,
    atDemand]
  exact (same.symm.trans (List.getElem?_eq_getElem here))

private theorem undo (perm : (inverse xs).Perm (List.range n)) :
    inverse (inverse xs) = xs := by
  have len : xs.length = n := by simpa using perm.length_eq
  apply List.ext_getElem (by simp)
  intro i _ h
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp
    (perm.mem_iff.mpr (List.mem_range.mpr (len ▸ h)))
  exact (List.getElem?_eq_some_iff.mp (inverse_at perm hit)).choose_spec.trans
    (List.getElem?_eq_some_iff.mp (unplace h hit)).choose_spec.symm

theorem inverse_inverse (perm : xs.Perm (List.range n)) : inverse (inverse xs) = xs :=
  undo (inverse_perm perm)

theorem inverse_at_iff (perm : xs.Perm (List.range n)) :
    (inverse xs)[j]? = some i ↔ xs[i]? = some j := by
  refine ⟨fun hit => ?_,inverse_at perm⟩
  simpa only [inverse_inverse perm] using inverse_at (inverse_perm perm) hit

theorem assigned_inverse_iff : Assigned demand supply (inverse xs) ↔ Assigned supply demand xs := by
  refine ⟨fun ok => ?_,Assigned.invert⟩
  simpa only [undo ok.2] using ok.invert

-- Mixed de Bruijn addresses can be sparse and are independent of
-- the compact supply positions used to index a permutation.
def addresses (slots order : List Nat) := order.map fun k => slots[k]?

private def indexed (slots order : List Nat) :=
  let table := slots.toArray
  order.map fun k => table[k]?

@[csimp] private theorem indexed_eq : addresses = indexed := by
  funext slots order
  simp [addresses,indexed]

private theorem address_at {slots : List Nat} {a : Nat}
    (hit : xs[i]? = some j) (atSlot : slots[j]? = some a) :
    (addresses slots xs)[i]? = some (some a) := by
  simp [addresses,hit,atSlot]

private theorem unique_slot {slots : List Nat} {a : Nat} (nd : slots.Nodup)
    (one : slots[i]? = some a) (two : slots[j]? = some a) : i = j := by
  have l := placed nd (Nat.lt_succ_self a) one 0
  have r := placed nd (Nat.lt_succ_self a) two 0
  simpa using Option.some.inj (l.symm.trans r)

private theorem support {slots : List Nat} (ok : Assigned supply demand xs)
    (len : slots.length = supply.length) :
    (addresses slots xs).Perm (slots.map some) := by
  have read : addresses slots (List.range supply.length) = slots.map some := by
    apply List.ext_getElem (by simp [addresses,len])
    intro k _ h
    have lt : k < slots.length := by simpa using h
    simp [addresses,List.getElem?_eq_getElem lt]
  rw [← read]
  exact ok.2.map (fun j => slots[j]?)

theorem addresses_perm {s t d e : List α} {l r x y : List Nat}
    (left : Assigned s d x) (right : Assigned t e y)
    (len : l.length = s.length) (width : r.length = t.length)
    (eq : addresses l x = addresses r y) : l.Perm r := by
  have first := support left len
  rw [eq] at first
  simpa [List.filterMap_map,Function.comp_def] using
    (first.symm.trans (support right width)).filterMap id

-- A common address determines k = ρR⁻¹(ρL(j)). Its two demand
-- positions must be identical. Labels may repeat on either side.
theorem addresses_eq_iff {s t d e : List α} {l r x y : List Nat}
    (left : Assigned s d x) (right : Assigned t e y)
    (len : l.length = s.length) (width : r.length = t.length)
    (same : l.Perm r) (unique : r.Nodup) :
    addresses l x = addresses r y ↔
      ∀ j k a : Nat, l[j]? = some a → r[k]? = some a →
        (inverse x)[j]? = (inverse y)[k]? := by
  have eq : x.length = y.length := by
    rw [left.2.length_eq,right.2.length_eq,List.length_range,List.length_range,← len,← width,same.length_eq]
  constructor
  · intro agree j k a atL atR
    have lt : k < t.length := width ▸ (List.getElem?_eq_some_iff.mp atR).choose
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp (right.2.mem_iff.mpr (List.mem_range.mpr lt))
    have hx : i < x.length := eq.symm ▸ (List.getElem?_eq_some_iff.mp h).choose
    have read := address_at h atR
    rw [← agree,addresses,List.getElem?_map,List.getElem?_eq_getElem hx,Option.map_some] at read
    have which := unique_slot (same.nodup_iff.mpr unique) (Option.some.inj read) atL
    rw [inverse_at right.2 h,← which,inverse_at left.2 (List.getElem?_eq_getElem hx)]
  intro agree
  apply List.ext_getElem (by simp [addresses,eq])
  intro i hx _
  have inside : i < x.length := by simpa [addresses] using hx
  have pick := List.getElem?_eq_getElem inside
  have slot : x[i] < l.length := by
    rw [len]
    exact List.mem_range.mp (left.2.subset (List.mem_of_getElem? pick))
  have atL := List.getElem?_eq_getElem slot
  obtain ⟨k,atR⟩ := List.mem_iff_getElem?.mp (same.subset (List.mem_of_getElem? atL))
  have h := (agree _ _ _ atL atR).symm.trans (inverse_at left.2 pick)
  have hit := unplace (eq ▸ inside : i < y.length) h
  simp only [addresses,List.getElem_map,(List.getElem?_eq_some_iff.mp hit).choose_spec,atR,atL]

-- The two sides of the cycle have repeated labels, in different
-- supply positions. Address 9 pairs input 0 on the left with input
-- 1 on the right. The opposite orientation would pair it with 2.
example : Assigned [5,5,9] [5,9,5] [1,2,0] ∧ Assigned [9,5,5] [5,9,5] [2,0,1] := by
  simp only [Assigned,matches_iff]
  decide

#guard addresses [9,3,7] [1,2,0] == addresses [7,9,3] [2,0,1]
#guard inverse [1,2,0] == [2,0,1]
#guard (inverse [1,2,0])[0]? == (inverse [2,0,1])[1]?
#guard (inverse [1,2,0])[0]? != (inverse [2,0,1])[2]?

#print axioms indexed_eq
#print axioms inverse_at_iff
#print axioms inverse_perm
#print axioms inverse_inverse
#print axioms Assigned.invert
#print axioms assigned_inverse_iff
#print axioms addresses_perm
#print axioms addresses_eq_iff
end No.Permutation
