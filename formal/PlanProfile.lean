import PlanCapacity
import PlanMarkers

/- Projecting through distinct source slots moves the entire multiset
   of marker families on a slot. Sorting just that multiset preserves
   multiplicities, including multiple references to the same key. -/
namespace No.Pattern.Markers

variable {refs : List (Nat × Nat)} {xs ys : List Nat}

theorem profile_count (rs : List (Nat × Nat)) (i key : Nat) :
    (profile rs i).count key = rs.count (key,i) := by
  rw [profile,List.perm_iff_count.mp (List.mergeSort_perm ..)]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,j⟩ := r
    by_cases same : j = i <;> simp [List.count_cons,same,ih]

theorem profile_slot {j i} (nd : xs.Nodup) (entry : xs[j]? = some i) :
    profile (project refs xs) i = profile refs j := by
  have found (r : Nat) (hit : xs[r]? = some i) : r = j :=
    List.getElem?_inj (List.getElem?_eq_some_iff.mp hit).choose nd (hit.trans entry.symm)
  unfold profile
  congr 1
  induction refs with
  | nil => rfl
  | cons r refs ih =>
    obtain ⟨k,n⟩ := r
    unfold project at *
    by_cases same : n = j
    · subst n
      simp [entry,ih]
    · cases hit : xs[n]? with
      | none => simp [hit,same,ih]
      | some y =>
        have diff : y ≠ i := fun eq => same (found n (eq ▸ hit))
        simp [hit,same,diff,ih]

theorem project_count {j i} (nd : xs.Nodup) (entry : xs[j]? = some i) (key : Nat) :
    (project refs xs).count (key,i) = refs.count (key,j) := by
  rw [← profile_count,profile_slot nd entry,profile_count]

private theorem through (nd : xs.Nodup) (refs) :
    xs.map (profile (project refs xs)) = (List.range xs.length).map (profile refs) := by
  apply List.ext_getElem (by simp)
  intro i left right
  rw [List.getElem_map,List.getElem_map,List.getElem_range]
  exact profile_slot nd (List.getElem?_eq_getElem _)

private theorem profile_eq {rs ss : List (Nat × Nat)} (perm : rs.Perm ss) (i : Nat) :
    profile rs i = profile ss i := by
  have sorted (xs : List Nat) : xs.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.sorted_mergeSort (le:=fun x y : Nat => decide (x ≤ y))
      (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) xs
  apply List.Perm.eq_of_sorted (le:=(· ≤ ·))
    (fun _ _ _ _ => Nat.le_antisymm) (sorted _) (sorted _)
  apply List.perm_iff_count.mpr
  intro key
  change (profile rs i).count key = (profile ss i).count key
  rw [profile_count,profile_count]
  exact List.perm_iff_count.mp perm _

-- Permuted assignments can present the same markers exactly when
-- every slot receives a name with the same marker multiset.
theorem profile_iff (nd : xs.Nodup) (perm : xs.Perm ys) :
    (project refs xs).Perm (project refs ys) ↔
      xs.map (profile (project refs xs)) = ys.map (profile (project refs xs)) := by
  rw [through nd,perm.length_eq,← through (perm.nodup nd),List.map_inj_left]
  constructor
  · exact fun same i _ => (profile_eq same i).symm
  intro same
  apply List.perm_iff_count.mpr
  rintro ⟨key,i⟩
  by_cases present : i ∈ ys
  · rw [← profile_count,← profile_count,same i present]
  · rw [List.count_eq_zero_of_not_mem (fun hit => present (perm.mem_iff.mp (projected hit).2)),
        List.count_eq_zero_of_not_mem (fun hit => present (projected hit).2)]

open PlanTree

-- Charge the whole coordinate on a rigid family. For a family with an
-- open producer, one occurrence at a lexical index suffices to expose it.
def charge (rigid : Nat → Bool) (r : Nat × Nat) := rigid r.1

def observations (rigid : Nat → Bool) (rs : List (Nat × Nat)) :=
  Capacity.slots (charge rigid) rs rs

theorem observed {rigid : Nat → Bool} {p} :
    p ∈ observations rigid refs ↔ p ∈ refs := by
  rw [← List.count_pos_iff,← List.count_pos_iff,observations,Capacity.slots_count]
  split <;> omega

-- Only the lexical variables need be distinct. Repeated observations
-- of the same pair are preserved exactly when the family is rigid.
theorem project_observations (rigid : Nat → Bool) (refs) (nd : xs.Nodup) :
    (project (observations rigid refs) xs).Perm (observations rigid (project refs xs)) := by
  apply List.perm_iff_count.mpr
  rintro ⟨k,i⟩
  by_cases present : i ∈ xs
  · obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp present
    rw [project_count nd read,observations,observations,Capacity.slots_count,Capacity.slots_count,
      project_count nd read]
    rfl
  · have absent (ds : List (Nat × Nat)) : (project ds xs).count (k,i) = 0 :=
      List.count_eq_zero_of_not_mem (fun h => present (projected h).2)
    rw [absent,observations,Capacity.slots_count,absent]
    simp

-- The cheaper test can identify two slots only if their full
-- multiplicities also agree. Otherwise ordinary search must retain
-- orders whose inputs need different argument plans.
def regular (k : Nat) (view refs : List (Nat × Nat)) : Bool :=
  if view = refs then true else
    let pairs := (List.range k).map fun i => (profile view i,profile refs i)
    pairs.all fun a => pairs.all fun b => a.1 != b.1 || a.2 == b.2

private theorem regular_eq {k view refs i j} (ok : regular k view refs)
    (li : i < k) (lj : j < k) (eq : profile view i = profile view j) :
    profile refs i = profile refs j := by
  let f := fun i => (profile view i,profile refs i)
  have left := List.mem_map_of_mem (f:=f) (List.mem_range.mpr li)
  have right := List.mem_map_of_mem (f:=f) (List.mem_range.mpr lj)
  by_cases same : view = refs
  · exact same ▸ eq
  rw [regular,if_neg same] at ok
  have check := List.all_eq_true.mp (List.all_eq_true.mp ok _ left) _ right
  simpa [f,eq] using check

private theorem whole {view} (ok : regular xs.length view refs) (nd : xs.Nodup)
    (order : xs.Perm ys) (seen : (project view xs).Perm (project view ys)) :
    (project refs xs).Perm (project refs ys) := by
  have classes := (profile_iff nd order).mp seen
  apply (profile_iff nd order).mpr
  apply List.ext_getElem (by simpa using order.length_eq)
  intro i l r
  have left := List.getElem?_eq_getElem (show i < xs.length by simpa using l)
  have right := List.getElem?_eq_getElem (show i < ys.length by simpa using r)
  obtain ⟨j,other⟩ := List.mem_iff_getElem?.mp (order.mem_iff.mpr (List.mem_of_getElem? right))
  have eq := congrArg (fun rs => rs[i]?) classes
  simp only [List.getElem?_map,left,right,Option.map_some,Option.some.injEq] at eq
  rw [List.getElem_map,List.getElem_map,profile_slot nd left,profile_slot nd other]
  rw [profile_slot nd left,profile_slot nd other] at eq
  exact regular_eq ok (by simpa using l) (List.getElem?_eq_some_iff.mp other).choose eq

-- At full observation arity every eligible distinct tuple is a
-- rearrangement of the original tuple with the same actual ports.
-- The converse makes the ordinary application readback reusable.
theorem supported_iff {rigid : Nat → Bool} {stock exposed}
    (nd : xs.Nodup) (distinct : ys.Nodup) (size : xs.length = ys.length)
    (valid : ∀ r ∈ refs, r.2 < xs.length)
    (covered : ∀ i < xs.length, i ∈ refs.map Prod.snd)
    (ok : regular xs.length (observations rigid refs) refs)
    (seen : (project (observations rigid refs) xs).Perm
      (Capacity.slots (charge rigid) stock exposed)) :
    Capacity.Supports (charge rigid) stock exposed (project refs ys) ↔
      xs.Perm ys ∧ (project refs xs).Perm (project refs ys) := by
  have bounded : ∀ r ∈ observations rigid refs, r.2 < xs.length :=
    fun r mem => valid r (observed.mp mem)
  have every : ∀ i < xs.length, i ∈ (observations rigid refs).map Prod.snd := by
    intro i hi
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (covered i hi)
    exact List.mem_map.mpr ⟨r,observed.mpr hr,eq⟩
  have left := project_observations rigid refs nd
  have right := project_observations rigid refs distinct
  have length : (observations rigid (project refs ys)).length =
      (Capacity.slots (charge rigid) stock exposed).length := by
    rw [← right.length_eq,← seen.length_eq,Markers.length bounded]
    exact Markers.length (by rwa [← size])
  rw [Capacity.saturated _ _ _ _ length]
  constructor
  · intro hit
    have equal := seen.trans (right.trans hit).symm
    have order := support every nd size equal
    exact ⟨order,whole ok nd order equal⟩
  · rintro ⟨_,perm⟩
    refine List.Perm.trans ?_ (left.symm.trans seen)
    apply List.perm_iff_count.mpr
    intro r
    rw [observations,Capacity.slots_count,Capacity.slots_count,perm.count_eq]

-- Compare incidence at each distinct lexical name before committing
-- to a residual payload. Equal totals alone do not identify which
-- marker families are attached to the same slot.
def classes (rs : List (Nat × Nat)) :=
  (rs.map Prod.snd).eraseDups.map (profile rs)

private theorem class_order {rest}
    (nd : xs.Nodup) (all : ∀ i < xs.length, i ∈ refs.map Prod.snd)
    (ok : rest.Perm (project refs xs)) :
    (List.range xs.length |>.map (profile refs)).Perm (classes rest) := by
  have same : (rest.map Prod.snd).eraseDups.Perm xs := by
    apply List.perm_iff_count.mpr
    intro i
    have coord : i ∈ rest.map Prod.snd ↔ i ∈ xs :=
      (ok.map Prod.snd).mem_iff.trans (coordinates all)
    simp only [(Permutation.nodup_eraseDups _).count,nd.count,Permutation.mem_eraseDups,coord]
  have eq : xs.map (profile rest) = (List.range xs.length).map (profile refs) := by
    rw [← through nd]
    exact List.map_inj_left.mpr fun i _ => profile_eq ok i
  rw [← eq]
  exact same.symm.map _

-- If the observed family also ranges over the rigid inventory,
-- all its occurrences draw copies of one and the same type. The
-- residual multiplicities and profile test therefore lose no order.
theorem leftover_iff {stock : List (Nat × Nat)} {r} {n : Nat}
    (nd : xs.Nodup) (all : ∀ i < xs.length, i ∈ refs.map Prod.snd)
    (positive : 0 < n) :
    stock.Perm (List.replicate n r ++ project refs xs) ↔
      r ∈ stock.eraseDups ∧ n ≤ stock.count r ∧
      let remaining := Capacity.remainder stock (List.replicate n r)
      ((List.range xs.length).map (profile refs)).Perm (classes remaining) ∧
      remaining.Perm (project refs xs) := by
  have rest (enough : n ≤ stock.count r) := Capacity.remainder_iff
    (fun a => List.Sublist.count_le a (List.replicate_sublist_iff.mpr enough)) (project refs xs)
  constructor
  · intro ok
    have enough : n ≤ stock.count r := by
      rw [ok.count_eq,List.count_append,List.count_replicate_self]
      omega
    have remaining := (rest enough).mpr ok
    exact ⟨Permutation.mem_eraseDups.mpr (List.count_pos_iff.mp (Nat.lt_of_lt_of_le positive enough)),
      enough,class_order nd all remaining,remaining⟩
  · rintro ⟨_,enough,_,kept⟩
    exact (rest enough).mp kept

#print axioms leftover_iff

-- A flexible key can be observed twice from one lexical example.
-- Exchanging equal observations is safe only in the first layout.
#guard regular 2 [(7,0),(7,1)] [(7,0),(7,1),(7,0),(7,1)]
#guard !(regular 2 [(7,0),(7,1)] [(7,0),(7,1),(7,0)])

#print axioms observed
#print axioms project_observations
#print axioms supported_iff
#print axioms profile_count
#print axioms profile_slot
#print axioms project_count
#print axioms profile_iff
end No.Pattern.Markers
