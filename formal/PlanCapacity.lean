import PlanCounts

/- Keep multiplicities while narrowing the resources available to a
   premise. Labels can repeat. The original supply still determines
   which actual addresses may realize each demand. -/
namespace No.PlanTree.Capacity
variable {α : Type} [DecidableEq α]

-- Reserve one copy at a time. Overdrafts saturate at zero.
def remove (available spent : List α) : List α :=
  spent.foldl List.erase available

theorem remove_sublist (available spent : List α) :
    (remove available spent).Sublist available := by
  induction spent generalizing available with
  | nil => exact .refl _
  | cons a _ ih => exact (ih (available.erase a)).trans List.erase_sublist

theorem remove_count (a : α) (available spent : List α) :
    (remove available spent).count a = available.count a - spent.count a := by
  induction spent generalizing available with
  | nil => simp [remove]
  | cons b rest ih =>
    change (remove (available.erase b) rest).count a = _
    rw [ih,List.count_erase,List.count_cons]
    split <;> omega

theorem fits {prior sibling all : List α}
    (ok : ∀ a, sibling.count a + prior.count a ≤ all.count a) :
    ∀ a, prior.count a ≤ (remove all sibling).count a := by
  intro a
  rw [remove_count]
  have := ok a
  omega

-- Complete a sparse placement by appending the still-unused slots in
-- their original order. The chosen addresses may have any order.
omit [DecidableEq α] in
theorem completion {all demand : List α} {js}
    (reads : Permutation.Matches all demand js) (nd : js.Nodup) :
    ∃ rest, (demand ++ rest).Perm all := by
  have within : ∀ i ∈ js, i < all.length := by
    intro i hi
    have row := List.mem_map_of_mem (f:=fun j => all[j]?) hi
    rw [Permutation.matches_iff.mp reads] at row
    obtain ⟨_,_,hit⟩ := List.mem_map.mp row
    exact (List.getElem?_eq_some_iff.mp hit.symm).choose
  let missing := (List.range all.length).filter fun i => i ∉ js
  have distinct : missing.Nodup := List.Pairwise.filter _ List.nodup_range
  have covered : (js ++ missing).Perm (List.range all.length) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.count_append,nd.count,distinct.count,List.nodup_range.count]
    by_cases found : i ∈ js
    · simp [missing,found,within _ found]
    · simp [missing,found]
  have allRows : (List.range all.length).map (fun i => all[i]?) = all.map some := by
    apply List.ext_getElem (by simp)
    intro i _ bound
    simp at bound
    simp [List.getElem?_eq_getElem bound]
  have restore : (List.range all.length).filterMap (fun i => all[i]?) = all := by
    simpa [List.filterMap_map] using congrArg (List.filterMap id) allRows
  have picked : js.filterMap (fun i => all[i]?) = demand := by
    simpa [List.filterMap_map] using congrArg (List.filterMap id) (Permutation.matches_iff.mp reads)
  have perm := covered.filterMap (fun i => all[i]?)
  rw [List.filterMap_append,picked,restore] at perm
  exact ⟨_,perm⟩

-- Recover the multiplicity bound from the actual addresses of
-- disjoint captures, even when the same label occurs on both sides.
theorem fits_placement {prior sibling all : List α} {js ks}
    (p : Permutation.Matches all prior js) (s : Permutation.Matches all sibling ks)
    (nd : (js ++ ks).Nodup) :
    ∀ a, prior.count a ≤ (remove all sibling).count a := by
  obtain ⟨_,perm⟩ := completion (p.append s) nd
  apply fits
  intro a
  have eq := perm.count_eq a
  rw [List.count_append,List.count_append] at eq
  omega

-- Match the earliest available copies and retain their relative
-- order. A second pass which finds no new deficit is a fixed point.
def meet : List α → List α → List α
  | [], _ => []
  | a::rest, remaining =>
    if a ∈ remaining then a :: meet rest (remaining.erase a) else meet rest remaining

theorem meet_sublist (before after : List α) :
    (meet before after).Sublist before := by
  induction before generalizing after with
  | nil => exact .slnil
  | cons a _ ih =>
    rw [meet]
    split
    · exact .cons₂ a (ih _)
    · exact .cons a (ih _)

theorem meet_count (a : α) (before after : List α) :
    (meet before after).count a = min (before.count a) (after.count a) := by
  induction before generalizing after with
  | nil => simp [meet]
  | cons b before ih =>
    rw [meet]
    split
    next hit =>
      have pos := List.count_pos_iff.mpr hit
      by_cases eq : b = a
      · subst b
        rw [List.count_cons_self,ih,List.count_erase_self,List.count_cons_self]
        omega
      · rw [List.count_cons_of_ne eq,ih,List.count_erase_of_ne (Ne.symm eq),
          List.count_cons_of_ne eq]
    next miss =>
      rw [ih]
      by_cases eq : b = a
      · subst b
        simp [List.count_eq_zero_of_not_mem miss]
      · rw [List.count_cons_of_ne eq]

theorem fixed (before after : List α) :
    meet before after = before ↔ ∀ a, before.count a ≤ after.count a := by
  constructor
  · intro h a
    have eq := meet_count a before after
    rw [h] at eq
    omega
  · intro le
    have same : (meet before after).Perm before :=
      List.perm_iff_count.mpr fun a => (meet_count a before after).trans (Nat.min_eq_left (le a))
    exact (meet_sublist before after).eq_of_length same.length_eq

theorem decreases (before after : List α) :
    (meet before after).length < before.length ↔ ∃ a, after.count a < before.count a := by
  constructor
  · intro smaller
    apply Classical.byContradiction
    intro none
    have same := (fixed before after).mpr fun a => Nat.le_of_not_lt fun h => none ⟨a,h⟩
    rw [same] at smaller
    exact Nat.lt_irrefl _ smaller
  · rintro ⟨a,deficit⟩
    apply Nat.lt_of_not_ge
    intro le
    have same := (meet_sublist before after).eq_of_length_le le
    exact Nat.not_le_of_lt deficit ((fixed before after).mp same a)

-- Debit multiplicities while retaining the earliest representatives
-- of each label. This preserves candidate order and assigns no address.
def remainder (supply : List α) : List α → List α
  | [] => supply
  | a::used => meet supply (remove supply (a::used))

theorem remainder_count (a : α) (supply used : List α) :
    (remainder supply used).count a = supply.count a - used.count a := by
  cases used with
  | nil => simp [remainder]
  | cons => rw [remainder,meet_count,remove_count,Nat.min_eq_right (Nat.sub_le ..)]

theorem remainder_sublist (supply used : List α) :
    (remainder supply used).Sublist supply := by
  cases used with
  | nil => exact .refl _
  | cons => exact meet_sublist ..

theorem remainder_iff {supply used : List α}
    (fits : ∀ a, used.count a ≤ supply.count a) (xs : List α) :
    (remainder supply used).Perm xs ↔ supply.Perm (used ++ xs) := by
  rw [List.perm_iff_count,List.perm_iff_count]
  apply forall_congr'
  intro a
  have := fits a
  rw [remainder_count,List.count_append]
  omega

#guard remainder [7,2,7,3,2] [7,2] == [7,2,3]

#print axioms remainder_count
#print axioms remainder_sublist
#print axioms remainder_iff

#print axioms remove_sublist
#print axioms remove_count
#print axioms fits
#print axioms completion
#print axioms fits_placement
#print axioms meet_sublist
#print axioms meet_count
#print axioms fixed
#print axioms decreases
end No.PlanTree.Capacity
