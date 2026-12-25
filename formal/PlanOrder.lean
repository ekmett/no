import Relative

/- Lexical indices can exchange positions only inside their observed
   profile. The positions may be sparse and profiles may repeat. Only
   the erased proof needs to materialize a supply of labels. -/
namespace No.Pattern.OrderCode
open ChoiceTape (Within)
open Permutation (Matches)

def bases (profile : Nat → List Nat) (xs : List Nat) :=
  Relative.bases (xs.map profile)

def select (profile : Nat → List Nat) (xs cs : List Nat) :=
  Relative.select (xs.map profile) xs cs

def rank (profile : Nat → List Nat) (xs ys : List Nat) :=
  Relative.rank (xs.map profile) xs ys

variable {profile : Nat → List Nat} {xs ys cs : List Nat}

private theorem reads (profile : Nat → List Nat) {n : Nat} (bound : xs.sum ≤ n) :
    Matches ((List.range (n+1)).map profile) (xs.map profile) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.sum_cons] at bound
    exact .cons (by simp [show x < n+1 by omega]) (ih (by omega))

private theorem unique {supply a b : List (List Nat)}
    (left : Matches supply a xs) (right : Matches supply b xs) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons hit _ ih =>
    cases right with
    | cons next tail =>
      rw [hit] at next
      cases next
      rw [ih tail]

theorem run (nd : xs.Nodup) (valid : Within (bases profile xs) cs) :
    (xs.Perm (select profile xs cs) ∧
      xs.map profile = (select profile xs cs).map profile) ∧
    rank profile xs (select profile xs cs) = some cs := by
  let n := xs.sum + (select profile xs cs).sum
  obtain ⟨chosen,perm,back⟩ := Relative.run
    (reads profile (xs:=xs) (n:=n) (by unfold n; omega)) nd valid
  exact ⟨⟨perm,unique chosen
    (reads profile (xs:=select profile xs cs) (by unfold n; omega))⟩,back⟩

theorem complete (nd : xs.Nodup)
    (pair : xs.Perm ys ∧ xs.map profile = ys.map profile) :
    ∃ cs, Within (bases profile xs) cs ∧ select profile xs cs = ys := by
  have right := reads profile (xs:=ys) (n:=xs.sum+ys.sum) (by omega)
  rw [← pair.2] at right
  exact Relative.complete (reads profile (by omega)) right nd pair.1

theorem rank_iff (nd : xs.Nodup) :
    rank profile xs ys = some cs ↔
      Within (bases profile xs) cs ∧ select profile xs cs = ys :=
  Relative.rank_iff (reads profile (Nat.le_refl _)) nd

theorem rankable (nd : xs.Nodup) :
    (rank profile xs ys).isSome ↔ xs.Perm ys ∧ xs.map profile = ys.map profile := by
  simp only [Option.isSome_iff_exists,rank_iff nd]
  constructor
  · rintro ⟨cs,h,rfl⟩
    exact (run nd h).1
  · exact complete nd

theorem length (profile : Nat → List Nat) (xs : List Nat) :
    (bases profile xs).length = xs.length := by
  induction xs <;> simp_all [bases,Relative.bases]

-- A digit is free exactly when another position of its profile
-- survives. Count these in the label list before allocating any tape.
private theorem positions_count (xs : List (List Nat)) (a : List Nat) :
    (Permutation.positions xs a).length = xs.count a := by
  let read := fun (i : Nat) => xs[i]?.getD []
  have restore : (List.range xs.length).map read = xs := by
    apply List.ext_getElem (by simp)
    intro i hi hx
    simp [read,hx]
  let keep := fun x => x == a
  have index : Permutation.positions xs a =
      (List.range xs.length).filter (keep ∘ read) := by
    apply List.filter_congr
    intro i hi
    have hit := List.getElem?_eq_getElem (List.mem_range.mp hi)
    apply Bool.eq_iff_iff.mpr
    simp [read,keep,hit]
  rw [index,← List.length_map (f:=read),← List.filter_map,restore,List.count_eq_length_filter]

private theorem distinct (xs : List (List Nat)) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => exact .nil
  | cons a xs =>
    rw [List.eraseDups_cons]
    exact List.nodup_cons.mpr ⟨by simp [Permutation.mem_eraseDups],distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem forced (xs : List (List Nat)) :
    ChoiceTape.variableCount (Relative.bases xs) + xs.eraseDups.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold ChoiceTape.variableCount at ih ⊢
    rw [Relative.bases,List.countP_cons,positions_count,List.count_cons_self]
    by_cases h : a ∈ xs
    · have same : (a::xs).eraseDups.Perm xs.eraseDups := by
        apply List.perm_iff_count.mpr
        intro b
        simp only [(distinct _).count,Permutation.mem_eraseDups]
        by_cases e : b = a <;> simp [e,h]
      rw [same.length_eq]
      simp [List.count_pos_iff,h]
      omega
    · have keep : xs.filter (fun b => !(b == a)) = xs := by
        apply List.filter_eq_self.mpr
        intro b hb
        have ne : b ≠ a := by rintro rfl; contradiction
        simp [ne]
      rw [List.eraseDups_cons,keep]
      simp [List.count_pos_iff,h]
      omega

theorem variables (profile : Nat → List Nat) (xs : List Nat) :
    ChoiceTape.variableCount (bases profile xs) = xs.length - (xs.map profile).eraseDups.length := by
  have count := forced (xs.map profile)
  rw [List.length_map] at count
  unfold bases
  omega

theorem cost {i : Nat} {b : ChoiceTape.Block}
    (ok : ChoiceTape.build (bases profile xs) i = some b) :
    b.slots.length = 3 * (xs.length - (xs.map profile).eraseDups.length) ∧
    b.gates.length = xs.length - (xs.map profile).eraseDups.length := by
  simpa only [variables] using ChoiceTape.cost ok

private def signatures (i : Nat) := [i % 2]

#guard bases signatures [8,3,42,9] == [2,2,1,1]
#guard rank signatures [8,3,42,9] [42,9,8,3] == some [1,1,0,0]
#guard (rank signatures [8,3,42] [3,8,42]).isNone
#guard (rank signatures [8,3,42] [42,3,42]).isNone
#guard (rank signatures [8,3,42] [42,3,4]).isNone

#print axioms run
#print axioms complete
#print axioms rank_iff
#print axioms rankable
#print axioms cost
end No.Pattern.OrderCode
