import Relative

/- Distinct lexical positions in one exchangeable group. The digits
   index the remaining positions, regardless of the magnitude or order
   of those positions in the source. Only the proof needs a supply. -/
namespace No.Pattern.OrderCode
open ChoiceTape (Within)
open Permutation (Matches)

private def labels (xs : List Nat) := List.replicate xs.length ()

def bases (xs : List Nat) := (List.range xs.length).reverse.map Nat.succ
def select (xs cs : List Nat) := Relative.select (labels xs) xs cs
def rank (xs ys : List Nat) := Relative.rank (labels xs) xs ys

private theorem positions (n : Nat) :
    Permutation.positions (List.replicate n ()) () = List.range n := by
  unfold Permutation.positions
  simp only [List.length_replicate]
  apply List.filter_eq_self.mpr
  intro j mem
  simp [List.mem_range.mp mem]

theorem bases_nil : bases [] = [] := rfl

theorem bases_cons (x : Nat) (xs : List Nat) :
    bases (x::xs) = (xs.length+1) :: bases xs := by
  simp [bases,List.range_succ]

private theorem relative (xs : List Nat) :
    Relative.bases (labels xs) = bases xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have slots := positions (xs.length+1)
    rw [List.replicate_succ] at slots
    rw [bases_cons,← ih]
    simp only [labels,List.length_cons,List.replicate_succ,Relative.bases,slots,List.length_range]

private theorem reads {xs : List Nat} {n : Nat} (bound : xs.sum ≤ n) :
    Matches (List.replicate (n+1) ()) (labels xs) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.sum_cons] at bound
    rw [labels,List.length_cons,List.replicate_succ]
    exact .cons (by simp [show x < n+1 by omega]) (ih (by omega))

variable {xs ys cs : List Nat}

theorem run (nd : xs.Nodup) (valid : Within (bases xs) cs) :
    xs.Perm (select xs cs) ∧ rank xs (select xs cs) = some cs := by
  rw [← relative] at valid
  exact (Relative.run (reads (Nat.le_refl _)) nd valid).2

theorem complete (nd : xs.Nodup) (perm : xs.Perm ys) :
    ∃ cs, Within (bases xs) cs ∧ select xs cs = ys := by
  have right := reads (xs:=ys) (n:=xs.sum+ys.sum) (by omega)
  unfold labels at right
  rw [← perm.length_eq] at right
  rw [← relative]
  exact Relative.complete (reads (by omega)) right nd perm

theorem rank_iff (nd : xs.Nodup) :
    rank xs ys = some cs ↔ Within (bases xs) cs ∧ select xs cs = ys := by
  rw [← relative]
  exact Relative.rank_iff (reads (Nat.le_refl _)) nd

theorem rankable (nd : xs.Nodup) : (rank xs ys).isSome ↔ xs.Perm ys := by
  simp only [Option.isSome_iff_exists,rank_iff nd]
  constructor
  · rintro ⟨cs,h,rfl⟩
    exact (run nd h).1
  · exact complete nd

theorem length (xs : List Nat) : (bases xs).length = xs.length := by
  simp [bases]

-- The final remaining position is forced. Its digit reads zero and
-- occupies no word or arithmetic gate in the symbolic choice block.
theorem variables (xs : List Nat) : ChoiceTape.variableCount (bases xs) = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [bases_cons]
    cases xs with
    | nil => rfl
    | cons y ys =>
      unfold ChoiceTape.variableCount at ih ⊢
      simp [ih]

theorem cost {i : Nat} {b : ChoiceTape.Block} (ok : ChoiceTape.build (bases xs) i = some b) :
    b.slots.length = 3 * (xs.length - 1) ∧ b.gates.length = xs.length - 1 := by
  simpa only [variables] using ChoiceTape.cost ok

#guard bases [8,3,42] == [3,2,1]
#guard rank [8,3,42] [42,8,3] == some [2,1,0]
#guard (rank [8,3,42] [42,8,42]).isNone
#guard (rank [8,3,42] [42,8,4]).isNone

#print axioms run
#print axioms complete
#print axioms rank_iff
#print axioms rankable
#print axioms cost
end No.Pattern.OrderCode
