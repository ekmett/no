import LFExactCover
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

/- Scan only the listed incidences, using the caller's column numbers.
   The maps are lookup tables. The caller's order resolves every tie
   and determines the surviving row and column order. -/
namespace No.LFRelative.ExactCover
set_option autoImplicit false
open Std (HashMap HashSet)

private abbrev Counts := HashMap Nat Nat

private def add (m : Counts) (i : Nat) : Counts :=
  m.alter i fun v => some (v.getD 0 + 1)

private def tally (n : Nat) (m : Counts) (r : Row) :=
  (r.cols n).foldl add m

private def prefer (m : Counts) (best : Nat × Nat) (i : Nat) :=
  let count := m.getD i 0
  if count < best.2 then (i,count) else best

def pivot (n : Nat) (cols : List Nat) (rows : List Row) : Nat :=
  match cols with
  | [] => 0
  | x::xs =>
    let m := rows.foldl (tally n) ∅
    (xs.foldl (prefer m) (x,m.getD x 0)).1

def remove (n : Nat) (r : Row) (cols : List Nat) (rows : List Row) :
    List Nat × List Row :=
  let blocked := HashSet.ofList (r.cols n)
  (cols.filter (fun k => !blocked.contains k),
    rows.filter (fun a => !(a.cols n).any blocked.contains))

private def allowed (live : HashSet Nat) : List Nat → HashSet Nat → Bool
  | [],_ => true
  | i::xs,seen =>
    if live.contains i && !seen.contains i then allowed live xs (seen.insert i)
    else false

def clean (n : Nat) (cols : List Nat) (rows : List Row) : List Row :=
  let live := HashSet.ofList cols
  rows.filter fun r => allowed live (r.cols n) ∅

private theorem least (m : Counts) (x : Nat) (xs : List Nat) :
    let i := (xs.foldl (prefer m) (x,m.getD x 0)).1
    i ∈ x::xs ∧ ∀ j ∈ x::xs, m.getD i 0 ≤ m.getD j 0 := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,prefer]
    dsimp only
    split
    · rename_i less
      obtain ⟨mem,lower⟩ := ih y
      exact ⟨List.mem_cons_of_mem _ mem,List.forall_mem_cons.mpr
        ⟨Nat.le_trans (lower _ List.mem_cons_self) (Nat.le_of_lt less),lower⟩⟩
    · rename_i skip
      obtain ⟨mem,lower⟩ := ih x
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp lower
      exact ⟨List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (List.mem_cons_of_mem _)),
        List.forall_mem_cons.mpr ⟨first,List.forall_mem_cons.mpr
          ⟨Nat.le_trans first (Nat.le_of_not_gt skip),rest⟩⟩⟩

variable (n : Nat) {cols : List Nat}

theorem pivot_mem (ne : cols ≠ []) (rows : List Row) : pivot n cols rows ∈ cols := by
  cases cols with
  | nil => contradiction
  | cons x xs => exact (least (rows.foldl (tally n) ∅) x xs).1

theorem remove_eq (r : Row) (cols : List Nat) (rows : List Row) :
    remove n r cols rows =
      (cols.filter (fun k => decide (k ∉ r.cols n)),
       rows.filter (fun a => decide (∀ i ∈ a.cols n, i ∉ r.cols n))) := by
  unfold remove
  dsimp only
  apply Prod.ext
  · apply List.filter_congr
    intro k _
    simp
  · apply List.filter_congr
    intro a _
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true',List.any_eq_false,HashSet.contains_iff_mem,
      HashSet.mem_ofList,List.contains_iff_mem,decide_eq_true_eq]

private theorem allowed_iff (live : HashSet Nat) (xs : List Nat) (seen : HashSet Nat) :
    allowed live xs seen ↔ xs.Nodup ∧ ∀ i ∈ xs, i ∈ live ∧ i ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [allowed]
  | cons x xs ih =>
    rw [allowed]
    split
    · rename_i yes
      rw [ih]
      simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,HashSet.contains_iff_mem] at yes
      simp only [List.nodup_cons,List.forall_mem_cons,HashSet.mem_insert,beq_iff_eq]
      grind
    · rename_i no
      simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,HashSet.contains_iff_mem] at no
      rw [List.forall_mem_cons]
      grind

-- Filtering leaves every surviving choice ordinal and position intact.
theorem clean_eq (cols : List Nat) (rows : List Row) :
    clean n cols rows =
      rows.filter (fun r => decide ((r.cols n).Nodup ∧ r.cols n ⊆ cols)) := by
  apply List.filter_congr
  intro r _
  rw [Bool.eq_iff_iff,decide_eq_true_eq,allowed_iff]
  simp only [HashSet.mem_ofList,List.contains_iff_mem,HashSet.not_mem_empty,
    not_false_eq_true,and_true]
  rfl

theorem clean_mem {rows : List Row} {r : Row} :
    r ∈ clean n cols rows ↔ r ∈ rows ∧ (r.cols n).Nodup ∧ r.cols n ⊆ cols := by
  rw [clean_eq,List.mem_filter,decide_eq_true_eq]

private theorem add_all (m : Counts) (xs : List Nat) (i : Nat) :
    (xs.foldl add m).getD i 0 = m.getD i 0 + xs.count i := by
  induction xs generalizing m with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons,ih,add,HashMap.getD_alter,List.count_cons]
    by_cases same : j = i
    · subst j
      simp [HashMap.getD_eq_getD_getElem?]
      omega
    · simp [same]

private theorem totals (rows : List Row) (m : Counts) (i : Nat) :
    (rows.foldl (tally n) m).getD i 0 =
      m.getD i 0 + (rows.flatMap (Row.cols n)).count i := by
  induction rows generalizing m with
  | nil => simp
  | cons r rows ih =>
    rw [List.foldl_cons,ih,tally,add_all,List.flatMap_cons,List.count_append,Nat.add_assoc]

-- This bound holds even before cleaning, where duplicated occurrences
-- count separately. Missing columns have count zero and win over
-- every nonempty column.
theorem pivot_min (ne : cols ≠ []) (rows : List Row) (i : Nat) (mem : i ∈ cols) :
    (rows.flatMap (Row.cols n)).count (pivot n cols rows) ≤
      (rows.flatMap (Row.cols n)).count i := by
  cases cols with
  | nil => contradiction
  | cons x xs =>
    have lower := (least (rows.foldl (tally n) ∅) x xs).2 i mem
    simpa only [totals,HashMap.getD_empty,Nat.zero_add,pivot] using lower

private theorem hits {rows : List Row} (ok : ∀ r ∈ rows, (r.cols n).Nodup) (i : Nat) :
    (rows.flatMap (Row.cols n)).count i =
      (rows.filter fun r => (r.cols n).contains i).length := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    obtain ⟨nd,tail⟩ := List.forall_mem_cons.mp ok
    have lim := List.nodup_iff_count.mp nd i
    rw [List.flatMap_cons,List.count_append,ih tail,List.filter_cons]
    by_cases h : i ∈ r.cols n
    · have pos := List.count_pos_iff.mpr h
      rw [if_pos (List.contains_iff_mem.mpr h),List.length_cons]
      omega
    · simp [List.count_eq_zero_of_not_mem h,h]

-- Clean rows have exactly one incidence per candidate at this column.
theorem pivot_fewest (ne : cols ≠ []) {rows : List Row}
    (ok : ∀ r ∈ rows, (r.cols n).Nodup) (i : Nat) (mem : i ∈ cols) :
    (rows.filter fun r => (r.cols n).contains (pivot n cols rows)).length ≤
      (rows.filter fun r => (r.cols n).contains i).length := by
  rw [← hits n ok,← hits n ok]
  exact pivot_min n ne rows i mem

-- A linear list oracle gives the very same pivot, down to ties.
-- It appears only in this theorem, never in the executable search.
theorem pivot_order {rows : List Row} (ok : ∀ r ∈ rows, (r.cols n).Nodup)
    (x : Nat) (xs : List Nat) :
    let count := fun i => (rows.filter (fun r => (r.cols n).contains i)).length
    pivot n (x::xs) rows =
      (xs.foldl (fun best i => if count i < best.2 then (i,count i) else best) (x,count x)).1 := by
  intro count
  let m := rows.foldl (tally n) ∅
  have eq (i : Nat) : m.getD i 0 = count i := by
    simp only [m,totals,HashMap.getD_empty,Nat.zero_add,hits n ok,count]
  have step : prefer m =
      (fun best i => if count i < best.2 then (i,count i) else best) := by
    funext best i
    rw [prefer,eq]
  change (xs.foldl (prefer m) (x,m.getD x 0)).1 = _
  rw [eq,step]

-- The remaining positions need not be consecutive. A dead column
-- beats a singleton, and equal minima retain the initial order.
#guard pivot 10 [12,3,7] [⟨2,8,[3]⟩] = 7
#guard pivot 10 [12,3] [⟨2,8,[3]⟩] = 12
#guard pivot 10 [3,12] [⟨2,8,[3]⟩] = 3
#guard clean 10 [12,3,7] [⟨2,0,[3,3]⟩,⟨2,4,[7]⟩,⟨2,8,[0]⟩] = [⟨2,4,[7]⟩]
#guard remove 10 ⟨2,4,[7]⟩ [3,12,7,9,14]
  [⟨4,3,[9]⟩,⟨4,5,[7]⟩,⟨2,7,[3]⟩] = ([3,9,14],[⟨4,3,[9]⟩])

#print axioms pivot_mem
#print axioms pivot_min
#print axioms pivot_fewest
#print axioms pivot_order
#print axioms clean_eq
#print axioms clean_mem
#print axioms remove_eq
end No.LFRelative.ExactCover
