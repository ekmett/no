import Separator

/- Branch images arrive in arbitrary order. Each is a closed interval.
   Overlaps coalesce, while consecutive disjoint intervals stay separate.
   The choice among equal lower endpoints is immaterial. -/
namespace No.Separator.ProjectionUnion

private def push (rev : List Interval) (i : Interval) : List Interval :=
  if i.hi < i.lo then rev else
    match rev with
    | [] => [i]
    | r :: rs =>
      if i.lo ≤ r.hi then ⟨r.lo,max r.hi i.hi⟩ :: rs
      else i :: r :: rs

def runs (sorted : List Interval) : List Interval := (sorted.foldl push []).reverse

private def le (i j : Interval) := decide (i.lo ≤ j.lo)

def unite (xs : List Interval) : List Interval := runs (xs.mergeSort le)

private theorem sorted (xs : List Interval) :
    (xs.mergeSort le).Pairwise (fun a b => a.lo ≤ b.lo) := by
  simpa [le] using List.sorted_mergeSort (le:=le)
    (fun a b c => by simp [le]; omega) (fun a b => by simp [le]; omega) xs

private def Good (rev : List Interval) :=
  (∀ i ∈ rev, i.lo ≤ i.hi) ∧ rev.Pairwise (fun i j => j.hi < i.lo)

private theorem cons_iff (i : Interval) (is : List Interval) (x : Nat) :
    covered (i :: is) x ↔ i.has x ∨ covered is x := by
  simp [covered]

private theorem push_ok {rev : List Interval} {i : Interval}
    (good : Good rev) (before : ∀ j ∈ rev, j.lo ≤ i.lo) :
    Good (push rev i) ∧ (∀ j ∈ push rev i, j.lo ≤ i.lo) ∧
      ∀ x, covered (push rev i) x ↔ covered rev x ∨ i.has x := by
  unfold push
  split
  · refine ⟨good,before,fun x => ?_⟩
    exact ⟨Or.inl,fun h => h.elim id (fun hit => False.elim (by unfold Interval.has at hit; omega))⟩
  cases rev with
  | nil =>
    simp [Good,covered,Interval.has]
    omega
  | cons r rs =>
    obtain ⟨valid,order⟩ := good
    obtain ⟨validR,validT⟩ := List.forall_mem_cons.mp valid
    obtain ⟨gap,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨early,rest⟩ := List.forall_mem_cons.mp before
    dsimp only
    split
    · refine ⟨⟨List.forall_mem_cons.mpr ⟨?_,validT⟩,
        List.pairwise_cons.mpr ⟨gap,sorted⟩⟩,List.forall_mem_cons.mpr ⟨early,rest⟩,?_⟩
      · dsimp; omega
      · intro x
        rw [cons_iff,cons_iff,or_right_comm]
        exact or_congr (by simp only [Interval.has]; omega) Iff.rfl
    · exact ⟨⟨List.forall_mem_cons.mpr ⟨by omega,valid⟩,
        List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
          ⟨by omega,fun j hj => by have := gap j hj; omega⟩,order⟩⟩,
        List.forall_mem_cons.mpr ⟨Nat.le_refl _,before⟩,
        fun x => (cons_iff i (r :: rs) x).trans or_comm⟩

private theorem scan {xs rev : List Interval} (good : Good rev)
    (before : ∀ j ∈ rev, ∀ i ∈ xs, j.lo ≤ i.lo)
    (order : xs.Pairwise (fun a b => a.lo ≤ b.lo)) :
    Good (xs.foldl push rev) ∧
      ∀ x, covered (xs.foldl push rev) x ↔ covered rev x ∨ covered xs x := by
  induction xs generalizing rev with
  | nil => exact ⟨good,by simp [covered]⟩
  | cons i xs ih =>
    obtain ⟨early,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨valid,last,exact⟩ := push_ok good (fun j h => before j h i List.mem_cons_self)
    obtain ⟨done,cover⟩ := ih valid
      (fun j h r hr => Nat.le_trans (last j h) (early r hr)) sorted
    refine ⟨done,fun x => ?_⟩
    rw [List.foldl_cons,cover,exact,cons_iff,or_assoc]

theorem runs_iff (sorted : List Interval)
    (order : sorted.Pairwise (fun a b => a.lo ≤ b.lo)) (x : Nat) :
    covered (runs sorted) x ↔ covered sorted x := by
  simpa [runs,covered] using (scan (rev:=[]) (by simp [Good]) (by simp) order).2 x

theorem runs_ordered (sorted : List Interval)
    (order : sorted.Pairwise (fun a b => a.lo ≤ b.lo)) :
    (runs sorted).Pairwise (fun a b => a.hi < b.lo) :=
  List.pairwise_reverse.mpr (scan (rev:=[]) (by simp [Good]) (by simp) order).1.2

theorem runs_valid (sorted : List Interval)
    (order : sorted.Pairwise (fun a b => a.lo ≤ b.lo)) :
    ∀ i ∈ runs sorted, i.lo ≤ i.hi := by
  simpa [runs] using (scan (rev:=[]) (by simp [Good]) (by simp) order).1.1

theorem runs_length (xs : List Interval) : (runs xs).length ≤ xs.length := by
  have bound (ys rev : List Interval) :
      (ys.foldl push rev).length ≤ rev.length + ys.length := by
    induction ys generalizing rev with
    | nil => simp
    | cons i ys ih =>
      have cost : (push rev i).length ≤ rev.length + 1 := by
        cases rev <;> simp only [push] <;> split <;> simp <;> split <;> simp
      have := ih (push rev i)
      rw [List.foldl_cons,List.length_cons]
      omega
  simpa [runs] using bound xs []

theorem runs_perm_iff {xs ys : List Interval} (perm : ys.Perm xs)
    (order : ys.Pairwise (fun a b => a.lo ≤ b.lo)) (x : Nat) :
    covered (runs ys) x ↔ covered xs x := by
  rw [runs_iff _ order]
  simp only [covered,perm.mem_iff]

theorem unite_iff (xs : List Interval) (x : Nat) : covered (unite xs) x ↔ covered xs x :=
  runs_perm_iff (List.mergeSort_perm xs le) (sorted xs) x

-- The Rust sort may permute equal keys. Such permutations preserve
-- even the exact list of runs, including adjacency boundaries.
private theorem tie {a b : Interval} (same : a.lo = b.lo) (rev : List Interval) :
    push (push rev a) b = push (push rev b) a := by
  by_cases emptyA : a.hi < a.lo
  · simp only [push,if_pos emptyA]
  by_cases emptyB : b.hi < b.lo
  · simp only [push,if_pos emptyB]
  have hitA : b.lo ≤ a.hi := by omega
  have hitB : a.lo ≤ b.hi := by omega
  cases rev with
  | nil =>
    simp only [push,if_neg emptyA,if_neg emptyB,if_pos hitA,if_pos hitB]
    rw [same,Nat.max_comm a.hi b.hi]
  | cons r rs =>
    by_cases overlap : a.lo ≤ r.hi
    · have other : b.lo ≤ r.hi := by omega
      have withinA : a.lo ≤ max r.hi b.hi := by omega
      have withinB : b.lo ≤ max r.hi a.hi := by omega
      simp only [push,if_neg emptyA,if_neg emptyB,if_pos overlap,if_pos other,
        if_pos withinA,if_pos withinB]
      rw [Nat.max_assoc,Nat.max_assoc,Nat.max_comm a.hi b.hi]
    · have other : ¬ b.lo ≤ r.hi := by omega
      simp only [push,if_neg emptyA,if_neg emptyB,if_neg overlap,if_neg other,
        if_pos hitA,if_pos hitB]
      rw [same,Nat.max_comm a.hi b.hi]

private theorem same_fold {xs ys : List Interval} (perm : xs.Perm ys)
    (left : xs.Pairwise (fun a b => a.lo ≤ b.lo))
    (right : ys.Pairwise (fun a b => a.lo ≤ b.lo)) (rev : List Interval) :
    xs.foldl push rev = ys.foldl push rev := by
  induction xs generalizing ys rev with
  | nil =>
    have h : ys = [] := by simpa using perm.symm
    rw [h]
  | cons a xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp List.mem_cons_self)
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp left
    obtain ⟨front,tail,apart⟩ := List.pairwise_append.mp right
    have perm' : xs.Perm (l++r) := (perm.trans List.perm_middle).cons_inv
    have order : (l++r).Pairwise (fun a b => a.lo ≤ b.lo) := by
      refine List.pairwise_append.mpr ⟨front,(List.pairwise_cons.mp tail).2,?_⟩
      exact fun u hu v hv => apart u hu v (List.mem_cons_of_mem _ hv)
    have eq : ∀ i ∈ a::l, i.lo = a.lo := by
      refine List.forall_mem_cons.mpr ⟨rfl,fun i h => ?_⟩
      exact Nat.le_antisymm (apart i h a List.mem_cons_self)
        (first i (perm'.mem_iff.mpr (List.mem_append_left _ h)))
    have rotate : (a::l).foldl push rev = (l++[a]).foldl push rev := by
      apply List.Perm.foldl_eq' (List.perm_append_comm (l₁:=[a]) (l₂:=l))
      exact fun i hi j hj => tie ((eq i hi).trans (eq j hj).symm)
    rw [List.foldl_cons,ih perm' rest order,List.foldl_append,
      List.append_cons,List.foldl_append,← rotate,List.foldl_cons]

theorem runs_eq_unite {xs ys : List Interval} (perm : ys.Perm xs)
    (order : ys.Pairwise (fun a b => a.lo ≤ b.lo)) : runs ys = unite xs := by
  unfold unite runs
  rw [same_fold (perm.trans (List.mergeSort_perm xs le).symm) order (sorted xs)]

-- Reversed and repeated entries vanish, the common endpoint joins
-- two cells, and the consecutive singleton stays separate.
#guard (unite [⟨4,7⟩,⟨8,8⟩,⟨4,3⟩,⟨0,4⟩,⟨4,5⟩,⟨8,8⟩]).map
  (fun s => (s.lo,s.hi)) == [(0,7),(8,8)]

-- Current candidates are sorted by the caller. A high endpoint passed
-- by one candidate can never contribute to any later candidate.
def selects (images : List Interval) (x : Nat) :=
  images.any fun i => decide (i.lo ≤ x ∧ x ≤ i.hi)

theorem selects_iff {images x} : selects images x ↔ covered images x := by
  simp [selects,covered,Interval.has]

structure Selection where
  kept : List Nat
  visits : Nat

def retain : List Nat → List Interval → Selection
  | [],_ => ⟨[],0⟩
  | xs,[] => ⟨[],xs.length⟩
  | x::xs,a::as =>
    if a.hi < x then
      let tail := retain (x::xs) as
      ⟨tail.kept,tail.visits+1⟩
    else
      let tail := retain xs (a::as)
      ⟨if a.lo ≤ x then x::tail.kept else tail.kept,tail.visits+1⟩
termination_by xs ys => xs.length + ys.length

theorem retain_ok {xs : List Nat} {ys : List Interval} (asc : xs.Pairwise (· ≤ ·))
    (disjoint : ys.Pairwise (fun a b => a.hi < b.lo)) :
    (retain xs ys).kept = xs.filter (selects ys) ∧
    (retain xs ys).visits ≤ xs.length + ys.length := by
  fun_induction retain xs ys
  · simp
  · simp [selects]
  · rename_i x xs a as late tail ih
    obtain ⟨same,cost⟩ := ih asc (List.pairwise_cons.mp disjoint).2
    refine ⟨same.trans (List.filter_congr ?_),?_⟩
    · intro y hit
      have big : x ≤ y := by
        rcases List.mem_cons.mp hit with rfl|later
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp asc).1 y later
      simp [selects,Nat.not_le_of_gt (Nat.lt_of_lt_of_le late big)]
    · dsimp only [tail]
      simp only [List.length_cons] at cost ⊢
      omega
  · rename_i x xs a as early tail ih
    obtain ⟨same,cost⟩ := ih (List.pairwise_cons.mp asc).2 disjoint
    have now : selects (a::as) x = decide (a.lo ≤ x) := by
      apply Bool.eq_iff_iff.mpr
      rw [selects_iff,decide_eq_true_eq]
      constructor
      · rintro ⟨i,hit,lo,hi⟩
        rcases List.mem_cons.mp hit with rfl|later
        · exact lo
        have passed := (List.pairwise_cons.mp disjoint).1 i later
        omega
      · intro ok
        exact ⟨a,List.mem_cons_self,ok,Nat.le_of_not_gt early⟩
    constructor
    · simp [List.filter_cons,now,tail,same]
    · dsimp only [tail]
      simp only [List.length_cons] at cost ⊢
      omega

-- A union of singleton runs can remove duplicates, but it cannot
-- erase a boundary between consecutive, distinct values.
private theorem fold_points {xs rev : List Interval}
    (order : xs.Pairwise fun a b => a.lo ≤ b.lo) (good : Good rev)
    (before : ∀ j ∈ rev, ∀ i ∈ xs, j.lo ≤ i.lo)
    (points : ∀ i ∈ xs, i.lo = i.hi) (old : ∀ i ∈ rev, i.lo = i.hi) :
    ∀ i ∈ xs.foldl push rev, i.lo = i.hi := by
  induction xs generalizing rev with
  | nil => exact old
  | cons i xs ih =>
    obtain ⟨early,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp points
    have le := fun j hj => before j hj i List.mem_cons_self
    obtain ⟨next,last,_⟩ := push_ok good le
    refine ih sorted next (fun j h k hk => Nat.le_trans (last j h) (early k hk)) rest ?_
    have valid : ¬ i.hi < i.lo := by omega
    cases rev with
    | nil => simp [push,one]
    | cons j js =>
      have past := le j List.mem_cons_self
      obtain ⟨point,previous⟩ := List.forall_mem_cons.mp old
      simp only [push,if_neg valid]
      split
      · exact List.forall_mem_cons.mpr ⟨by dsimp; omega,previous⟩
      · exact List.forall_mem_cons.mpr ⟨one,old⟩

theorem unite_points (xs : List Interval) (points : ∀ i ∈ xs, i.lo = i.hi) :
    ∀ i ∈ unite xs, i.lo = i.hi := by
  have h := fold_points (rev:=[]) (sorted xs) (by simp [Good]) (by simp)
    (fun i hi => points i (List.mem_mergeSort.mp hi)) (by simp)
  simpa [unite,runs] using h

theorem unite_ordered (xs : List Interval) : (unite xs).Pairwise fun i j => i.hi < j.lo :=
  runs_ordered _ (sorted xs)

theorem unite_length (xs : List Interval) : (unite xs).length ≤ xs.length := by
  simpa [unite] using runs_length (xs.mergeSort le)

#print axioms unite_points
#print axioms unite_ordered
#print axioms unite_length
#print axioms runs_iff
#print axioms runs_eq_unite
#print axioms runs_length
#print axioms runs_ordered
#print axioms runs_valid
#print axioms runs_perm_iff
#print axioms unite_iff
#print axioms retain_ok
end No.Separator.ProjectionUnion
