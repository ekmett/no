import AffineSampler

/- Numeric tuple order across interleaved offset lanes. The candidate
   space can be much larger than the set left by a private predicate.
   Only the specification below lists the candidates. -/
namespace No.AffineCover.Numeric
open RankedRuns (Span)
open AnswerOrder.Axis (Point)
variable {n : Nat}

private def order (xs : List (Point n)) :=
  xs.mergeSort (fun a b => decide (tuple a ≤ tuple b))

def keys (p : Plan n) := order p.keys

theorem permutation (p : Plan n) : (keys p).Perm p.keys := List.mergeSort_perm ..

private theorem sorted (xs : List (Point n)) :
    (order xs).Pairwise (fun a b => tuple a ≤ tuple b) := by
  apply (List.sorted_mergeSort (le:=fun a b : Point n => decide (tuple a ≤ tuple b)) ?_ ?_ _).imp
  · exact fun h => of_decide_eq_true h
  · simp only [decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => List.le_total _ _

theorem ordered (p : Plan n) : ((keys p).map tuple).Pairwise (· ≤ ·) :=
  List.pairwise_map.mpr (sorted p.keys)

private abbrev Block (n : Nat) := Span × Delta n

private def blocks (p : Plan n) : List (Block n) :=
  p.lanes.flatMap fun lane => lane.runs.map fun span => (span,lane.delta)

private theorem flatten (p : Plan n) :
    p.keys = (blocks p).flatMap fun b => b.1.values.map (expand p.flip b.2) := by
  change p.lanes.flatMap (fun lane => (RankedRuns.values lane.runs).map
    (expand p.flip lane.delta)) = _
  simp only [blocks,RankedRuns.values,List.flatMap_assoc,List.flatMap_map,List.map_flatMap]

-- Every closed run contributes its intersection with the half-line
-- below x, counted in the same arbitrary-precision domain as the rank.
private def count (bs : List (Block n)) (x : Int) :=
  bs.foldl (fun total b => total + min b.1.width (x-b.1.low).toNat) 0

private theorem count_sum (bs : List (Block n)) (x : Int) :
    count bs x = (bs.map fun b => min b.1.width (x-b.1.low).toNat).sum := by
  have aux (k : Nat) : bs.foldl (fun total b => total + min b.1.width (x-b.1.low).toNat) k =
      k + (bs.map fun b => min b.1.width (x-b.1.low).toNat).sum := by
    induction bs generalizing k with
    | nil => rfl
    | cons => simp [*,Nat.add_assoc]
  simpa [count] using aux 0

private theorem range_count (a x : Int) (w : Nat) :
    ((List.range w).filter fun i : Nat => decide (a+i < x)).length = min w (x-a).toNat := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : a+w < x <;> simp [h] <;> omega

private def lower (x : Int) (k : Point n) := decide (k.1 < x)

private theorem count_eq (p : Plan n) (x : Int) :
    count (blocks p) x = ((keys p).filter (lower x)).length := by
  rw [((permutation p).filter (lower x)).length_eq,flatten,List.filter_flatMap,List.length_flatMap]
  simp only [count_sum,Span.values,List.filter_map,List.length_map,Function.comp_def,lower,
    expand_anchor,range_count]

-- Only runs containing the chosen anchor can contribute a tie. The
-- local list is bounded by the number of runs, even across huge gaps.
private def ties (flip : Signs n) (bs : List (Block n)) (x : Int) :=
  order (bs.flatMap fun b =>
    if b.1.low ≤ x ∧ x ≤ b.1.high then [expand flip b.2 x] else [])

private theorem span_tie (s : Span) (x : Int) :
    s.values.filter (fun y => decide (y = x)) =
      if s.low ≤ x ∧ x ≤ s.high then [x] else [] := by
  have nd : s.values.Nodup := by
    rw [Span.values,List.Nodup,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by omega)
  rw [List.filter_eq,List.Nodup.count nd]
  by_cases h : s.low ≤ x ∧ x ≤ s.high <;> simp [s.mem,Span.has,h]

private def tied (x : Int) (k : Point n) := decide (k.1 = x)

private theorem ties_eq (p : Plan n) (x : Int) :
    ties p.flip (blocks p) x = (keys p).filter (tied x) := by
  apply List.Perm.eq_of_sorted (le:=fun a b => tuple a ≤ tuple b)
    (fun _ _ _ _ ab ba => tuple_injective (List.le_antisymm ab ba)) (sorted _)
    ((sorted p.keys).filter _)
  apply List.Perm.trans (List.mergeSort_perm ..)
  apply List.Perm.trans _ ((permutation p).filter (tied x)).symm
  rw [flatten,List.filter_flatMap]
  apply List.Perm.of_eq
  congr 1
  funext b
  simp only [List.filter_map,Function.comp_def,tied,expand_anchor,span_tie]
  split <;> rfl

-- This budget depends on the diameter, so translating a small
-- interval far from zero does not increase the number of probes.
private def search (f : Int → Nat) (i : Nat) (lo hi : Int) : Nat → Int
  | 0 => lo
  | fuel+1 =>
    if lo+1 < hi then
      let mid := (lo+hi)/2
      if f mid ≤ i then search f i mid hi fuel
      else search f i lo mid fuel
    else lo

private def locate (f : Int → Nat) (i : Nat) (lo hi : Int) :=
  search f i lo hi ((hi-lo).toNat.log2+1)

private theorem located (f : Int → Nat) (i : Nat) (lo hi : Int)
    (inside : lo < hi) (a : f lo ≤ i) (b : i < f hi) :
    let x := locate f i lo hi
    f x ≤ i ∧ i < f (x+1) := by
  suffices ∀ fuel : Nat, (hi-lo).toNat ≤ 2^fuel →
      let x := search f i lo hi fuel
      f x ≤ i ∧ i < f (x+1) from
    this _ (Nat.le_of_lt Nat.lt_log2_self)
  intro fuel
  induction fuel generalizing lo hi with
  | zero =>
    intro bound
    simp only [Nat.pow_zero] at bound
    rw [search]
    exact ⟨a,by rwa [show lo+1 = hi by omega]⟩
  | succ fuel ih =>
    intro bound
    rw [Nat.pow_succ] at bound
    rw [search]
    split
    · dsimp only
      split
      · exact ih _ _ (by omega) (by assumption) b (by omega)
      · exact ih _ _ (by omega) a (by omega) (by omega)
    · exact ⟨a,by rwa [show lo+1 = hi by omega]⟩

private def extend (r : Int × Int) (b : Block n) :=
  (min r.1 b.1.low,max r.2 (b.1.high+1))

private def limits : List (Block n) → Int × Int
  | [] => (0,0)
  | b :: bs => bs.foldl extend (b.1.low,b.1.high+1)

private theorem brackets (p : Plan n) (k : Point n) (mem : k ∈ keys p) :
    (limits (blocks p)).1 ≤ k.1 ∧ k.1 < (limits (blocks p)).2 := by
  have aux (bs : List (Block n)) (seed) :
      let bounds := bs.foldl extend seed
      bounds.1 ≤ seed.1 ∧ seed.2 ≤ bounds.2 ∧
      ∀ b ∈ bs, bounds.1 ≤ b.1.low ∧ b.1.high < bounds.2 := by
    induction bs generalizing seed with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨low,high,rest⟩ := ih (extend seed x)
      simp only [List.foldl_cons,List.forall_mem_cons]
      unfold extend at *
      exact ⟨by omega,by omega,⟨by omega,by omega⟩,rest⟩
  have all (bs : List (Block n)) (b) (hit : b ∈ bs) :
      (limits bs).1 ≤ b.1.low ∧ b.1.high < (limits bs).2 := by
    cases bs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨low,high,tail⟩ := aux xs (x.1.low,x.1.high+1)
      rcases List.mem_cons.mp hit with rfl | rest
      · exact ⟨low,high⟩
      · exact tail _ rest
  rw [(permutation p).mem_iff,flatten,List.mem_flatMap] at mem
  obtain ⟨b,found,image⟩ := mem
  obtain ⟨x,has,rfl⟩ := List.mem_map.mp image
  obtain ⟨left,right⟩ := (b.1.mem _).mp has
  have := all _ _ found
  rw [expand_anchor]
  omega

private theorem monotone (p : Plan n) : (keys p).Pairwise (fun a b => a.1 ≤ b.1) := by
  apply (sorted p.keys).imp
  intro a b le
  rw [tuple,tuple,List.cons_le_cons_iff] at le
  omega

private theorem cut {xs : List (Point n)} (sorted : xs.Pairwise (fun a b => a.1 ≤ b.1)) (x : Int) :
    xs = xs.filter (lower x) ++ xs.filter (fun a => decide (x ≤ a.1)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : a.1 < x
    · simp [lower,h,Int.not_le.mpr h]
      exact ih tail
    · have all : ∀ b ∈ xs, x ≤ b.1 := fun _ hb => Int.le_trans (Int.not_lt.mp h) (head _ hb)
      have none : xs.filter (lower x) = [] := by
        exact List.filter_eq_nil_iff.mpr fun b hb hit => Int.not_lt.mpr (all b hb) (of_decide_eq_true hit)
      have keep : xs.filter (fun b => decide (x ≤ b.1)) = xs :=
        List.filter_eq_self.mpr (fun b hb => decide_eq_true (all b hb))
      rw [List.filter_cons,List.filter_cons,none,keep]
      simp [lower,h,Int.not_lt.mp h]

private theorem stripe (p : Plan n) (x : Int) :
    (keys p).filter (lower (x+1)) = (keys p).filter (lower x) ++ ties p.flip (blocks p) x := by
  rw [ties_eq]
  have sep := cut ((monotone p).filter (lower (x+1))) x
  conv => lhs; rw [sep,List.filter_filter,List.filter_filter]
  congr 1 <;> apply List.filter_congr <;> intro a _ <;>
    apply Bool.eq_iff_iff.mpr <;> simp [lower,tied] <;> omega

private theorem length (p : Plan n) : (keys p).length = p.width :=
  (permutation p).length_eq.trans p.length

def select (p : Plan n) (i : Nat) : Option (Point n) := do
  guard (i < p.width)
  let bs := blocks p
  let (lo,hi) := limits bs
  let x := locate (count bs) i lo hi
  (ties p.flip bs x)[i-count bs x]?

private theorem chosen (p : Plan n) {i : Nat} (lt : i < p.width) :
    let bs := blocks p
    let x := locate (count bs) i (limits bs).1 (limits bs).2
    count bs x ≤ i ∧ i < count bs (x+1) := by
  let bs := blocks p
  let lo := (limits bs).1
  let hi := (limits bs).2
  have inside : i < (keys p).length := by rwa [length]
  have point := brackets p _ (List.getElem_mem inside)
  apply located
  · omega
  · have low : (keys p).filter (lower lo) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k mem
      exact fun hit => Int.not_lt.mpr (brackets p k mem).1 (of_decide_eq_true hit)
    rw [count_eq,low]
    exact Nat.zero_le _
  · have top : (keys p).filter (lower hi) = keys p :=
      List.filter_eq_self.mpr (fun k mem => decide_eq_true (brackets p k mem).2)
    rwa [count_eq,top]

theorem select_eq (p : Plan n) (i : Nat) : select p i = (keys p)[i]? := by
  by_cases lt : i < p.width
  · let bs := blocks p
    let x := locate (count bs) i (limits bs).1 (limits bs).2
    have within : count bs x ≤ i ∧ i < count bs (x+1) := chosen p lt
    dsimp only [bs] at within
    rw [count_eq,count_eq] at within
    simp only [select,guard,if_pos lt,Option.bind_eq_bind]
    change (ties p.flip (blocks p) x)[i-count (blocks p) x]? = _
    conv => rhs; rw [cut (monotone p) (x+1),List.getElem?_append_left within.2,
      stripe,List.getElem?_append_right within.1]
    rw [count_eq]
  · rw [List.getElem?_eq_none (by rw [length]; omega)]
    simp [select,guard,lt]

def rank (p : Plan n) (k : Point n) : Option Nat := do
  let bs := blocks p
  let j ← (ties p.flip bs k.1).findIdx? (fun t => tuple t == tuple k)
  return count bs k.1 + j

private theorem at_rank {p : Plan n} {k : Point n} {i} (hit : rank p k = some i) :
    (keys p)[i]? = some k := by
  simp only [rank,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,List.findIdx?_eq_some_iff_getElem,beq_iff_eq] at hit
  obtain ⟨j,⟨lt,eq,_⟩,rfl⟩ := hit
  have visible := tuple_injective eq
  generalize hx : k.1 = x at lt visible ⊢
  have cutAt : (keys p) = ((keys p).filter (lower x) ++ ties p.flip (blocks p) x) ++
      (keys p).filter (fun a => decide (x+1 ≤ a.1)) :=
    (cut (monotone p) (x+1)).trans (congrArg (· ++ _) (stripe p x))
  rw [count_eq]
  conv => lhs; arg 1; rw [cutAt]
  rw [List.getElem?_append_left (by simp [lt]),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem lt,visible]

private theorem rank_exists {p : Plan n} {k : Point n} (mem : k ∈ keys p) :
    ∃ i, rank p k = some i := by
  have tie : k ∈ ties p.flip (blocks p) k.1 := by rw [ties_eq]; simp [tied,mem]
  have hit := List.findIdx?_eq_some_of_exists
    (p:=fun t => tuple t == tuple k) ⟨k,tie,by simp⟩
  simp [rank,hit]

theorem rank_iff {p : Plan n} (nd : p.keys.Nodup) (k : Point n) (i : Nat) :
    rank p k = some i ↔ select p i = some k := by
  rw [select_eq]
  refine ⟨at_rank,fun selected => ?_⟩
  obtain ⟨j,hit⟩ := rank_exists (p:=p) (k:=k) (List.mem_iff_getElem?.mpr ⟨_,selected⟩)
  have distinct := List.pairwise_iff_getElem.mp ((permutation p).symm.nodup nd)
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp selected
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp (at_rank hit)
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact (distinct i j hi hj lt (ei.trans ej.symm)).elim
  · exact hit
  · exact (distinct j i hj hi gt (ej.trans ei.symm)).elim

-- Reflected lanes overlap in their first coordinate. A repeated
-- branch must not contribute again. Probe both sides of every change
-- of multiplicity and jump over the gap to the isolated final point.
#guard Id.run do
  let h : Nat := 2^240
  let far : Int := 2^270
  let lane := fun lo hi d => Branch.mk (n:=1) ⟨lo,hi⟩ ⟨false,0⟩ (fun _ => ⟨true,d⟩)
  let some p := compile [lane (-h : Int) h 4,lane 0 h (-7),lane 1 h (-7),lane far far 4]
    | return false
  let check := fun i x y =>
    (select p i).map tuple == some [x,y] && rank p (x,fun _ => y) == some i
  return p.width == 3*h+3 && check 0 (-h) (4+h) && check (h-1) (-1) 5 &&
    check h 0 (-7) && check (h+1) 0 4 && check (h+2) 1 (-8) &&
    check (3*h) h (-7-h) && check (3*h+1) h (4-h) && check (3*h+2) far (4-far) &&
    (select p p.width).isNone && (rank p (-1,fun _ => -6)).isNone &&
    (rank p (far-1,fun _ => 5-far)).isNone

#print axioms ordered
#print axioms select_eq
#print axioms rank_iff
end No.AffineCover.Numeric
