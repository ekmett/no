import Separator

/- Reduce a separator summary by the points admitted simultaneously
   by its interval, residue classes and runs. The two ends of one
   period suffice even when a run is wider than a machine integer. -/
namespace No.Separator
namespace Summary

private def box (xs : List Nat) : Interval := ⟨xs.min?.getD 1,xs.max?.getD 0⟩

private theorem extrema {xs : List Nat} (some : xs ≠ []) :
    (box xs).lo ∈ xs ∧ (box xs).hi ∈ xs ∧ ∀ x ∈ xs, (box xs).has x := by
  cases lo : xs.min? with
  | none => exact False.elim (some (List.min?_eq_none_iff.mp lo))
  | some low =>
    cases hi : xs.max? with
    | none => exact False.elim (some (List.max?_eq_none_iff.mp hi))
    | some high =>
      obtain ⟨l,lower⟩ := List.min?_eq_some_iff.mp lo
      obtain ⟨h,upper⟩ := List.max?_eq_some_iff.mp hi
      simp only [box,lo,hi,Option.getD_some,Interval.has]
      exact ⟨l,h,fun x hit => ⟨lower x hit,upper x hit⟩⟩

private theorem cover_box {xs : List Nat} {i : Interval}
    (covers : ∀ x ∈ xs, i.has x) : ∀ x, (box xs).has x → i.has x := by
  by_cases empty : xs = []
  · intro x h
    simp [empty,box,Interval.has] at h
    omega
  obtain ⟨left,right,_⟩ := extrema empty
  have l := (covers _ left).1
  have h := (covers _ right).2
  intro x hit
  exact ⟨Nat.le_trans l hit.1,Nat.le_trans hit.2 h⟩

variable {a b : Summary} {m x : Nat} {i j : Interval}
  [DecidablePred a.residues] [DecidablePred b.residues]

private def ends (lo hi m : Nat) : List Nat :=
  (List.range m).flatMap fun k => [lo+k, hi-k]

private def sample (a : Summary) [DecidablePred a.residues] (m : Nat) (i : Interval) :=
  let l := max a.hull.lo i.lo
  let h := min a.hull.hi i.hi
  (ends l h m).filter fun x => decide (l ≤ x ∧ x ≤ h ∧ a.residues (x % m))

private def samples (a : Summary) [DecidablePred a.residues] (m : Nat) :=
  a.spans.flatMap (sample a m)

private theorem edge (mem : x ∈ sample a m i) :
    a.hull.has x ∧ i.has x ∧ a.residues (x % m) := by
  obtain ⟨_,h⟩ := List.mem_filter.mp mem
  obtain ⟨left,right,allowed⟩ := of_decide_eq_true h
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,allowed⟩

-- Every admitted point has a sample of its own residue on either
-- side. Both witnesses stay inside the original run and hull.
private theorem bracket (pos : 0 < m) (inside : a.hull.has x) (row : i.has x)
    (yes : a.residues (x % m)) :
    (∃ l ∈ sample a m i, l ≤ x ∧ l % m = x % m) ∧
    (∃ h ∈ sample a m i, x ≤ h ∧ h % m = x % m) := by
  let lo := max a.hull.lo i.lo
  let hi := min a.hull.hi i.hi
  have L : lo ≤ x := Nat.max_le.mpr ⟨inside.1,row.1⟩
  have H : x ≤ hi := Nat.le_min.mpr ⟨inside.2,row.2⟩
  constructor
  · let k := (x-lo)%m
    have le : k ≤ x-lo := Nat.mod_le ..
    have eq : (lo+k)%m = x%m := by
      rw [Nat.add_mod,show k%m = (x-lo)%m from Nat.mod_mod ..,← Nat.add_mod,
        Nat.add_sub_of_le L]
    refine ⟨lo+k,List.mem_filter.mpr ⟨?_,decide_eq_true (show lo ≤ lo+k ∧ lo+k ≤ hi ∧
      a.residues ((lo+k)%m) from ⟨by omega,by omega,eq.symm ▸ yes⟩)⟩,by omega,eq⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.mod_lt _ pos),List.mem_cons_self⟩
  · let k := (hi-x)%m
    have le : k ≤ hi-x := Nat.mod_le ..
    have eq : (hi-k)%m = x%m := by
      have decomp : k + m*((hi-x)/m) = hi-x := Nat.mod_add_div ..
      rw [show hi-k = x + m*((hi-x)/m) by omega,Nat.add_mul_mod_self_left]
    refine ⟨hi-k,List.mem_filter.mpr ⟨?_,decide_eq_true (show lo ≤ hi-k ∧ hi-k ≤ hi ∧
      a.residues ((hi-k)%m) from ⟨by omega,by omega,eq.symm ▸ yes⟩)⟩,by omega,eq⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.mod_lt _ pos),by simp [hi]⟩

private def trim (a : Summary) [DecidablePred a.residues] (m : Nat) (i : Interval) :=
  let xs := sample a m i
  if xs.isEmpty then none else some (box xs)

private theorem trimmed (hit : trim a m i = some j) :
    j = box (sample a m i) ∧ sample a m i ≠ [] := by
  simp [trim] at hit
  exact ⟨hit.2.symm,hit.1⟩

private theorem retained (pos : 0 < m) (inside : a.hull.has x) (row : i.has x)
    (yes : a.residues (x%m)) :
    ∃ j, trim a m i = some j ∧ j.has x := by
  obtain ⟨⟨l,lh,low,_⟩,h,hh,high,_⟩ := bracket pos inside row yes
  have nonempty := List.ne_nil_of_mem lh
  have bounds := (extrema nonempty).2.2
  refine ⟨box (sample a m i),by simp [trim,nonempty],?_⟩
  exact ⟨Nat.le_trans (bounds l lh).1 low,Nat.le_trans high (bounds h hh).2⟩

def reduce (a : Summary) [DecidablePred a.residues] (m : Nat) : Summary :=
  let xs := samples a m
  ⟨box xs,a.spans.filterMap (trim a m),fun r => xs.any (fun x => x%m == r)⟩

instance (a : Summary) [DecidablePred a.residues] (m : Nat) :
    DecidablePred (a.reduce m).residues :=
  fun _ => inferInstanceAs (Decidable ((_ : Bool) = true))

-- The order on runs remembers interval containment. Adjacent runs
-- may encode a deliberate split even when they touch.
def Refines (a b : Summary) :=
  (∀ x, a.hull.has x → b.hull.has x) ∧
  (∀ i ∈ a.spans, ∃ j ∈ b.spans, ∀ x, i.has x → j.has x) ∧
  ∀ r, a.residues r → b.residues r

omit [DecidablePred a.residues] [DecidablePred b.residues] in
theorem Refines.has (sub : a.Refines b) (hit : a.has m x) : b.has m x := by
  obtain ⟨bound,⟨i,h,inside⟩,yes⟩ := hit
  obtain ⟨j,mem,wide⟩ := sub.2.1 i h
  exact ⟨sub.1 _ bound,⟨j,mem,wide _ inside⟩,sub.2.2 _ yes⟩

private theorem original (hit : x ∈ samples a m) : a.has m x := by
  obtain ⟨run,mem,used⟩ := List.mem_flatMap.mp hit
  have h := edge used
  exact ⟨h.1,⟨run,mem,h.2.1⟩,h.2.2⟩

private theorem hull_has (pos : 0 < m) (hit : a.has m x) : (a.reduce m).hull.has x := by
  obtain ⟨inside,⟨run,mem,row⟩,yes⟩ := hit
  obtain ⟨⟨l,lm,low,_⟩,h,hm,high,_⟩ := bracket pos inside row yes
  have left : l ∈ samples a m := List.mem_flatMap.mpr ⟨run,mem,lm⟩
  have right : h ∈ samples a m := List.mem_flatMap.mpr ⟨run,mem,hm⟩
  have bounds := (extrema (List.ne_nil_of_mem left)).2.2
  exact ⟨Nat.le_trans (bounds _ left).1 low,Nat.le_trans high (bounds _ right).2⟩

theorem residue_iff (pos : 0 < m) (r : Nat) :
    (a.reduce m).residues r ↔ ∃ x, a.has m x ∧ x%m = r := by
  simp only [reduce,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨x,h,eq⟩
    exact ⟨x,original h,eq⟩
  · rintro ⟨x,⟨inside,⟨run,mem,row⟩,yes⟩,rfl⟩
    obtain ⟨⟨l,p,_,eq⟩,_⟩ := bracket pos inside row yes
    have hit : l ∈ samples a m := List.mem_flatMap.mpr ⟨run,mem,p⟩
    exact ⟨l,hit,eq⟩

theorem contract (a : Summary) [DecidablePred a.residues] (m : Nat) :
    (a.reduce m).Refines a := by
  refine ⟨cover_box (fun _ h => (original h).1),?_,?_⟩
  · intro j mem
    obtain ⟨i,old,hit⟩ := List.mem_filterMap.mp mem
    refine ⟨i,old,?_⟩
    rw [(trimmed hit).1]
    exact cover_box fun _ h => (edge h).2.1
  · intro r mem
    obtain ⟨x,h,eq⟩ := List.any_eq_true.mp mem
    exact beq_iff_eq.mp eq ▸ (original h).2.2

theorem reduce_iff (pos : 0 < m) (x : Nat) : (a.reduce m).has m x ↔ a.has m x := by
  refine ⟨(a.contract m).has,fun hit => ⟨hull_has pos hit,?_,(residue_iff pos _).mpr ⟨x,hit,rfl⟩⟩⟩
  obtain ⟨inside,⟨i,mem,row⟩,yes⟩ := hit
  obtain ⟨j,trimmed,valid⟩ := retained pos inside row yes
  exact ⟨j,List.mem_filterMap.mpr ⟨i,mem,trimmed⟩,valid⟩

theorem monotone (pos : 0 < m) (sub : a.Refines b) :
    (a.reduce m).Refines (b.reduce m) := by
  refine ⟨cover_box (fun _ h => hull_has pos (sub.has (original h))),?_,?_⟩
  · intro j mem
    obtain ⟨i,old,hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨k,inB,contain⟩ := sub.2.1 i old
    obtain ⟨rfl,ne⟩ := trimmed hit
    have carries {x} (memb : x ∈ sample a m i) :
        ∃ j, trim b m k = some j ∧ j.has x := by
      obtain ⟨h,r,v⟩ := edge memb
      exact retained pos (sub.1 _ h) (contain _ r) (sub.2.2 _ v)
    obtain ⟨matched,whereAt,_⟩ := carries (extrema ne).1
    refine ⟨matched,List.mem_filterMap.mpr ⟨k,inB,whereAt⟩,cover_box ?_⟩
    intro x h
    obtain ⟨other,same,inside⟩ := carries h
    cases Option.some.inj (same.symm.trans whereAt)
    exact inside
  · intro r ok
    obtain ⟨x,val,atR⟩ := (residue_iff pos _).mp ok
    exact (residue_iff pos _).mpr ⟨x,sub.has val,atR⟩
private theorem box_eq {xs ys : List Nat}
    (forward : ∀ x ∈ xs, (box ys).has x) (back : ∀ y ∈ ys, (box xs).has y) :
    box xs = box ys := by
  by_cases a : xs = []
  · by_cases b : ys = []
    · rw [a,b]
    have bad := back _ (extrema b).1
    simp [a,box,Interval.has] at bad
    omega
  by_cases b : ys = []
  · have bad := forward _ (extrema a).1
    simp [b,box,Interval.has] at bad
    omega
  have low := Nat.le_antisymm (back _ (extrema b).1).1 (forward _ (extrema a).1).1
  have high := Nat.le_antisymm (forward _ (extrema a).2.1).2 (back _ (extrema b).2.1).2
  change Interval.mk (box xs).lo (box xs).hi = Interval.mk (box ys).lo (box ys).hi
  rw [low,high]

private theorem map_fixed {f : Interval → Option Interval} {xs : List Interval}
    (fixed : ∀ i ∈ xs, f i = some i) : xs.filterMap f = xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp fixed
    simp [first,ih rest]

private theorem trim_fixed (pos : 0 < m) (mem : j ∈ (a.reduce m).spans) :
    trim (a.reduce m) m j = some j := by
  obtain ⟨i,prior,trimmedAt⟩ := List.mem_filterMap.mp mem
  obtain ⟨rfl,nonempty⟩ := trimmed trimmedAt
  let r := box (sample a m i)
  have bound {x} (h : x ∈ sample a m i) :
      ∃ k, trim (a.reduce m) m r = some k ∧ k.has x := by
    have admitted : a.has m x := original (List.mem_flatMap.mpr ⟨i,prior,h⟩)
    have hit := (reduce_iff pos x).mpr admitted
    exact retained pos hit.1 ((extrema nonempty).2.2 x h) hit.2.2
  obtain ⟨k,hit,_⟩ := bound (extrema nonempty).1
  obtain ⟨eq,_⟩ := trimmed hit
  rw [hit,eq]
  apply congrArg some
  refine box_eq (fun _ h => (edge h).2.1) ?_
  intro x h
  obtain ⟨_,another,inside⟩ := bound h
  rwa [Option.some.inj (another.symm.trans hit),eq] at inside

private theorem ext {l r : Summary} (h : l.hull = r.hull) (ss : l.spans = r.spans)
    (mask : l.residues = r.residues) : l = r := by
  cases l
  cases r
  simp_all

theorem idempotent (a : Summary) [DecidablePred a.residues] (pos : 0 < m) :
    (a.reduce m).reduce m = a.reduce m := by
  apply ext
  · exact box_eq (fun _ h => hull_has pos ((reduce_iff pos _).mp (original h)))
      (fun _ h => hull_has pos ((reduce_iff pos _).mpr (original h)))
  · exact map_fixed (fun _ mem => trim_fixed pos mem)
  · funext r
    apply propext
    rw [residue_iff pos,residue_iff pos]
    simp only [reduce_iff pos]

theorem ordered (a : Summary) [DecidablePred a.residues] (m : Nat)
    (order : a.spans.Pairwise fun i j => i.hi < j.lo) :
    (a.reduce m).spans.Pairwise (fun i j => i.hi < j.lo) ∧
    (a.reduce m).spans.length ≤ a.spans.length := by
  refine ⟨List.pairwise_filterMap.mpr (order.imp ?_), List.length_filterMap_le _ _⟩
  intro i j apart l left r right
  obtain ⟨rfl,onLeft⟩ := trimmed left
  obtain ⟨rfl,onRight⟩ := trimmed right
  have le := (edge (extrema onLeft).2.1).2.1.2
  have ge := (edge (extrema onRight).1).2.1.1
  omega

theorem run_endpoints (a : Summary) [DecidablePred a.residues] (m : Nat)
    (mem : i ∈ (a.reduce m).spans) : i.lo ≤ i.hi ∧ a.has m i.lo ∧ a.has m i.hi := by
  obtain ⟨s,h,ok⟩ := List.mem_filterMap.mp mem
  obtain ⟨rfl,ne⟩ := trimmed ok
  obtain ⟨lo,hi,within⟩ := extrema ne
  exact ⟨(within _ hi).1,original (List.mem_flatMap.mpr ⟨s,h,lo⟩),
    original (List.mem_flatMap.mpr ⟨s,h,hi⟩)⟩

theorem endpoints (a : Summary) [DecidablePred a.residues] (m : Nat)
    (nonempty : (a.reduce m).hull.lo ≤ (a.reduce m).hull.hi) :
    a.has m (a.reduce m).hull.lo ∧ a.has m (a.reduce m).hull.hi := by
  have ne : samples a m ≠ [] := by
    intro empty
    simp [reduce,empty,box] at nonempty
  obtain ⟨l,r,_⟩ := extrema ne
  exact ⟨original l,original r⟩

theorem empty_iff (a : Summary) [DecidablePred a.residues] (pos : 0 < m) :
    (a.reduce m).hull.hi < (a.reduce m).hull.lo ↔ ∀ x, ¬ a.has m x := by
  constructor
  · intro empty x hit
    have bounds := hull_has pos hit
    exact Nat.not_le_of_gt empty (Nat.le_trans bounds.1 bounds.2)
  · intro absent
    exact Nat.lt_of_not_ge (fun yes => absent _ (endpoints a m yes).1)

-- Empty and selective reductions both work at a positive modulus.
-- A wide gap between the surviving runs does not need to be scanned.
#guard Id.run do
  let high : Nat := 2^260
  let a : Summary := ⟨⟨0,high⟩,[⟨1,63⟩,⟨65,127⟩],fun r => r = 0⟩
  let b : Summary := {a with spans := a.spans ++ [Interval.mk (high-1) high]}
  letI : DecidablePred a.residues := fun i => inferInstanceAs (Decidable (i = 0))
  letI : DecidablePred b.residues := fun i => inferInstanceAs (Decidable (i = 0))
  let empty := a.reduce 64
  let one := b.reduce 64
  return empty.spans.isEmpty && empty.hull.hi < empty.hull.lo &&
    one.hull.lo == high && one.hull.hi == high && one.spans.length == 1

end Summary

theorem Conditional.reduce {p gs pins i} {a : Summary} [DecidablePred a.residues]
    {m} (pos : 0 < m) (h : Conditional p gs pins i (a.has m)) :
    Conditional p gs pins i ((a.reduce m).has m) :=
  h.weaken fun _ hit => (Summary.reduce_iff pos _).mpr hit

theorem Conditional.empty_of_reduction {p gs pins i} {a : Summary} [DecidablePred a.residues]
    {m} (pos : 0 < m) (h : Conditional p gs pins i (a.has m))
    (empty : (a.reduce m).hull.hi < (a.reduce m).hull.lo) :
    Conditional p gs pins i (fun _ => False) :=
  h.weaken ((a.empty_iff pos).mp empty)

#print axioms Summary.reduce_iff
#print axioms Summary.run_endpoints
#print axioms Summary.endpoints
#print axioms Summary.empty_iff
#print axioms Summary.ordered
#print axioms Summary.residue_iff
#print axioms Summary.contract
#print axioms Summary.monotone
#print axioms Summary.idempotent
#print axioms Conditional.reduce
#print axioms Conditional.empty_of_reduction
end No.Separator
