import LFOrdinarySupport

/- Every occurrence of a family has the same eligible addresses for
   each role. An unused role admits the empty choice. -/
namespace No.OrdinarySupport
open LFRelative.Select (selected)
open LFRelative.ExactCover.Hall (Port)
set_option autoImplicit false

def Covers (n : Nat) (ps : List Port) :=
  ∃ js rs, selected ps js = some rs ∧ rs.flatten.Perm (List.range n)

def Capped (f : Family → List (List Nat)) (gs : List Family) :=
  (gs.eraseDups.flatMap fun g => (f g).flatMap fun row =>
    List.replicate (min (gs.count g) row.length) row).map optional

namespace Cap

private def Picks (ps : List (List Nat)) (xs : List Nat) :=
  ∃ js rs, selected (ps.map optional) js = some rs ∧ rs.flatten.Perm xs

variable {ps qs : List (List Nat)} {row other xs : List Nat}

private theorem next :
    Picks (row::ps) xs ↔
      ∃ r ∈ optional row, ∃ ys, Picks ps ys ∧ (r ++ ys).Perm xs := by
  constructor
  · rintro ⟨js,rs,choice,p⟩
    cases js with
    | nil => contradiction
    | cons j js =>
      simp [selected,Option.bind_eq_some_iff] at choice
      obtain ⟨r,hit,tail,chosen,last⟩ := choice
      cases last
      exact ⟨r,List.mem_iff_getElem?.mpr ⟨_,hit⟩,tail.flatten,⟨js,tail,chosen,.refl _⟩,p⟩
  · rintro ⟨r,mem,ys,⟨js,rs,chosen,tail⟩,p⟩
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    refine ⟨i::js,r::rs,?_,(tail.append_left r).trans p⟩
    simp [selected,hit,chosen]

private theorem swap (ok : Picks (row::other::ps) xs) : Picks (other::row::ps) xs := by
  obtain ⟨a,ha,_,rest,p⟩ := next.mp ok
  obtain ⟨b,hb,ys,last,q⟩ := next.mp rest
  refine next.mpr ⟨b,hb,a++ys,next.mpr ⟨a,ha,ys,last,.refl _⟩,?_⟩
  have both := (q.append_left a).trans p
  rw [← List.append_assoc] at both ⊢
  exact (List.perm_append_comm.append_right ys).trans both

private theorem reorder (same : ps.Perm qs) (xs : List Nat) : Picks ps xs ↔ Picks qs xs := by
  induction same generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp only [next,ih]
  | swap => exact ⟨swap,swap⟩
  | trans _ _ a b => exact (a xs).trans (b xs)

-- A repeated role can contribute any list of eligible addresses
-- up to its multiplicity, in any order.
private theorem block (k : Nat) (row : List Nat) :
    Picks (List.replicate k row ++ ps) xs ↔
      ∃ us vs : List Nat, us.length ≤ k ∧ us ⊆ row ∧ Picks ps vs ∧ (us ++ vs).Perm xs := by
  induction k generalizing xs with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    constructor
    · intro h; exact ⟨[],xs,by simp,by simp,h,.refl _⟩
    · rintro ⟨us,vs,size,_,⟨js,rs,sel,p⟩,order⟩
      have empty : us = [] := by simpa using size
      subst us
      exact ⟨js,rs,sel,p.trans order⟩
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,next]
    constructor
    · rintro ⟨r,mem,ys,tail,p⟩
      obtain ⟨us,vs,len,sub,h,q⟩ := ih.mp tail
      have short : r.length ≤ 1 ∧ r ⊆ row := by
        rcases List.mem_cons.mp mem with rfl|hit
        · simp
        obtain ⟨i,here,rfl⟩ := List.mem_map.mp hit
        simp [here]
      refine ⟨r++us,vs,by rw [List.length_append]; omega,?_,h,?_⟩
      · intro i found
        exact (List.mem_append.mp found).elim (fun h => short.2 h) (fun h => sub h)
      · rw [List.append_assoc]
        exact (q.append_left r).trans p
    · rintro ⟨us,vs,len,sub,h,p⟩
      cases us with
      | nil =>
        exact ⟨[],List.mem_cons_self,vs,ih.mpr ⟨[],vs,by simp,by simp,h,.refl _⟩,p⟩
      | cons i us =>
        refine ⟨[i],List.mem_cons_of_mem [] (List.mem_map_of_mem (f:=fun n => [n])
          (sub List.mem_cons_self)),us++vs,ih.mpr ⟨us,vs,Nat.le_of_succ_le_succ len,?_,h,.refl _⟩,p⟩
        exact fun _ seen => sub (List.mem_cons_of_mem _ seen)

private theorem distinct_le (nd : xs.Nodup) (sub : xs ⊆ row) : xs.length ≤ row.length := by
  induction xs generalizing row with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have mem : x ∈ row := sub List.mem_cons_self
    have tail := ih (row:=row.erase x) rest (by
      intro y hy
      have ne : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem mem] at tail
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]; omega

private def reps (p : Nat × List Nat) := List.replicate p.1 p.2
private def limited (p : Nat × List Nat) := List.replicate (min p.1 p.2.length) p.2

private theorem blocks (bs : List (Nat × List Nat)) (nd : xs.Nodup) :
    Picks (bs.flatMap limited) xs ↔ Picks (bs.flatMap reps) xs := by
  induction bs generalizing xs with
  | nil => rfl
  | cons p bs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,limited,reps,block,block]
    constructor
    · rintro ⟨us,vs,small,sub,tail,order⟩
      have both := List.nodup_append.mp (order.symm.nodup nd)
      exact ⟨us,vs,by omega,sub,(ih both.2.1).mp tail,order⟩
    · rintro ⟨us,vs,small,sub,tail,order⟩
      have both := List.nodup_append.mp (order.symm.nodup nd)
      have enough := distinct_le both.1 sub
      exact ⟨us,vs,by omega,sub,(ih both.2.1).mpr tail,order⟩

private theorem group_count (gs keys : List Family) (g : Family) (nd : keys.Nodup) :
    (keys.flatMap fun x => List.replicate (gs.count x) x).count g =
      if g ∈ keys then gs.count g else 0 := by
  induction keys with
  | nil => simp
  | cons a keys ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases h : a = g
    · subst a; simp [ih rest,fresh]
    · simp [List.count_replicate,ih rest,h,Ne.symm h]

private theorem grouped (gs : List Family) :
    (gs.eraseDups.flatMap fun x => List.replicate (gs.count x) x).Perm gs := by
  apply List.perm_iff_count.mpr
  intro g
  rw [group_count gs _ _ (Permutation.nodup_eraseDups _)]
  simp only [Permutation.mem_eraseDups]
  split
  · rfl
  · next missed => exact (List.count_eq_zero_of_not_mem missed).symm

private theorem by_role (g : Family) (f : Family → List (List Nat)) (k : Nat) :
    ((f g).flatMap fun row => List.replicate k row).Perm ((List.replicate k g).flatMap f) := by
  apply List.perm_iff_count.mpr
  intro a
  rw [List.count_flatMap (l:=List.replicate k g),List.map_replicate,List.sum_replicate_nat]
  simp only [Function.comp_apply]
  generalize f g = rows
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.count_append,List.count_replicate,ih,List.count_cons]
    by_cases h : r = a <;> simp [h,Nat.mul_add,Nat.add_comm]

private def groups (f : Family → List (List Nat)) (gs keys : List Family) :=
  keys.flatMap fun g => (f g).map fun row => (gs.count g,row)

private theorem regroup (f : Family → List (List Nat)) (gs keys : List Family) :
    ((groups f gs keys).flatMap reps).Perm
      ((keys.flatMap fun x => List.replicate (gs.count x) x).flatMap f) := by
  induction keys with
  | nil => exact .refl _
  | cons g keys ih =>
    rw [groups,List.flatMap_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_append,
      List.flatMap_map]
    exact (by_role g f (gs.count g)).append ih

private theorem length_bound (ok : Picks ps xs) : xs.length ≤ ps.length := by
  induction ps generalizing xs with
  | nil =>
    obtain ⟨js,rs,hit,p⟩ := ok
    cases js with
    | nil => cases hit; rw [← p.length_eq]; exact Nat.le_refl _
    | cons => contradiction
  | cons r ps ih =>
    obtain ⟨row,yes,ys,h,perm⟩ := next.mp ok
    have le := ih h
    rw [← perm.length_eq,List.length_append,List.length_cons]
    rcases List.mem_cons.mp yes with rfl|member
    · simp; omega
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    rw [Nat.add_comm]; exact Nat.succ_le_succ le

end Cap

open Cap

-- One count per role, after removal of unavailable addresses.
def columns (f : Family → List (List Nat)) (gs : List Family) :=
  (gs.eraseDups.map fun g => ((f g).map fun xs => min (gs.count g) xs.length).sum).sum

theorem column_count (f : Family → List (List Nat)) (gs : List Family) :
    (Capped f gs).length = columns f gs := by
  simp [Capped,columns,List.length_flatMap]

-- The exact cover can be regrouped by role in any order. The row
-- permutation also works with duplicates and empty eligibility lists.
theorem cap_reorder {ps qs : List (List Nat)} (same : ps.Perm qs) (n : Nat) :
    Covers n (ps.map optional) ↔ Covers n (qs.map optional) :=
  reorder same (List.range n)

theorem cap_iff (f : Family → List (List Nat)) (gs : List Family) (n : Nat) :
    Covers n (Capped f gs) ↔ Covers n ((gs.flatMap f).map optional) := by
  have order := (regroup f gs gs.eraseDups).trans ((grouped gs).flatMap_right f)
  have eq := (blocks (groups f gs gs.eraseDups) List.nodup_range).trans
    (reorder order (List.range n))
  simpa only [groups,List.flatMap_assoc,List.flatMap_map,Function.comp_apply,limited] using eq

variable {hs : List Head} {gs : List Family} {ps : List Port} {n : Nat} {u : Usage.Flow}

theorem necessary_capped (built : plan hs gs = some ps)
    (proof : Suffix hs gs u) (used : Exhausts n u) :
    Covers n (Capped (roles hs) gs) := by
  have need := necessary built proof used
  unfold plan at built
  split at built <;> try contradiction
  cases built
  rw [cap_iff,List.map_flatMap]
  exact need

theorem capacity (built : plan hs gs = some ps)
    (proof : Suffix hs gs u) (used : Exhausts n u) :
    n ≤ columns (roles hs) gs := by
  rw [← column_count]
  have ok := necessary_capped built proof used
  unfold Capped at *
  rw [List.length_map,← List.length_range (n:=n)]
  exact Cap.length_bound ok

-- These are rejection tests only. A computed cover need not
-- identify a compatible function and operand at each position.
theorem hall_capped {seen : Std.HashSet Nat} (built : plan hs gs = some ps)
    (cut : LFRelative.ExactCover.obstructed n (Capped (roles hs) gs) seen) :
    ¬ ∃ u, Suffix hs gs u ∧ Exhausts n u := by
  rintro ⟨u,proof,used⟩
  exact LFRelative.ExactCover.obstructed_sound cut (necessary_capped built proof used)

theorem absent_capped {fuel : Nat} (built : plan hs gs = some ps)
    (miss : LFRelative.ExactCover.Dispatch.solve n [Capped (roles hs) gs] fuel = .absent) :
    ¬ ∃ u, Suffix hs gs u ∧ Exhausts n u := by
  rintro ⟨u,proof,used⟩
  obtain ⟨js,rs,choice,all⟩ := necessary_capped built proof used
  exact LFRelative.ExactCover.Dispatch.absent miss ⟨⟨0,js⟩,_,rs,rfl,choice,all⟩

-- Nonadjacent equal families share their multiplicity. A vacant
-- role contributes nothing. The two nonempty roles cap separately.
#guard Id.run do
  let f := fun g : Family => if g = .nat then [[],[0],[1,2,3]] else [[1,4]]
  let gs : List Family := [.nat,.int,.nat]
  return columns f gs == 4 &&
    Capped f gs == [[0],[1,2,3],[1,2,3],[1,4]].map optional &&
    columns f [] == 0

#print axioms column_count
#print axioms cap_reorder
#print axioms cap_iff
#print axioms necessary_capped
#print axioms capacity
#print axioms hall_capped
#print axioms absent_capped
end No.OrdinarySupport
