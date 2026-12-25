import Relative

/- Lexical indices can exchange positions only inside their observed
   profile. The positions may be sparse and profiles may repeat. Only
   the erased proof needs to materialize a supply of labels. -/
namespace No.Pattern.OrderCode
open ChoiceTape (Within)
open Permutation (Matches)

section
variable {α : Type}

def bases [DecidableEq α] (profile : Nat → α) (xs : List Nat) :=
  Relative.bases (xs.map profile)

def select [DecidableEq α] (profile : Nat → α) (xs cs : List Nat) :=
  Relative.select (xs.map profile) xs cs

def rank [DecidableEq α] (profile : Nat → α) (xs ys : List Nat) :=
  Relative.rank (xs.map profile) xs ys

variable {profile : Nat → α} {xs ys cs : List Nat}

private theorem reads (profile : Nat → α) {n : Nat} (bound : xs.sum ≤ n) :
    Matches ((List.range (n+1)).map profile) (xs.map profile) xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.sum_cons] at bound
    exact .cons (by simp [show x < n+1 by omega]) (ih (by omega))

private theorem unique {supply a b : List α}
    (left : Matches supply a xs) (right : Matches supply b xs) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons hit _ ih =>
    cases right with
    | cons next tail =>
      rw [hit] at next
      cases next
      rw [ih tail]

variable [DecidableEq α]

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

theorem length (profile : Nat → α) (xs : List Nat) :
    (bases profile xs).length = xs.length := by
  induction xs <;> simp_all [bases,Relative.bases]

-- A digit is free exactly when another position of its profile
-- survives. Count these in the label list before allocating any tape.
private theorem positions_count (xs : List α) (a : α) :
    (Permutation.positions xs a).length = xs.count a := by
  let read := fun (i : Nat) => xs[i]?.getD a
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

private theorem forced (xs : List α) :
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
        simp only [(Permutation.nodup_eraseDups _).count,Permutation.mem_eraseDups]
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

theorem variables (profile : Nat → α) (xs : List Nat) :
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

end

-- Refine only the two observed names. A directed replacement keeps
-- their identities separate. A transposition preserves their set.
private def tag (pair : Option (Nat × Nat × Bool)) (n : Nat) : Option Nat :=
  match pair with
  | none => none
  | some (x,y,both) =>
    if n = x then some x else if n = y then some (if both then x else y) else none

def color (profile : Nat → List Nat) (pair : Option (Nat × Nat × Bool)) (n : Nat) :=
  (profile n,tag pair n)

abbrev Orientation (both : Bool) (x y u v : Nat) :=
  (u = x ∧ v = y) ∨ (both = true ∧ u = y ∧ v = x)

variable {profile : Nat → List Nat} {xs ys : List Nat} {i j x y u v : Nat} {both : Bool}

theorem color_none (profile : Nat → List Nat) (xs ys : List Nat) :
    xs.map (color profile none) = ys.map (color profile none) ↔ xs.map profile = ys.map profile := by
  constructor
  · intro h
    simpa [Function.comp_def,color] using congrArg (List.map Prod.fst) h
  · intro h
    rw [show color profile none = (fun a => (a,(none : Option Nat))) ∘ profile from rfl,
      ← List.map_map,h,List.map_map]

private theorem orientations (ne : x ≠ y) (diff : u ≠ v) :
    let mark := tag (some (x,y,both))
    (mark x = mark u ∧ mark y = mark v) ↔ Orientation both x y u v := by
  cases both <;> simp [tag,Orientation] <;> grind

private theorem elsewhere {z k : Nat} (nd : xs.Nodup)
    (a : xs[i]? = some x) (b : xs[j]? = some y) (c : xs[k]? = some z)
    (ki : k ≠ i) (kj : k ≠ j) : z ≠ x ∧ z ≠ y := by
  have bound := (List.getElem?_eq_some_iff.mp c).choose
  exact ⟨fun e => ki (List.getElem?_inj bound nd (c.trans ((congrArg some e).trans a.symm))),
    fun e => kj (List.getElem?_inj bound nd (c.trans ((congrArg some e).trans b.symm)))⟩

theorem color_iff (nd : xs.Nodup) (perm : xs.Perm ys) (ne : x ≠ y)
    (a : xs[i]? = some x) (b : xs[j]? = some y)
    (left : ys[i]? = some u) (right : ys[j]? = some v) :
    xs.map (color profile (some (x,y,both))) = ys.map (color profile (some (x,y,both))) ↔
      xs.map profile = ys.map profile ∧ Orientation both x y u v := by
  have distinct := perm.nodup nd
  have diff : u ≠ v := by
    rintro rfl
    have ij := List.getElem?_inj (List.getElem?_eq_some_iff.mp left).choose distinct
      (left.trans right.symm)
    subst j
    exact ne (Option.some.inj (a.symm.trans b))
  let mark := tag (some (x,y,both))
  constructor
  · intro eq
    have same {k s t : Nat} (h : xs[k]? = some s) (g : ys[k]? = some t) : mark s = mark t := by
      have entry := congrArg (fun zs => zs[k]?) eq
      simp [h,g,color] at entry
      exact entry.2
    refine ⟨?_,(orientations ne diff).mp ⟨same a left,same b right⟩⟩
    simpa [Function.comp_def,color] using congrArg (List.map Prod.fst) eq
  · rintro ⟨labels,choice⟩
    obtain ⟨first,last⟩ := (orientations ne diff).mpr choice
    apply List.ext_getElem (by simpa using perm.length_eq)
    intro k lo hi
    have bound : k < xs.length := by simpa using lo
    have limit : k < ys.length := by simpa using hi
    have eq := congrArg (fun zs => zs[k]?) labels
    simp [bound,limit] at eq
    rw [List.getElem_map,List.getElem_map]
    refine Prod.ext eq ?_
    change mark xs[k] = mark ys[k]
    by_cases ki : k = i
    · subst k
      rwa [Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans a),
        Option.some.inj ((List.getElem?_eq_getElem limit).symm.trans left)]
    by_cases kj : k = j
    · subst k
      rwa [Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans b),
        Option.some.inj ((List.getElem?_eq_getElem limit).symm.trans right)]
    obtain ⟨sx,sy⟩ := elsewhere nd a b (List.getElem?_eq_getElem bound) ki kj
    obtain ⟨tu,tv⟩ := elsewhere distinct left right (List.getElem?_eq_getElem limit) ki kj
    rcases choice with ⟨rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> simp [mark,tag,sx,sy,tu,tv]

-- Move a requested name to an equally labelled position by exchanging
-- it with the current occupant. The second placement reads that result.
private def place (profile : Nat → List Nat) (xs : List Nat) (i x : Nat) : Option (List Nat) := do
  let old ← xs[i]?
  guard (profile old = profile x)
  let k ← xs.idxOf? x
  return (xs.set i x).set k old

def pin (profile : Nat → List Nat) (xs : List Nat) (i j x y : Nat) :=
  (place profile xs i x).bind fun zs => place profile zs j y

private theorem placed (nd : xs.Nodup) (hit : place profile xs i x = some ys) :
    xs.Perm ys ∧ xs.map profile = ys.map profile ∧ ys[i]? = some x ∧
      ∀ j y : Nat, i ≠ j → x ≠ y → xs[j]? = some y → ys[j]? = some y := by
  simp [place,Option.bind_eq_some_iff,guard] at hit
  obtain ⟨old,read,same,k,found,rfl⟩ := hit
  obtain ⟨j,source⟩ := List.mem_iff_getElem?.mp
    (List.isSome_idxOf?.mp (Option.isSome_iff_exists.mpr ⟨k,found⟩))
  rw [ChoiceTape.rank nd source] at found
  have equal := Option.some.inj found
  subst k
  obtain ⟨lo,rfl⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp source
  refine ⟨(List.set_set_perm lo hi).symm,?_,?_,?_⟩
  · have keep (n : Nat) (bound : n < xs.length) :
        (xs.map profile).set n (profile xs[n]) = xs.map profile := by
      have self := List.set_getElem_self (as:=xs.map profile) (i:=n) (by simpa using bound)
      rw [List.getElem_map] at self
      exact self
    rw [List.map_set,List.map_set,← same,keep i lo,same,keep j hi]
  · by_cases eq : j = i
    · subst j; simp [lo]
    · rw [List.getElem?_set_ne eq,List.getElem?_set_self lo]
  · intro t y ne diff slot
    have untouched : j ≠ t := by
      rintro rfl
      exact diff (Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans slot))
    rw [List.getElem?_set_ne untouched,List.getElem?_set_ne ne,slot]

private theorem possible (perm : xs.Perm ys) (labels : xs.map profile = ys.map profile)
    (seen : ys[i]? = some x) : ∃ zs, place profile xs i x = some zs := by
  have member := perm.mem_iff.mpr (List.mem_of_getElem? seen)
  obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr member)
  have equal := congrArg (fun zs => zs[i]?) labels
  simp only [List.getElem?_map,seen,Option.map_some] at equal
  obtain ⟨old,slot,same⟩ := Option.map_eq_some_iff.mp equal
  simp [place,slot,same,guard,found]

theorem pin_sound (nd : xs.Nodup) (ij : i ≠ j) (xy : x ≠ y)
    (hit : pin profile xs i j x y = some ys) :
    xs.Perm ys ∧ xs.map profile = ys.map profile ∧ ys[i]? = some x ∧ ys[j]? = some y := by
  obtain ⟨zs,a,b⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨first,left,kept,_⟩ := placed nd a
  obtain ⟨second,right,last,prior⟩ := placed (first.nodup nd) b
  exact ⟨first.trans second,left.trans right,prior i x (Ne.symm ij) (Ne.symm xy) kept,last⟩

theorem pin_iff (nd : xs.Nodup) (ij : i ≠ j) (xy : x ≠ y) :
    (pin profile xs i j x y).isSome ↔
      ∃ ys, xs.Perm ys ∧ xs.map profile = ys.map profile ∧
        ys[i]? = some x ∧ ys[j]? = some y := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨ys,hit⟩
    exact ⟨ys,pin_sound nd ij xy hit⟩
  · rintro ⟨ys,perm,labels,a,b⟩
    obtain ⟨zs,first⟩ := possible perm labels a
    obtain ⟨move,same,_⟩ := placed nd first
    obtain ⟨us,last⟩ := possible (move.symm.trans perm) (same.symm.trans labels) b
    exact ⟨us,Option.bind_eq_some_iff.mpr ⟨zs,first,last⟩⟩

-- Starting from either admitted orientation, a shared color retains
-- the opposite orientation exactly when the marker profiles allow it.
theorem pin_rankable (nd : xs.Nodup) (ij : i ≠ j) (xy : x ≠ y)
    (hit : pin profile xs i j x y = some ys) (both : Bool) (zs : List Nat) :
    (rank (color profile (some (x,y,both))) ys zs).isSome ↔
      (rank profile xs zs).isSome ∧
      ∃ u v, zs[i]? = some u ∧ zs[j]? = some v ∧ Orientation both x y u v := by
  obtain ⟨move,same,a,b⟩ := pin_sound nd ij xy hit
  have distinct := move.nodup nd
  rw [rankable distinct,rankable nd]
  constructor
  · rintro ⟨perm,order⟩
    have read {k z : Nat} (h : ys[k]? = some z) : ∃ w, zs[k]? = some w := by
      have bound := (List.getElem?_eq_some_iff.mp h).choose
      rw [perm.length_eq] at bound
      exact ⟨_,List.getElem?_eq_getElem bound⟩
    obtain ⟨u,left⟩ := read a
    obtain ⟨v,right⟩ := read b
    obtain ⟨labels,ok⟩ := (color_iff distinct perm xy a b left right).mp order
    exact ⟨⟨move.trans perm,same.trans labels⟩,u,v,left,right,ok⟩
  · rintro ⟨⟨perm,order⟩,u,v,left,right,ok⟩
    have rest := move.symm.trans perm
    exact ⟨rest,(color_iff distinct rest xy a b left right).mpr ⟨same.symm.trans order,ok⟩⟩

#print axioms color_iff
#print axioms pin_rankable
#print axioms color_none
#print axioms pin_sound
#print axioms pin_iff

private def signatures (i : Nat) := [i % 2]

#guard bases signatures [8,3,42,9] == [2,2,1,1]
#guard rank signatures [8,3,42,9] [42,9,8,3] == some [1,1,0,0]
#guard (rank signatures [8,3,42] [3,8,42]).isNone
#guard (rank signatures [8,3,42] [42,3,42]).isNone
#guard (rank signatures [8,3,42] [42,3,4]).isNone

-- Placing the first name moves the other. Both policies retain
-- independent exchanges at the unobserved positions.
#guard Id.run do
  let xs := [8,3,42,9,6,18]
  let some ys := pin signatures xs 0 2 6 8 | return false
  let read := fun both => rank (color signatures (some (6,8,both))) ys
  let forward := [6,9,8,3,18,42]
  let reverse := [8,9,6,3,18,42]
  return (read false forward).isSome && (read false reverse).isNone &&
    (read true forward).isSome && (read true reverse).isSome &&
    (read true [18,9,6,3,8,42]).isNone && (read true [6,42,8,3,9,18]).isNone &&
    (pin signatures xs 0 1 42 6).isNone && (pin signatures xs 0 1 42 11).isNone

#print axioms run
#print axioms complete
#print axioms rank_iff
#print axioms rankable
#print axioms cost
end No.Pattern.OrderCode
