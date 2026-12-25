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

-- A forced assignment pairs declaration positions with lexical names.
-- Mark only those names. All other members of a marker class still
-- share its relative-order tape.
abbrev Pins := List (Nat × Nat)

abbrev Placed (pins : Pins) (xs : List Nat) :=
  ∀ p ∈ pins, xs[p.1]? = some p.2

abbrev Bijective (pins : Pins) :=
  (pins.map Prod.fst).Nodup ∧ (pins.map Prod.snd).Nodup

-- The distinguished name keeps its own color even when it moves
-- to a different slot. Every unpinned name keeps its class color.
def color (profile : Nat → List Nat) (pins : Pins) :=
  let marked := pins.map Prod.snd
  fun n => (profile n,if n ∈ marked then some n else none)

variable {profile : Nat → List Nat} {xs ys : List Nat} {i x : Nat} {pins : Pins}

theorem color_nil (profile : Nat → List Nat) (xs ys : List Nat) :
    xs.map (color profile []) = ys.map (color profile []) ↔ xs.map profile = ys.map profile := by
  constructor
  · intro h
    simpa [Function.comp_def,color] using congrArg (List.map Prod.fst) h
  · intro h
    rw [show color profile [] = (fun a => (a,(none : Option Nat))) ∘ profile from rfl,
      ← List.map_map,h,List.map_map]

theorem tracked (nd : xs.Nodup) (left : Placed pins xs) (right : Placed pins ys)
    (marked : x ∈ pins.map Prod.snd) (slot : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp marked
  have found := List.getElem?_inj (List.getElem?_eq_some_iff.mp slot).choose nd
    (slot.trans (left _ mem).symm)
  exact found.symm ▸ right _ mem

theorem color_iff (nd : xs.Nodup) (perm : xs.Perm ys) (start : Placed pins xs) :
    xs.map (color profile pins) = ys.map (color profile pins) ↔
      xs.map profile = ys.map profile ∧ Placed pins ys := by
  constructor
  · intro eq
    refine ⟨?_,?_⟩
    · simpa [Function.comp_def,color] using congrArg (List.map Prod.fst) eq
    intro p mem
    have seen := congrArg (fun zs => zs[p.1]?) eq
    simp only [List.getElem?_map,start _ mem,Option.map_some] at seen
    obtain ⟨y,hit,same⟩ := Option.map_eq_some_iff.mp seen.symm
    have marked : p.2 ∈ pins.map Prod.snd := List.mem_map_of_mem mem
    by_cases other : y ∈ pins.map Prod.snd
    · simp [color,marked,other] at same
      exact hit.trans (congrArg some same.2)
    · simp [color,marked,other] at same
  · rintro ⟨labels,finish⟩
    apply List.ext_getElem (by simpa using perm.length_eq)
    intro j lo hi
    have l : j < xs.length := by simpa using lo
    have r : j < ys.length := by simpa using hi
    have eq := congrArg (fun zs => zs[j]?) labels
    simp [l,r] at eq
    rw [List.getElem_map,List.getElem_map]
    by_cases yes : xs[j] ∈ pins.map Prod.snd
    · have pos := tracked nd start finish yes (List.getElem?_eq_getElem l)
      rw [Option.some.inj ((List.getElem?_eq_getElem r).symm.trans pos)]
    have no : ys[j] ∉ pins.map Prod.snd := by
      intro h
      have pos := tracked (perm.nodup nd) finish start h (List.getElem?_eq_getElem r)
      exact yes (Option.some.inj ((List.getElem?_eq_getElem l).symm.trans pos).symm ▸ h)
    simp only [color,if_neg yes,if_neg no,eq]

private def place (profile : Nat → List Nat) (xs : List Nat) (i x : Nat) : Option (List Nat) := do
  let old ← xs[i]?
  guard (profile old = profile x)
  let k ← xs.idxOf? x
  return (xs.set i x).set k old

-- Each exchange uses the current occupant. An earlier placement can
-- move the name needed by a later one.
def pin (profile : Nat → List Nat) (xs : List Nat) : Pins → Option (List Nat)
  | [] => some xs
  | (i,x)::pins => (place profile xs i x).bind fun zs => pin profile zs pins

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

-- Distinct requested names and positions ensure that later exchanges
-- preserve earlier placements and every unrelated occurrence.
private theorem placements (nd : xs.Nodup) (spec : Bijective pins)
    (hit : pin profile xs pins = some ys) :
    xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed pins ys ∧
      ∀ j z : Nat, j ∉ pins.map Prod.fst → z ∉ pins.map Prod.snd →
      xs[j]? = some z → ys[j]? = some z := by
  induction pins generalizing xs with
  | nil =>
    cases hit
    exact ⟨.refl _,rfl,by simp [Placed],fun _ _ _ _ => id⟩
  | cons p pins ih =>
    obtain ⟨i,x⟩ := p
    simp only [Bijective,List.map_cons,List.nodup_cons] at spec
    obtain ⟨⟨fresh,left⟩,unused,right⟩ := spec
    rw [pin] at hit
    obtain ⟨zs,step,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨move,labels,assigned,keep⟩ := placed nd step
    obtain ⟨perm,same,done,prior⟩ := ih (move.nodup nd) ⟨left,right⟩ rest
    refine ⟨move.trans perm,labels.trans same,
      List.forall_mem_cons.mpr ⟨prior i x fresh unused assigned,done⟩,?_⟩
    intro j z other diff a
    simp only [List.map_cons,List.mem_cons,not_or] at other diff
    exact prior j z other.2 diff.2 (keep j z (Ne.symm other.1) (Ne.symm diff.1) a)

theorem pin_sound (nd : xs.Nodup) (spec : Bijective pins)
    (hit : pin profile xs pins = some ys) :
    xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed pins ys := by
  obtain ⟨perm,labels,done,_⟩ := placements nd spec hit
  exact ⟨perm,labels,done⟩

-- Distinct pins compose whenever each individual position and
-- name can be matched. Earlier exchanges preserve all marker classes.
private theorem independent (nd : xs.Nodup)
    (ok : ∀ t ∈ pins, ∃ ys, xs.Perm ys ∧ xs.map profile = ys.map profile ∧ ys[t.1]? = some t.2) :
    (pin profile xs pins).isSome := by
  induction pins generalizing xs with
  | nil => rfl
  | cons t ps ih =>
    obtain ⟨i,x⟩ := t
    obtain ⟨⟨ys,perm,labels,slot⟩,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨zs,step⟩ := possible perm labels slot
    obtain ⟨move,same,_⟩ := placed nd step
    rw [pin,step,Option.bind_some]
    apply ih (move.nodup nd)
    intro t mem
    obtain ⟨us,rest,valid,seen⟩ := tail t mem
    exact ⟨us,move.symm.trans rest,same.symm.trans valid,seen⟩

theorem pin_iff (nd : xs.Nodup) (spec : Bijective pins) :
    (pin profile xs pins).isSome ↔
      ∃ ys, xs.Perm ys ∧ xs.map profile = ys.map profile ∧ Placed pins ys := by
  constructor
  · intro found
    obtain ⟨ys,hit⟩ := Option.isSome_iff_exists.mp found
    exact ⟨ys,pin_sound nd spec hit⟩
  · rintro ⟨ys,perm,labels,goal⟩
    exact independent nd (fun _ h => ⟨ys,perm,labels,goal _ h⟩)

theorem pin_all {α : Type} (members : α → Pins) {ps : List α} (nd : xs.Nodup)
    (each : ∀ p ∈ ps, Bijective (members p) ∧ (pin profile xs (members p)).isSome) :
    (pin profile xs (ps.flatMap members)).isSome := by
  apply independent nd
  intro t mem
  obtain ⟨p,h,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨spec,hit⟩ := each p h
  obtain ⟨ys,perm,labels,done⟩ := (pin_iff nd spec).mp hit
  exact ⟨ys,perm,labels,done t inside⟩

-- Choosing one seed never commits the other slots to that seed.
theorem pin_rankable (nd : xs.Nodup) (spec : Bijective pins)
    (hit : pin profile xs pins = some ys) (zs : List Nat) :
    (rank (color profile pins) ys zs).isSome ↔
      (rank profile xs zs).isSome ∧ Placed pins zs := by
  obtain ⟨move,same,done⟩ := pin_sound nd spec hit
  have distinct := move.nodup nd
  rw [rankable distinct,rankable nd]
  constructor
  · rintro ⟨perm,order⟩
    obtain ⟨labels,fixed⟩ := (color_iff distinct perm done).mp order
    exact ⟨⟨move.trans perm,same.trans labels⟩,fixed⟩
  · rintro ⟨⟨perm,order⟩,fixed⟩
    have rest := move.symm.trans perm
    exact ⟨rest,(color_iff distinct rest done).mpr ⟨same.symm.trans order,fixed⟩⟩

#print axioms color_iff
#print axioms pin_rankable
#print axioms pin_sound
#print axioms pin_iff
#print axioms pin_all
#print axioms color_nil

private def signatures (i : Nat) := [i % 2]

#guard bases signatures [8,3,42,9] == [2,2,1,1]
#guard rank signatures [8,3,42,9] [42,9,8,3] == some [1,1,0,0]
#guard (rank signatures [8,3,42] [3,8,42]).isNone
#guard (rank signatures [8,3,42] [42,3,42]).isNone
#guard (rank signatures [8,3,42] [42,3,4]).isNone

-- A three-cycle moves the last requested name twice. Remaining
-- positions in both marker classes can still exchange independently.
#guard Id.run do
  let xs := [8,3,42,9,6,18,20]
  let pins := [(0,42),(2,6),(4,8)]
  let some ys := pin signatures xs pins | return false
  let read := rank (color signatures pins) ys
  return (read [42,9,6,3,8,20,18]).isSome &&
    (read [42,9,8,3,6,20,18]).isNone && (read [42,20,6,3,8,9,18]).isNone &&
    (pin signatures xs [(0,42),(1,6)]).isNone && (pin signatures xs [(0,12)]).isNone

#print axioms run
#print axioms complete
#print axioms rank_iff
#print axioms rankable
#print axioms cost
end No.Pattern.OrderCode
