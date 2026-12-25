import Capacity
import WindowOffsets

/- Values may be arbitrarily far apart. Only a position in the
   sorted union of the selected finite domains needs to fit a word. -/
namespace No.DynamicReplay.Capacity.Table
open Distinct

variable {t ids selected pins : List Nat} {v : Values} {d : Nat → Domain}
  {j x i k : Nat} {out : Nat → Bits}

-- A semantic window for each selected occurrence. No part of the
-- construction enumerates the gap between two distant domains.
def window (a : Domain) : List Nat :=
  match a.low,a.high with
  | some lo,some hi =>
    (List.range' lo.toNat (hi.toNat+1-lo.toNat)).filter a.allows
  | _,_ => []

def columns (d : Nat → Domain) (selected : List Nat) :=
  WindowOffsets.sorted (selected.flatMap fun i => window (d i))

def Finite (d : Nat → Domain) (selected : List Nat) :=
  ∀ i ∈ selected, (d i).low.isSome ∧ (d i).high.isSome

private theorem window_iff {a : Domain} (bounded : a.low.isSome ∧ a.high.isSome) :
    x ∈ window a ↔ a.allows x := by
  cases lo : a.low <;> cases hi : a.high <;> simp [lo,hi] at bounded
  simp only [window,lo,hi,List.mem_filter,List.mem_range'_1]
  refine and_iff_right_of_imp fun valid => ?_
  simp [Domain.allows,lo,hi] at valid
  omega

theorem columns_iff (bounded : Finite d selected) :
    x ∈ columns d selected ↔ ∃ i ∈ selected, (d i).allows x := by
  rw [columns,WindowOffsets.member,List.mem_flatMap]
  exact exists_congr fun i => and_congr_right fun h => window_iff (bounded i h)

theorem distinct (d selected) : (columns d selected).Nodup :=
  (WindowOffsets.ordered _).imp fun h => Nat.ne_of_lt h

-- Code exterior values injectively beyond the window. This leaves
-- the count of every original pin intact while pinRows omits it.
def code (t : List Nat) (x : Nat) := if x ∈ t then t.idxOf x else 64+x

private theorem at_column (one : t.Nodup) (hit : t[j]? = some x) : code t x = j := by
  rw [code,if_pos (List.mem_of_getElem? hit)]
  induction t generalizing j with
  | nil => contradiction
  | cons y ys ih =>
    cases j with
    | zero =>
      cases hit
      simp
    | succ j =>
      change ys[j]? = some x at hit
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp one
      have ne : y ≠ x := fun eq => fresh (eq.symm ▸ List.mem_of_getElem? hit)
      rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,ih tail hit]
      rfl

private theorem address (one : t.Nodup) (member : x ∈ t) : t[code t x]? = some x := by
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp member
  rwa [at_column one hit]

private theorem short (small : t.length ≤ 64) (member : x ∈ t) : code t x < 64 := by
  rw [code,if_pos member]
  exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr member) small

theorem injective (one : t.Nodup) (small : t.length ≤ 64) (x y : Nat)
    (same : code t x = code t y) : x = y := by
  by_cases l : x ∈ t
  · by_cases r : y ∈ t
    · have seen := address one l
      rw [same,address one r] at seen
      exact (Option.some.inj seen).symm
    · have := short small l
      rw [show code t y = 64+y by simp [code,r]] at same
      omega
  rw [show code t x = 64+x by simp [code,l]] at same
  by_cases r : y ∈ t
  · have := short small r
    omega
  rw [code,if_neg r] at same
  omega

-- Each original occurrence sees exactly the columns its domain owns.
def row (t : List Nat) (a : Domain) : Bits :=
  Tally.pack 64 (slots.filter fun j => t[j-1]?.any a.allows)

theorem bit (t : List Nat) (a : Domain) (bound : j < 64) :
    (row t a).getLsbD j = t[j]?.any a.allows := by
  change Tally.has (row t a) (j+1) = _
  rw [row,Tally.has_pack (by omega) (by omega)]
  simp [slots,List.mem_range'_1,show j + 1 < 1 + 64 by omega]

theorem pin (small : t.length ≤ 64) (x : Nat) :
    pinRows 0 [code t x] = if x ∈ t then [1#64 <<< t.idxOf x] else [] := by
  by_cases h : x ∈ t
  · have bound := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr h) small
    simp [pinRows,code,h,show t.idxOf x ≤ 63 by omega]
  · simp [pinRows,code,h]; omega

private theorem sorted_eq {xs ys : List Nat} (l : xs.Pairwise (· < ·))
    (r : ys.Pairwise (· < ·)) (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact (List.not_mem_nil ((same y).mpr List.mem_cons_self)).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.not_mem_nil ((same x).mp List.mem_cons_self)).elim
    | cons y ys =>
      obtain ⟨first,left⟩ := List.pairwise_cons.mp l
      obtain ⟨next,right⟩ := List.pairwise_cons.mp r
      have low := List.mem_cons.mp ((same x).mp List.mem_cons_self)
      have high := List.mem_cons.mp ((same y).mpr List.mem_cons_self)
      have eq : x = y := by grind
      subst y
      refine congrArg (x :: ·) (ih left right ?_)
      intro z
      by_cases h : z = x
      · subst z; exact ⟨fun p => (Nat.lt_irrefl _ (first _ p)).elim,
          fun p => (Nat.lt_irrefl _ (next _ p)).elim⟩
      simpa [h] using same z

theorem reordered {other : List Nat} (d) (order : selected.Perm other) :
    columns d selected = columns d other := by
  apply sorted_eq (WindowOffsets.ordered _) (WindowOffsets.ordered _)
  intro x
  rw [WindowOffsets.member,WindowOffsets.member]
  exact (order.flatMap_right _).mem_iff

-- Interpret every removed bit by lookup in the same table.
def removed (t : List Nat) (bits : Bits) : List Int :=
  (values bits).filterMap fun j => t[j-1]?.map Int.ofNat

theorem removed_iff (one : t.Nodup) (small : t.length ≤ 64) (bits : Bits) :
    (x : Int) ∈ removed t bits ↔ x ∈ t ∧ bits.getLsbD (code t x) := by
  rw [removed,List.mem_filterMap]
  constructor
  · rintro ⟨j,hit,slot⟩
    obtain ⟨z,read,same⟩ := Option.map_eq_some_iff.mp slot
    obtain rfl : z = x := Int.ofNat.inj same
    rw [at_column one read]
    exact ⟨List.mem_of_getElem? read,(List.mem_filter.mp hit).2⟩
  · rintro ⟨mem,bit⟩
    have bound := short small mem
    exact ⟨code t x+1,List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega),bit⟩,
      by simp [address one mem]⟩

def publish (d : Nat → Domain) (selected t : List Nat) (out : Nat → Bits) (i : Nat) :=
  if i ∈ selected then
    let gone := removed t (row t (d i) &&& ~~~out i)
    {d i with excluded := (d i).excluded ++ gone}
  else d i

-- Equality of *all* original membership decisions, even at exterior
-- values and untouched wires. A shared wire gets one exclusion list.
theorem published (one : t.Nodup) (small : t.length ≤ 64) :
    (publish d selected t out i).allows x ↔
      (d i).allows x ∧ (i ∈ selected → x ∈ t → (out i).getLsbD (code t x)) := by
  by_cases wire : i ∈ selected
  · have aux : (publish d selected t out i).allows x ↔ (d i).allows x ∧
        (x:Int) ∉ removed t (row t (d i) &&& ~~~out i) := by
      simp [publish,wire,Domain.allows,List.mem_append,and_assoc]
    rw [aux,removed_iff one small]
    by_cases member : x ∈ t
    · have bound := short small member
      rw [BitVec.getLsbD_and,bit _ _ bound,address one member,BitVec.getLsbD_not]
      simp [bound,wire,member]
      grind
    · simp [member]
  · simp [publish,wire]

def applyCuts (k : Nat) (d : Nat → Domain) (ids pins : List Nat) (cuts : List Bits) :=
  let t := columns d ids
  let masks := fun i => row t (d i)
  (restrict k 0 ids (pins.map (code t)) masks cuts masks).map (publish d ids t)

-- The next independent block can start from these updated domains.
-- Omitted rows stay out of this check, even if their domains are open.
theorem preserve {xs kept : List Nat} (source : holds k xs) (group : xs.Perm (ids.map v ++ pins))
    (part : kept.Sublist ids) (order : selected.Perm kept) (bounded : Finite d selected)
    (small : (columns d selected).length ≤ 64)
    (admitted : ∀ i ∈ ids, (d i).allows (v i)) (cuts : List Bits) :
    ∃ next, applyCuts k d selected pins cuts = some next ∧
      (∀ i, (d i).allows (v i) → (next i).allows (v i)) ∧
      ∀ i ∉ selected, next i = d i := by
  let t := columns d selected
  have one : t.Nodup := distinct d selected
  have fits : t.length ≤ 64 := small
  have ready : Kept 0 selected (code t ∘ v) (fun i => row t (d i)) := by
    intro i mem
    have live := admitted i (part.subset (order.subset mem))
    have key : v i ∈ t := (columns_iff bounded).mpr ⟨i,mem,live⟩
    have bound := short fits key
    refine List.mem_map.mpr ⟨code t (v i)+1,List.mem_filter.mpr
      ⟨List.mem_range'_1.mpr (by omega),?_⟩,by simp⟩
    change (row t (d i)).getLsbD (code t (v i)) = true
    rw [bit _ _ bound,address one key]; exact live
  obtain ⟨_,_,out,accepted,kept⟩ :=
    mapped source group part order (code t) (injective one small) ready cuts
  refine ⟨publish d selected t out,?_,fun i valid => (published one small).mpr ⟨valid,?_⟩,
    fun i outside => by simp [publish,outside]⟩
  · simp [applyCuts,accepted,t]
  intro mem _
  obtain ⟨j,hit,same⟩ := List.mem_map.mp (kept i mem)
  rw [show code t (v i) = j-1 by simpa using same.symm]
  exact (List.mem_filter.mp hit).2

-- Compare proposals by their members. Repeated cuts and a change
-- in discovery order have the same effect on the original masks.
private def load (ids pins : List Nat) (rows : Nat → Bits) (cut : Bits) :=
  (ids.map rows ++ pinRows 0 pins).countP fun r => (r &&& ~~~cut) == 0

private theorem effect (rows keep : Nat → Bits) (cuts : List Bits) :
    restrict k 0 selected pins rows cuts keep = some out ↔
    (∀ c ∈ cuts, load selected pins rows c ≤ k * (values c).length) ∧
    ∀ i j, j < 64 → ((out i).getLsbD j ↔ (keep i).getLsbD j ∧
      ∀ c ∈ cuts, load selected pins rows c = k * (values c).length →
        rows i &&& ~~~c ≠ 0 → i ∈ selected → ¬ c.getLsbD j) := by
  induction cuts generalizing keep with
  | nil =>
    simp only [restrict,Option.some.injEq,List.not_mem_nil,false_implies,forall_const,true_and,and_true]
    exact ⟨fun h => by simp [h],fun h => funext fun i =>
      BitVec.eq_of_getLsbD_eq fun j hj => Bool.eq_iff_iff.mpr (h i j hj).symm⟩
  | cons c cuts ih =>
    rw [restrict]
    simp only [List.forall_mem_cons,load]
    split
    · next h => exact ⟨fun bad => by contradiction, fun ok => (Nat.not_le.mpr h ok.1.1).elim⟩
    · next h =>
      rw [ih]
      simp only [load,Nat.le_of_not_gt h,true_and]
      apply and_congr_right
      intro _
      refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hi => ?_
      dsimp
      split <;> simp [hi] at * <;> grind

theorem invariant {other fixed : List Nat} {a b : List Bits} (order : selected.Perm other)
    (pinsOrder : pins.Perm fixed) (same : ∀ c, c ∈ a ↔ c ∈ b) :
    applyCuts k d selected pins a = applyCuts k d other fixed b := by
  have counts (rows c t) :
      load selected (pins.map (code t)) rows c = load other (fixed.map (code t)) rows c := by
    rw [load,load,List.countP_append,List.countP_append,pin_count,pin_count,
      (order.map rows).countP_eq,(pinsOrder.map (code t)).countP_eq]
  have pub (t) : publish d selected t = publish d other t := by
    funext current i
    simp only [publish,order.mem_iff]
  rw [applyCuts,applyCuts,reordered d order,pub]
  apply congrArg (Option.map _)
  apply Option.ext
  intro x
  simp only [effect,counts,same,order.mem_iff]

-- Two reads of wire 9 consume both places at 3. The two equal pins
-- have columns only in the larger projection. Preserve prior holes
-- and leave wire 7 untouched in both projections.
#guard Id.run do
  let far : Nat := 2^300+7
  let d : Nat → Domain
    | 9 => ⟨some 2,some 4,[2,4]⟩
    | 4 => ⟨some 3,some 5,[4,4]⟩
    | 2 => ⟨some far,some (far+2),[far+1]⟩
    | _ => ⟨none,none,[42]⟩
  let run := fun ids =>
    let t := columns d ids
    let masks := fun i => row t (d i)
    let pins := [far,far].map (code t)
    let cuts := ids.map masks ++ pinRows 0 pins
    applyCuts 2 d ids [far,far] cuts
  let some localRows := run [9,9,4] | return false
  let some fewer := run [4,9] | return false
  let some full := run [2,9,4,9] | return false
  return columns d [9,9,4,2] == [3,5,far,far+2] &&
    (localRows 2).allows far && !(full 2).allows far && (full 2).allows (far+2) &&
    !(full 2).allows (far+1) && !(full 4).allows 3 && (full 4).allows 5 &&
    !(localRows 4).allows 3 && (fewer 4).allows 3 &&
    (full 7).allows 3 && !(full 7).allows 42

#print axioms columns_iff
#print axioms injective
#print axioms bit
#print axioms pin
#print axioms removed_iff
#print axioms reordered
#print axioms invariant
#print axioms published
#print axioms preserve
end No.DynamicReplay.Capacity.Table
