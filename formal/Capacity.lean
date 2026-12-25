import DistinctSupport

/- Value semantics of the bundled LF count rules. A hit uses one
   place, a miss requires unequal values, and the first copy needs
   positive capacity even when the tail is empty. -/
namespace No.DynamicReplay.Capacity
open Distinct

def copies (k x : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | i, y::ys => if y = x then i < k ∧ copies k x (i+1) ys else copies k x i ys

def holds (k : Nat) : List Nat → Prop
  | [] => True
  | x::xs => 0 < k ∧ copies k x 1 xs ∧ holds k xs

private theorem copies_iff {i k : Nat} (start : i ≤ k) (x xs) :
    copies k x i xs ↔ i + xs.count x ≤ k := by
  induction xs generalizing i with
  | nil => simpa [copies] using start
  | cons y ys ih =>
    by_cases same : y = x
    · subst y
      by_cases room : i < k
      · simp [copies,room,ih room]; omega
      · simp [copies,room]; omega
    · simp [copies,same,ih start]

theorem holds_iff (k : Nat) (xs : List Nat) : holds k xs ↔ AtMost k xs := by
  induction xs with
  | nil => simp [holds,AtMost]
  | cons x xs ih =>
    rw [holds,ih]
    constructor
    · rintro ⟨room,check,rest⟩ y
      have bound := (copies_iff room x xs).mp check
      by_cases same : x = y
      · subst y; rw [List.count_cons]; simp; omega
      · simpa [List.count_cons,same] using rest y
    · intro ok
      have bound := ok x
      simp at bound
      exact ⟨by omega,(copies_iff (by omega) x xs).mpr (by omega),
        fun y => Nat.le_trans List.count_le_count_cons (ok y)⟩

theorem one (xs) : holds 1 xs ↔ xs.Nodup := (holds_iff ..).trans atMost_one

variable {ids pins : List Nat} {v : Values} {k base : Nat}

-- Repeated free IDs read the same value. Each position counts.
theorem multiplicities (ok : AtMost k (ids.map v ++ pins)) :
    AtMost k ids ∧ AtMost k pins := by
  constructor
  · intro i
    have more : ids.count i ≤ (ids.map v).count (v i) := by
      rw [List.count_eq_countP,List.count_eq_countP,List.countP_map]
      apply List.countP_mono_left
      simp; grind
    have total := ok (v i)
    rw [List.count_append] at total
    omega
  · intro x
    have total := ok x
    rw [List.count_append] at total
    omega

abbrev Bits := BitVec 64

def absolute (base : Nat) (row : Bits) :=
  (values row).map fun j => base + (j-1)

def Kept (base : Nat) (ids : List Nat) (v : Values) (rows : Nat → Bits) :=
  ∀ i ∈ ids, v i ∈ absolute base (rows i)

private theorem remove {row cut : Bits} {x : Nat}
    (present : x ∈ absolute base row) (outside : x ∉ absolute base cut) :
    x ∈ absolute base (row &&& ~~~cut) := by
  obtain ⟨j,hit,rfl⟩ := List.mem_map.mp present
  obtain ⟨slot,on⟩ := List.mem_filter.mp hit
  have off : ¬ Tally.has cut j :=
    fun h => outside (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨slot,h⟩,rfl⟩)
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp slot
  refine List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨slot,?_⟩,rfl⟩
  simp [Tally.has] at on off
  simp only [Tally.has,BitVec.getLsbD_and,BitVec.getLsbD_not,on,off,
    decide_eq_true (show j-1 < 64 by omega)]
  rfl

-- Count a fixed value as a singleton row if it lies in the common
-- window. A pin outside the window can never belong to such a cut.
def pinRows (base : Nat) (pins : List Nat) :=
  (pins.filter fun x => base ≤ x && x ≤ base + 63).map fun x => 1#64 <<< (x-base)

private theorem single {cut : Bits} {i : Nat} (hi : i < 64) :
    (1#64 <<< i) &&& ~~~cut = 0 ↔ cut.getLsbD i := by
  constructor
  · intro zero
    have bit := congrArg (fun w : Bits => w.getLsbD i) zero
    simpa [hi] using bit
  · intro bit
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases same : i = j
    · subst j; simp [bit,hi]
    · simp [hj]
      grind

theorem pin_count (base : Nat) (pins : List Nat) (cut : Bits) :
    (pinRows base pins).countP (fun r => (r &&& ~~~cut) == 0) =
      pins.countP (absolute base cut).contains := by
  rw [pinRows,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_def,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.contains_iff_mem,absolute,List.mem_map,values,List.mem_filter,slots,List.mem_range'_1,
    Tally.has]
  constructor
  · rintro ⟨zero,lo,hi⟩
    exact ⟨x-base+1,⟨by omega,by simpa using (single (by omega : x-base < 64)).mp zero⟩,
      by omega⟩
  · rintro ⟨j,⟨bound,on⟩,eq⟩
    refine ⟨(single (by omega : x-base < 64)).mpr ?_,by omega⟩
    rwa [show x-base = j-1 by omega]

-- Each cut reads the original masks. Deletions accumulate in the
-- current masks, shared by all reads of the same wire.
def restrict (k base : Nat) (ids pins : List Nat) (rows : Nat → Bits) :
    List Bits → (Nat → Bits) → Option (Nat → Bits)
  | [], keep => some keep
  | cut::cuts, keep =>
    let confined := fun i => (rows i &&& ~~~cut) == 0
    let n := (ids.map rows ++ pinRows base pins).countP fun r => (r &&& ~~~cut) == 0
    let places := k * (values cut).length
    if n > places then none
    else restrict k base ids pins rows cuts fun i =>
      if n = places && !confined i && ids.contains i then keep i &&& ~~~cut else keep i

theorem survives {rows : Nat → Bits} (ok : AtMost k (ids.map v ++ pins))
    (original : Kept base ids v rows) (cuts : List Bits) :
    ∃ out, restrict k base ids pins rows cuts rows = some out ∧ Kept base ids v out := by
  suffices ∀ keep, Kept base ids v keep →
      ∃ out, restrict k base ids pins rows cuts keep = some out ∧ Kept base ids v out from
    this rows original
  induction cuts with
  | nil => exact fun keep live => ⟨keep,rfl,live⟩
  | cons cut cuts ih =>
    intro keep live
    let confined := fun i => (rows i &&& ~~~cut) == 0
    have bound := ok.cut (absolute base cut) confined (by
      intro i member inside
      obtain ⟨j,hit,eq⟩ := List.mem_map.mp (original i member)
      exact List.mem_map.mpr ⟨j,confined_value hit (eq_of_beq inside),eq⟩)
    rw [show (absolute base cut).length = (values cut).length by simp [absolute]] at bound
    dsimp only [confined] at bound
    rw [restrict]
    simp only [List.countP_append,pin_count,List.countP_map,Function.comp_def]
    rw [if_neg (Nat.not_lt.mpr bound.1)]
    apply ih
    intro i member
    dsimp only
    split
    · rename_i test
      obtain ⟨tight,_⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨full,external⟩ := Bool.and_eq_true_iff.mp tight
      exact remove (live i member)
        (bound.2 (of_decide_eq_true full) i member (by simpa [confined] using external))
    · exact live i member

-- Free rows retain only their own exclusions. A pin need not have
-- exhausted its capacity.
theorem projected {d : Nat → Domain} {limit : Nat}
    (fit : ∀ i ∈ ids, fits limit base (d i))
    (admitted : ∀ i ∈ ids, (d i).allows (v i)) :
    Kept base ids v (words base [] d) := by
  intro i member
  obtain ⟨lo,hi,_⟩ := bounds (fit i member) (admitted i member)
  let j := v i-base+1
  have same : base + (j-1) = v i := by unfold j; omega
  have slot : j ∈ slots := List.mem_range'_1.mpr (by unfold j; omega)
  rw [words_eq]
  refine List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨slot,?_⟩,same⟩
  rw [Tally.has_pack (by unfold j;omega) (by unfold j;omega),List.contains_iff_mem,mem_residual]
  exact ⟨slot,by rw [same]; exact admitted i member,by simp⟩

-- Two reads of wire 9 and two equal pins exhaust separate values.
-- A third pin outside the window leaves every local value alone.
#guard Id.run do
  let rows := fun i => if i = 9 then 1#64 else 7#64
  let run := fun ids => restrict 2 10 ids [11,11,200] rows [1,2] rows
  let some allowed := run [9,9,4] | return false
  return allowed 9 == 1 && allowed 4 == 4 && allowed 3 == rows 3 && (run [9,9,9,4]).isNone

-- Dropping positions weakens every multiplicity constraint. Changing
-- coordinates must not merge values, including any exterior pins.
private theorem encode {xs : List Nat} (ok : AtMost k xs) (code : Nat → Nat)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, code x = code y → x = y) :
    AtMost k (xs.map code) := by
  intro z
  by_cases present : z ∈ xs.map code
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp present
    apply Nat.le_trans _ (ok x)
    rw [List.count_eq_countP,List.count_eq_countP,List.countP_map]
    apply List.countP_mono_left
    intro y hy eq
    exact beq_iff_eq.mpr (unique y hy x hx (beq_iff_eq.mp eq))
  · rw [List.count_eq_zero.mpr present]
    exact Nat.zero_le _

-- Sorting a sublist of occurrences may place repeated reads of an
-- ID in a different order. The multiplicity of each value is bounded.
theorem mapped {xs kept selected : List Nat} {rows : Nat → Bits}
    (source : holds k xs) (group : xs.Perm (ids.map v ++ pins))
    (part : kept.Sublist ids) (order : selected.Perm kept) (code : Nat → Nat)
    (unique : ∀ x y, code x = code y → x = y)
    (ready : Kept base selected (code ∘ v) rows) (cuts : List Bits) :
    AtMost k ids ∧ AtMost k pins ∧
    ∃ out, restrict k base selected (pins.map code) rows cuts rows = some out ∧
      Kept base selected (code ∘ v) out := by
  have all : AtMost k (ids.map v ++ pins) := fun x => by
    rw [← List.perm_iff_count.mp group x]
    exact (holds_iff ..).mp source x
  have sub : AtMost k (selected.map v ++ pins) := fun x => by
    rw [List.perm_iff_count.mp ((order.map v).append_right pins) x]
    exact Nat.le_trans (((part.map v).append_right pins).count_le x) (all x)
  have coded := encode sub code (fun x _ y _ => unique x y)
  rw [List.map_append,List.map_map] at coded
  exact ⟨(multiplicities all).1,(multiplicities all).2,survives coded ready cuts⟩

-- Splitting the LF list into free and fixed occurrences may reorder
-- them. The assignment and every multiplicity remain the original ones.
theorem preserve {d : Nat → Domain} {limit : Nat} {xs : List Nat}
    (source : holds k xs) (group : xs.Perm (ids.map v ++ pins))
    (fit : ∀ i ∈ ids, fits limit base (d i))
    (admitted : ∀ i ∈ ids, (d i).allows (v i)) (cuts : List Bits) :
    AtMost k ids ∧ AtMost k pins ∧
    ∃ out, restrict k base ids pins (words base [] d) cuts (words base [] d) = some out ∧
      Kept base ids v out := by
  simpa using mapped source group (List.Sublist.refl ids) (.refl _) id
    (fun _ _ h => h) (projected fit admitted) cuts

-- A distinct scan table assigns each original ID its recorded position.
theorem position {t : List Nat} {j x : Nat} (one : t.Nodup) (hit : t[j]? = some x) :
    t.idxOf x = j := by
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

-- The first-answer probe assigns one successor to each distinct
-- free representative in scan order. The prior is arbitrary there.
def fresh (roots : List Nat) (high : Nat) (prior : Values) : Values :=
  fun i => if i ∈ roots then high + 1 + roots.idxOf i else prior i

def fixed (roots : List Nat) (prior : Values) (xs : List Nat) :=
  (xs.filter fun i => !roots.contains i).map prior

private theorem fresh_group {roots xs : List Nat} {high : Nat} {prior : Values}
    (once : roots.Nodup) (bound : ∀ x ∈ fixed roots prior xs, x ≤ high) :
    holds k (xs.map (fresh roots high prior)) ↔
      AtMost k (xs.filter roots.contains) ∧ AtMost k (fixed roots prior xs) := by
  let v := fresh roots high prior
  let ids := xs.filter roots.contains
  let pins := fixed roots prior xs
  have partition : (ids.map v ++ pins).Perm (xs.map v) := by
    have perm := (List.filter_append_perm roots.contains xs).map v
    rw [List.map_append] at perm
    have same : (xs.filter fun i => !roots.contains i).map v = pins := by
      apply List.map_congr_left
      intro i hit
      have out : i ∉ roots := by simpa using (List.mem_filter.mp hit).2
      simp [v,fresh,out]
    rwa [same] at perm
  have slot {i} (hit : i ∈ ids) : roots[roots.idxOf i]? = some i := by
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp (List.contains_iff_mem.mp (List.mem_filter.mp hit).2)
    rwa [position once read]
  have next (i) (hit : i ∈ ids) : v i = high + 1 + roots.idxOf i :=
    if_pos (List.contains_iff_mem.mp (List.mem_filter.mp hit).2)
  rw [holds_iff,show AtMost k (xs.map v) ↔ AtMost k (ids.map v ++ pins) by
    simp only [AtMost,List.perm_iff_count.mp partition]]
  refine ⟨multiplicities,?_⟩
  rintro ⟨free,known⟩ x
  rw [List.count_append]
  by_cases small : x ≤ high
  · have miss : x ∉ ids.map v := by
      intro hit
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
      have := next i mem
      omega
    rw [List.count_eq_zero.mpr miss,Nat.zero_add]
    exact known x
  · have miss : x ∉ pins := fun hit => small (bound x hit)
    rw [List.count_eq_zero.mpr miss,Nat.add_zero]
    apply encode free v _ x
    intro a ha b hb eq
    rw [next a ha,next b hb,Nat.add_left_cancel_iff] at eq
    exact Option.some.inj ((slot ha).symm.trans (eq.symm ▸ slot hb))

-- A single assignment serves the entire store. Lower bounds are
-- strict. Either direction of a literal disequality excludes a value.
theorem completion (roots : List Nat) (high : Nat) (prior : Values)
    (groups : List (Nat × List Nat)) (lower excluded : List (Nat × Nat))
    (once : roots.Nodup)
    (bound : ∀ g ∈ groups, ∀ x ∈ fixed roots prior g.2, x ≤ high)
    (guards : ∀ a ∈ lower ++ excluded, a.1 ∈ roots ∧ a.2 ≤ high) :
    let v := fresh roots high prior
    roots.map v = List.range' (high+1) roots.length ∧
    (∀ i ∉ roots, v i = prior i) ∧
    (((∀ g ∈ groups, holds g.1 (g.2.map v)) ∧
       (∀ a ∈ lower, a.2 < v a.1) ∧ (∀ a ∈ excluded, v a.1 ≠ a.2)) ↔
      ∀ g ∈ groups, AtMost g.1 (g.2.filter roots.contains) ∧ AtMost g.1 (fixed roots prior g.2)) := by
  intro v
  have above (a) (hit : a ∈ lower ++ excluded) : a.2 < v a.1 := by
    obtain ⟨mem,le⟩ := guards a hit
    simp only [v,fresh,if_pos mem]
    omega
  refine ⟨List.ext_getElem (by simp) ?_,fun i miss => if_neg miss,?_,?_⟩
  · intro j h _
    have inside : j < roots.length := by simpa using h
    simp [v,fresh,List.getElem_mem inside,position once (List.getElem?_eq_getElem inside)]
  · exact fun ok g h => (fresh_group once (bound g h)).mp (ok.1 g h)
  · exact fun ok => ⟨fun g h => (fresh_group once (bound g h)).mpr (ok g h),
      fun a h => above a (List.mem_append_left _ h),
      fun a h => Ne.symm (Nat.ne_of_lt (above a (List.mem_append_right _ h)))⟩

-- Starting below a participating pin admits a collision at capacity one.
#guard Id.run do
  let trial := fun high => [7,4].map (fresh [7] high (fun _ => 1))
  return !decide (trial 0).Nodup && decide (trial 1).Nodup

#print axioms completion
#print axioms mapped
#print axioms holds_iff
#print axioms one
#print axioms multiplicities
#print axioms pin_count
#print axioms projected
#print axioms survives
#print axioms preserve
end No.DynamicReplay.Capacity
