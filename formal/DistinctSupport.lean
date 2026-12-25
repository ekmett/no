import DynamicReplay

/- A complete assignment gives each named wire a distinct value.
   The domains may overapproximate those allowed by the other goals. -/
namespace No.DynamicReplay.Distinct

structure Complete (a : Observations) (ids : List Nat) (v : Values) : Prop where
  different : (ids.map v).Nodup
  allowed : ∀ i ∈ ids, v i ∈ a i

variable {a : Observations} {ids rows : List Nat} {v : Values} {pool : Mask}

-- Remove one available value per different entry. A cover does not
-- have to be minimal, sorted or even free of duplicates.
private theorem capacity {xs ys : List Nat} (different : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp different
    have hit := sub (List.mem_cons_self ..)
    have smaller : xs ⊆ ys.erase x := by
      intro j inside
      have ne : j ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ inside))
    have bound := ih tail smaller
    have pos := List.length_pos_of_mem hit
    rw [List.length_erase_of_mem hit] at bound
    simp only [List.length_cons]
    omega

-- A subset may be listed in a different order from the input cells.
theorem Complete.select (ok : Complete a ids v) (sub : rows ⊆ ids) (once : rows.Nodup) :
    Complete a rows v := by
  have pair : ids.Pairwise (fun i j => v i ≠ v j) := List.pairwise_map.mp ok.different
  have unique : ∀ ⦃i⦄, i ∈ ids → ∀ ⦃j⦄, j ∈ ids → i ≠ j → v i ≠ v j :=
    List.Pairwise.forall_of_forall_of_flip (R:=fun i j => i ≠ j → v i ≠ v j)
      (fun _ _ ne => (ne rfl).elim)
      (by apply pair.imp; exact fun h _ => h) (by apply pair.imp; exact fun h _ => Ne.symm h)
  exact ⟨List.pairwise_map.mpr (once.imp_of_mem (fun l r => unique (sub l) (sub r))),
    fun _ h => ok.allowed _ (sub h)⟩

-- Hall's necessary inequality. At equality no value can go unused.
theorem Complete.hall (ok : Complete a ids v) (cover : ∀ i ∈ ids, a i ⊆ pool) :
    ids.length ≤ pool.length ∧ (pool.length = ids.length → pool ⊆ ids.map v) := by
  have incl : ids.map v ⊆ pool := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact cover i hi (ok.allowed i hi)
  refine ⟨by simpa using capacity ok.different incl,?_⟩
  intro tight j member
  by_cases used : j ∈ ids.map v
  · exact used
  have tooMany := capacity (List.nodup_cons.mpr ⟨used,ok.different⟩)
    (ys := pool) (by simp [List.cons_subset,member,incl])
  simp [tight] at tooMany
  omega

def Keeps (ids : List Nat) (v : Values) : Support → Prop
  | .stable => True
  | .missing => False
  | .forced i x => i ∈ ids ∧ v i = x

theorem Complete.supported (ok : Complete a ids v) (full : pool ⊆ ids.map v) :
    Keeps ids v (support a ids pool) := by
  induction pool with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨i,member,rfl⟩ := List.mem_map.mp (full (List.mem_cons_self ..))
    have supported : i ∈ hits a ids (v i) := by simp [hits,member,ok.allowed i member]
    rw [support]
    split
    · rename_i eq
      simp [eq] at supported
    · rename_i j eq
      simp [eq] at supported
      subst j
      exact ⟨member,rfl⟩
    · exact ih (fun _ h => full (List.mem_cons_of_mem _ h))

-- The support scan is justified only at saturation.
def classify (a : Observations) (ids : List Nat) (pool : Mask) : Support :=
  if pool.length < ids.length then .missing
  else if pool.length = ids.length then support a ids pool
  else .stable

theorem Complete.safe (ok : Complete a ids v) (cover : ∀ i ∈ ids, a i ⊆ pool) :
    Keeps ids v (classify a ids pool) := by
  obtain ⟨bound,tight⟩ := ok.hall cover
  rw [classify,if_neg (Nat.not_lt.mpr bound)]
  split
  · exact ok.supported (tight (by assumption))
  · trivial

-- A domain with more distinct values than all previously placed
-- cells has a vacant value. Its position in the input is irrelevant.
theorem vacant {domain taken : Mask} (distinct : domain.Nodup)
    (wide : taken.length < domain.length) : ∃ x ∈ domain, x ∉ taken := by
  by_cases free : ∃ x ∈ domain, x ∉ taken
  · exact free
  have sub : domain ⊆ taken := fun x hx => by
    by_cases present : x ∈ taken
    · exact present
    · exact (free ⟨x,hx,present⟩).elim
  exact (Nat.not_le_of_gt wide (capacity distinct sub)).elim

open Tally

-- The existing tally numbers its low bit 1. Here this bit denotes
-- the common base, which may be zero.
def slots : Mask := List.range' 1 64
def values (word : BitVec 64) := slots.filter (has word)
def union (a : Observations) (ids : List Nat) :=
  slots.filter fun j => decide (0 < (hits a ids j).length)

theorem mem_union {j : Nat} :
    j ∈ union a ids ↔ j ∈ slots ∧ ∃ i ∈ ids, j ∈ a i := by
  simp only [union,List.mem_filter,decide_eq_true_eq,List.length_pos_iff_exists_mem]
  simp [hits]

-- pending starts with all bits. Its complement is exactly the
-- mask of values shared by two or more occurrences.
def tally (words : Nat → BitVec 64) (ids : List Nat) :=
  ids.foldl (fun t i => push t (words i)) (Counts.mk 0 (~~~0))

theorem push_shared (t : Counts 64) (bits : BitVec 64) :
    (push t bits).once = t.once ||| bits ∧
    ~~~(push t bits).pending = ~~~t.pending ||| (t.once &&& bits) := by
  refine ⟨rfl,?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  simp [push,bound]

theorem tally_ok (a : Observations) (ids : List Nat) :
    (tally (fun i => pack 64 (a i)) ids).correct a ids slots := by
  have aux (seen : List Nat) (t : Counts 64) (ok : t.correct a seen slots) :
      (ids.foldl (fun t i => push t (pack 64 (a i))) t).correct a (seen ++ ids) slots := by
    induction ids generalizing seen t with
    | nil => simpa
    | cons i ids ih => simpa using ih _ _ (push_ok ok i)
  apply aux [] ⟨0,~~~0⟩ (by
    intro j lo hi
    simp only [has,BitVec.getLsbD_not]
    simp [hits,slots,List.mem_range'_1,show j - 1 < 64 by omega]
    omega)

-- A failed search proposes only a value set. Count occurrences in
-- the original list, including equal masks at distinct positions.
def shortage (rows : List (BitVec 64)) (seen : BitVec 64) : Support :=
  let confined := rows.countP fun bits => (bits &&& ~~~seen) == 0
  if (values seen).length < confined then .missing else .stable

theorem Complete.no_shortage (ok : Complete a ids v) (inside : ∀ i ∈ ids, a i ⊆ slots)
    (seen : BitVec 64) : shortage (ids.map fun i => pack 64 (a i)) seen = .stable := by
  rw [shortage,List.countP_eq_length_filter,List.filter_map,List.length_map]
  let rows := ids.filter fun i => (pack 64 (a i) &&& ~~~seen) == 0
  have sub : rows.Sublist ids := List.filter_sublist
  have selected : Complete a rows v :=
    ⟨ok.different.sublist (sub.map v),fun i h => ok.allowed i (sub.subset h)⟩
  have cover : ∀ i ∈ rows, a i ⊆ values seen := by
    intro i member j allowed
    have bound := inside i (sub.subset member) allowed
    have zero : pack 64 (a i) &&& ~~~seen = 0 :=
      eq_of_beq (List.mem_filter.mp member).2
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp bound
    have on := (has_pack (v:=j) (w:=64) (by omega) (by omega) (a i)).trans
      (List.contains_iff_mem.mpr allowed)
    have off := congrArg (fun w : BitVec 64 => w.getLsbD (j-1)) zero
    refine List.mem_filter.mpr ⟨bound,?_⟩
    simp [has] at on ⊢
    simp [on,show j-1 < 64 by omega] at off
    exact off
  exact if_neg (Nat.not_lt.mpr (selected.hall cover).1)

-- Ascending set positions model popcount and the least set bit.
-- Tally.finish looks up the first supporting wire in the original order.
def packed (words : Nat → BitVec 64) (ids : List Nat)
    (failed : Option (BitVec 64) := none) : Support :=
  let t := tally words ids
  let vs := values t.once
  let unique := t.once &&& t.pending
  if vs.length < ids.length then .missing
  else match failed with
    | some seen => shortage (ids.map words) seen
    | none =>
      if vs.length = ids.length then finish words ids ⟨t.once,unique⟩ vs
      else .stable

theorem packed_eq (a : Observations) (ids : List Nat) :
    packed (fun i => pack 64 (a i)) ids = classify a ids (union a ids) := by
  let t := tally (fun i => pack 64 (a i)) ids
  have ok : t.correct a ids slots := tally_ok a ids
  have same : values t.once = union a ids := by
    apply List.filter_congr
    intro j mem
    simp only [slots,List.mem_range'_1] at mem
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact (ok j (by omega) (by omega)).1
  have masked : (Counts.mk t.once (t.once &&& t.pending)).correct a ids (values t.once) := by
    intro j lo hi
    obtain ⟨once,pending⟩ := ok j lo hi
    refine ⟨once,?_⟩
    simp only [values,List.mem_filter,has,BitVec.getLsbD_and,Bool.and_eq_true] at *
    grind
  have range : ∀ j ∈ values t.once, 0 < j ∧ j ≤ 64 := by
    intro j h
    simp only [values,slots,List.mem_filter,List.mem_range'_1] at h
    omega
  rw [packed,classify,←same]
  simp only [t] at masked range
  simp only [t,finish_eq masked range _ (fun _ h => h)]

theorem slack (more : (union a ids).length > ids.length) :
    packed (fun i => pack 64 (a i)) ids = .stable := by
  rw [packed_eq,classify]
  rw [if_neg (Nat.not_lt.mpr (Nat.le_of_lt more)),if_neg (Nat.ne_of_gt more)]

-- No assumption about how a search chooses a candidate, or even
-- whether it found a matching when it returned no candidate.
theorem Complete.packed_safe (ok : Complete a ids v) (inside : ∀ i ∈ ids, a i ⊆ slots)
    (failed : Option (BitVec 64)) :
    Keeps ids v (packed (fun i => pack 64 (a i)) ids failed) := by
  have cover : ∀ i ∈ ids, a i ⊆ union a ids := by
    intro i hi j hit
    exact mem_union.mpr ⟨inside i hi hit,i,hi,hit⟩
  have normal := ok.safe cover
  rw [←packed_eq] at normal
  cases failed with
  | none => exact normal
  | some seen =>
    simp only [packed] at normal ⊢
    split at normal <;> rename_i test
    · contradiction
    · rw [if_neg test,ok.no_shortage inside seen]
      trivial

-- Keep original values and pins in natural coordinates. Translate
-- each row into the one-based window consumed by Domain.project.
def shift (base : Nat) (pins : Mask) (d : Domain) : Domain :=
  let move := fun x : Int => x + 1 - base
  ⟨d.low.map move,d.high.map move,(d.excluded ++ pins.map Int.ofNat).map move⟩

def fits (limit base : Nat) (d : Domain) : Bool :=
  d.low.any (fun x : Int => (base:Int) ≤ x && x ≤ (limit:Int)) &&
  d.high.any (fun x : Int => 0 ≤ x && x ≤ (limit:Int) && x ≤ (base : Int) + 63)

def residual (base : Nat) (pins : Mask) (d : Nat → Domain) :=
  masks (Domain.bounds fun i => shift base pins (d i)) 64

def index (base : Nat) (v : Values) : Values := fun i => v i - base + 1

def decode (base : Nat) : Support → Support
  | .forced i j => .forced i (base + (j-1))
  | result => result

def words (base : Nat) (pins : Mask) (d : Nat → Domain) :=
  fun i => (shift base pins (d i)).project 64 (by decide)

-- The caller chooses a common base from representable lower bounds.
-- After an exact 65th row no later row is needed. A missing or wide
-- earlier mask gives no permission to reject.
def injection (limit base : Nat) (d : Nat → Domain) (pins ids : List Nat)
    (failed : Option (BitVec 64)) : Support :=
  if (ids.take 65).all (fun i => fits limit base (d i)) then
    if ids.length > 64 then .missing
    else decode base (packed (words base pins d) ids failed)
  else .stable

variable {base limit : Nat} {pins : Mask} {d : Nat → Domain}

theorem words_eq (base : Nat) (pins : Mask) (d : Nat → Domain) :
    words base pins d = fun i => pack 64 (residual base pins d i) :=
  funext (Domain.project_eq (by decide : 64 ≤ 64) (fun i => shift base pins (d i)))

theorem mem_residual (i j : Nat) :
    j ∈ residual base pins d i ↔ j ∈ slots ∧
      (d i).allows (base + (j-1)) ∧ base + (j-1) ∉ pins := by
  simp only [residual,masks,List.mem_filter,slots,Domain.bounds]
  apply and_congr_right
  intro bound
  have lo := (List.mem_range'_1.mp bound).1
  have holes (xs : List Int) : (j : Int) ∈ xs.map (fun x : Int => x + 1 - base) ↔
      (↑(base + (j-1) : Nat) : Int) ∈ xs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨k,mem,eq⟩
      rwa [show (↑(base + (j-1) : Nat) : Int) = k by omega]
    · exact fun hit => ⟨_,hit,by omega⟩
  have pin (x : Nat) : (↑x : Int) ∈ pins.map Int.ofNat ↔ x ∈ pins := by simp; grind
  simp only [shift,Domain.allows,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  cases hl : (d i).low <;> cases hh : (d i).high <;> simp <;> grind

private theorem bounds {row : Domain} {x : Nat} (fit : fits limit base row)
    (valid : row.allows x) : base ≤ x ∧ x ≤ base + 63 ∧ x ≤ limit := by
  cases hl : row.low <;> cases hh : row.high <;>
    simp [Domain.allows,fits,hl,hh] at fit valid <;> omega

theorem complete (fit : ∀ i ∈ ids, fits limit base (d i))
    (distinct : (pins ++ ids.map v).Nodup) (valid : ∀ i ∈ ids, (d i).allows (v i)) :
    Complete (residual base pins d) ids (index base v) := by
  obtain ⟨_,free,separate⟩ := List.nodup_append.mp distinct
  have range := fun i h => bounds (fit i h) (valid i h)
  constructor
  · apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp free).imp_of_mem
    intro i j hi hj ne
    have := range i hi
    have := range j hj
    unfold index
    omega
  · intro i hi
    obtain ⟨lo,up,_⟩ := range i hi
    rw [mem_residual,index,show base + (v i - base + 1 - 1) = v i by omega]
    refine ⟨List.mem_range'_1.mpr (by omega),valid i hi,fun bad => ?_⟩
    exact separate (v i) bad (v i) (List.mem_map_of_mem hi) rfl

theorem injection_safe (limit base : Nat) (distinct : (pins ++ ids.map v).Nodup)
    (valid : ∀ i ∈ ids, (d i).allows (v i)) (failed : Option (BitVec 64)) :
    Keeps ids v (injection limit base d pins ids failed) := by
  rw [injection]
  split
  · rename_i fit
    have fit := List.all_eq_true.mp fit
    let a := residual base pins d
    have inside : ∀ i ∈ ids, a i ⊆ slots :=
      fun i _ j h => ((mem_residual i j).mp h).1
    have small : ids.length ≤ 64 := by
      have sub : (ids.take 65).Sublist ids := List.take_sublist ..
      have good : Complete a (ids.take 65) (index base v) :=
        complete fit (distinct.sublist ((sub.map v).append_left _))
          (fun i h => valid i (sub.subset h))
      have bound := (good.hall (pool:=slots) (fun i h => inside i (sub.subset h))).1
      simp [slots] at bound
      omega
    rw [List.take_of_length_le (by omega : ids.length ≤ 65)] at fit
    have ok : Complete a ids (index base v) := complete fit distinct valid
    have equal : words base pins d = (fun i => pack 64 (a i)) := words_eq ..
    rw [if_neg (Nat.not_lt.mpr small),equal]
    have kept := ok.packed_safe inside failed
    cases h : packed (fun i => pack 64 (a i)) ids failed with
    | stable => trivial
    | missing => rw [h] at kept; contradiction
    | forced i j =>
      rw [h] at kept
      obtain ⟨hi,eq⟩ := kept
      have := bounds (fit i hi) (valid i hi)
      refine ⟨hi,?_⟩
      unfold index at eq
      omega
  · trivial

-- Even on a branch with no complete assignment, the value returned
-- by a force fits the machine index and has exactly the reported owner.
private theorem sole {i j : Nat} (found : support a ids pool = .forced i j) :
    hits a ids j = [i] := by
  induction pool with
  | nil => contradiction
  | cons x xs ih =>
    rw [support] at found
    split at found
    · contradiction
    · cases found
      assumption
    · exact ih found

theorem forced {i x : Nat} {failed : Option (BitVec 64)}
    (hit : injection limit base d pins ids failed = .forced i x) :
    i ∈ ids ∧ x ≤ limit ∧ (d i).allows x ∧ x ∉ pins ∧
      ∀ j ∈ ids, (d j).allows x → j = i := by
  rw [injection] at hit
  split at hit <;> try contradiction
  rename_i fit
  split at hit <;> try contradiction
  rename_i live
  cases failed with
  | some seen =>
    simp only [packed,shortage] at hit
    split at hit <;> first | contradiction | split at hit <;> contradiction
  | none =>
    rw [List.take_of_length_le (by omega : ids.length ≤ 65)] at fit
    let a := residual base pins d
    have equal : words base pins d = (fun i => pack 64 (a i)) := words_eq ..
    rw [equal,packed_eq,classify] at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    cases h : support a ids (union a ids) with
    | stable | missing => rw [h] at hit; contradiction
    | forced c k =>
      rw [h] at hit
      cases hit
      have exactly := sole h
      have only (j : Nat) : j ∈ ids ∧ k ∈ a j ↔ j = i := by
        have : j ∈ hits a ids k ↔ j = i := by simp [exactly]
        simpa [hits] using this
      obtain ⟨hi,bit⟩ := (only i).mpr rfl
      obtain ⟨slot,valid,free⟩ := (mem_residual i k).mp bit
      exact ⟨hi,(bounds (List.all_eq_true.mp fit _ hi) valid).2.2,valid,free,
        fun j hj allowed => (only j).mp ⟨hj,(mem_residual j k).mpr ⟨slot,allowed,free⟩⟩⟩

-- Only wire 77 admits zero. With a fourth available value the
-- assignment 2,3,4 leaves it unused. The remote pin costs no bit.
#guard Id.run do
  let rows := [41,5,77]
  let dom := fun high i => Domain.mk (some 0) (some high) (if i = 77 then [] else [0])
  let check := fun hi => injection 1000 0 (dom hi) [1,100] rows none
  return check 3 == .forced 77 0 && check 4 == .stable && check 2 == .missing &&
    injection 1000 0 (dom 3) [1,100] rows (some 0) == .stable

-- Three identical masks are confined to two values despite slack
-- elsewhere. Including a third value gives equality, which cannot reject.
#guard Id.run do
  let rows := [3#64,28,3,3]
  return shortage rows 3 == .missing && shortage rows 7 == .stable &&
    shortage rows 1 == .stable && shortage (0::rows) 0 == .missing

#print axioms Complete.select
#print axioms Complete.hall
#print axioms Complete.supported
#print axioms Complete.safe
#print axioms vacant
#print axioms push_shared
#print axioms tally_ok
#print axioms packed_eq
#print axioms slack
#print axioms Complete.no_shortage
#print axioms Complete.packed_safe
#print axioms words_eq
#print axioms mem_residual
#print axioms complete
#print axioms injection_safe
#print axioms forced
end No.DynamicReplay.Distinct
