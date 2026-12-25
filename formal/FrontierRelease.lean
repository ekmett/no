import FrontierCut
import CallbackMass

/- During one round the watchdog can park a live interval. Only a
   terminal callback changes the persistent frontier. Exhaustion of
   that frontier checks the union, while the mass loop charges each
   observation separately. -/
namespace No.FrontierCut
open List BitTape Exposure DyadicExposure

variable {α : Type} {xs : List (Observation α)} {ks : Leaves} {x : Key}

def debit (ks : Leaves) (e : Observation α) := remove e.low e.high ks
def residual (xs : List (Observation α)) := xs.foldl debit [[]]

private theorem free_steps (init : Free ks) (xs : List (Observation α)) :
    Free (xs.foldl debit ks) := by
  induction xs generalizing ks with
  | nil => exact init
  | cons e xs ih => exact ih (remove_free _ _ init)

theorem residual_free (xs : List (Observation α)) : Free (residual xs) :=
  free_steps (by intro x; simp [visits]) xs

-- A repeated interval has no second live address to remove.
private theorem steps (size : ∀ e ∈ xs, digits e ≤ x.length) (ks : Leaves) :
    visits x (xs.foldl debit ks) =
      if (xs.map (aligned x.length)).any (owns (number x)) then 0 else visits x ks := by
  induction xs generalizing ks with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨fit,rest⟩ := forall_mem_cons.mp size
    obtain ⟨l,r⟩ := Nat.max_le.mp fit
    rw [foldl_cons,ih rest,debit,removed l r,owned fit,map_cons,any_cons]
    cases owns (number x) (aligned x.length e) <;> simp

theorem live_at (ready : precision xs ≤ x.length) :
    visits x (residual xs) =
      if (xs.map (aligned x.length)).any (owns (number x)) then 0 else 1 := by
  rw [residual,steps ((least ..).mp ready)]
  simp [visits]

theorem exhausted (empty : residual xs = []) : Covers (precision xs) (normalize xs) := by
  intro i hi
  have test := live_at (xs:=xs) (x:=encode (precision xs) i) (by simp [encode_length])
  rw [empty,encode_length,decode hi] at test
  by_cases yes : (normalize xs).any (owns i) = true
  · exact any_eq_true.mp yes
  · unfold normalize at yes
    rw [if_neg yes] at test
    contradiction

theorem spent (done : closed (precision xs) (normalize xs)) : residual xs = [] := by
  apply eq_nil_iff_forall_not_mem.mpr
  intro leaf mem
  let x := leaf ++ replicate (precision xs) false
  have size : precision xs ≤ x.length := by simp [x]
  have raised : closed x.length (xs.map (aligned x.length)) := by
    rw [resized size]
    simpa only [Nat.add_sub_of_le size,done] using
      scale_closed (precision xs) (x.length-precision xs) (normalize xs)
  have hit := coverage raised (number x)
  rw [if_pos (canonical x).1] at hit
  obtain ⟨p,found⟩ := length_eq_one_iff.mp hit
  have paid := mem_filter.mp (show p ∈ (xs.map (aligned x.length)).filter (owns (number x))
    by rw [found];simp)
  have missing := live_at size
  rw [if_pos (any_eq_true.mpr ⟨p,paid⟩)] at missing
  have present : 0 < visits x (residual xs) :=
    countP_pos_iff.mpr ⟨leaf,mem,isPrefixOf_iff_prefix.mpr (prefix_append ..)⟩
  omega

structure Watch (β : Type) where
  persistent : β
  active : β

def Watch.initial : Watch Leaves := ⟨[[]],[[]]⟩
def Watch.park (s : Watch Leaves) (lo hi : Endpoint) := {s with active := remove lo hi s.active}
def Watch.retry {β} (s : Watch β) := {s with active := s.persistent}
def Watch.finish (s : Watch Leaves) (e : Observation α) : Watch Leaves :=
  ⟨debit s.persistent e,debit s.active e⟩

def Watch.Valid (s : Watch Leaves) (xs : List (Observation α)) :=
  s.persistent.Perm (residual xs) ∧ ∀ x, visits x s.active ≤ visits x s.persistent

variable {s : Watch Leaves}

theorem Watch.start : Watch.initial.Valid ([] : List (Observation α)) := ⟨.refl _,fun _ => Nat.le_refl _⟩

theorem Watch.Valid.park (h : s.Valid xs) (l r) : (s.park l r).Valid xs :=
  ⟨h.1,fun x => Nat.le_trans (removed_le ..) (h.2 x)⟩

theorem Watch.Valid.retry (h : s.Valid xs) : s.retry.Valid xs :=
  ⟨h.1,fun _ => Nat.le_refl _⟩

theorem perm_remove {ks ls : Leaves} (same : ks.Perm ls) (lo hi : Endpoint) :
    (remove lo hi ks).Perm (remove lo hi ls) := by
  have split {as bs : Leaves} (h : as.Perm bs) (p) : (cut p as).Perm (cut p bs) := by
    cases p
    · exact h
    · exact h.flatMap_right _
  exact (split (split same lo) hi).filter _

theorem Watch.Valid.reorder {t : Watch Leaves} (h : s.Valid xs)
    (p : t.persistent.Perm s.persistent) (a : t.active.Perm s.active) : t.Valid xs :=
  ⟨p.trans h.1,fun x => by rw [visits,a.countP_eq,visits,p.countP_eq]; exact h.2 x⟩

theorem Watch.Valid.finish (h : s.Valid xs) (e) : (s.finish e).Valid (xs ++ [e]) := by
  refine ⟨?_,fun x => monotone _ _ _ (h.2 x)⟩
  simpa [Watch.finish,residual,debit] using perm_remove h.1 e.low e.high

theorem Watch.Valid.free (h : s.Valid xs) : Free s.persistent ∧ Free s.active := by
  have ext : Free s.persistent := fun x => by
    rw [visits,h.1.countP_eq];exact residual_free xs x
  exact ⟨ext,fun x => Nat.le_trans (h.2 x) (ext x)⟩

open PathMass

def Watch.ready (s : Watch Leaves) (mass : Option Bits) :=
  s.persistent.isEmpty && mass.any isOne

-- The original range callbacks need not be assumed disjoint, complete
-- or ordered. Both conditions must hold on the same terminal stream.
theorem release_iff {cs : List (Callback α)} (valid : s.Valid (frames cs))
    (live : ∀ c ∈ cs, c.ok) :
    s.ready (collect (fun _ => true) cs) = true ↔
      closed (precision (frames cs)) (normalize (frames cs)) = true := by
  have gone : s.persistent = [] ↔ residual (frames cs) = [] :=
    by
      have result := valid.1
      constructor <;> intro empty <;> rw [empty] at result
      · exact result.symm.eq_nil
      · exact result.eq_nil
  rw [Watch.ready,Bool.and_eq_true,isEmpty_iff,gone,Option.any_eq_true]
  constructor
  · rintro ⟨empty,ds,ok,one⟩
    exact (covered_iff (endpoints live)).mpr ⟨exhausted empty,paid live ok one⟩
  · intro done
    obtain ⟨ds,ok,test⟩ := covered live (disjoint_of_closed done)
    exact ⟨spent done,ds,ok,test.trans done⟩

-- Opening a public deck still needs exact original rows. The frontier
-- and mass tests discharge just the coverage part of that check.
theorem table_iff {cs : List (Callback α)} (valid : s.Valid (frames cs))
    (live : ∀ c ∈ cs, c.ok) {d row t} :
    release d row (frames cs) = some t ↔
      s.ready (collect (fun _ => true) cs) ∧
      (∃ base, WeightedTable.census d = some base ∧
        ∀ v, v ∈ WeightedTable.rows row (normalize (frames cs)) ↔ v ∈ base) ∧
      WeightedTable.table d row (normalize (frames cs)) = t := by
  rw [release,WeightedTable.released,WeightedTable.complete_iff,
    release_iff valid live,and_assoc]

-- Parking the second half may empty the round. Replaying the first
-- half can make the sum one. Neither event exhausts the persistent
-- frontier. Charging the missing half after a retry does both.
#guard Id.run do
  let a : Callback Unit := ⟨[false],0,0,2^32,some ()⟩
  let b : Callback Unit := ⟨[true],0,0,2^32,none⟩
  let half := Watch.initial.finish a.observation
  let parked := half.park b.observation.low b.observation.high
  let repeated := half.finish a.observation
  let done := parked.retry.finish b.observation
  let total := collect (fun _ => true)
  return parked.active.isEmpty && !parked.ready (total [a]) &&
    !repeated.ready (total [a,a]) && done.ready (total [a,b]) &&
    !(done.finish a.observation).ready (total [a,b,a])

#print axioms table_iff
#print axioms residual_free
#print axioms live_at
#print axioms exhausted
#print axioms spent
#print axioms perm_remove
#print axioms Watch.Valid.reorder
#print axioms Watch.start
#print axioms Watch.Valid.park
#print axioms Watch.Valid.retry
#print axioms Watch.Valid.finish
#print axioms Watch.Valid.free
#print axioms release_iff
end No.FrontierCut
