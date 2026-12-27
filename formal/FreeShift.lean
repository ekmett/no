import RunDifference
import AffineView

/- A free signed component can translate its topological positions
   together. Each excluded literal at a vertex blocks at most one
   translation, regardless of the magnitude of that literal. -/
namespace No.FreeShift
set_option autoImplicit false
open RankedRuns (Span values exclude select)

variable {α : Type} {order : List α} {holes : α → List Int} {w : Span} {z : Int}

def count (order : List α) (holes : α → List Int) : Nat :=
  (order.map fun v => (holes v).length).sum

-- Clip before subtracting the position, as in the proposal pass.
def cuts (order : List α) (holes : α → List Int) (w : Span) : List Int :=
  order.zipIdx.flatMap fun (v,i) => (holes v).filterMap fun h =>
    if w.low + i ≤ h ∧ h ≤ w.high + i then some (h - i) else none

def first (order : List α) (holes : α → List Int) (w : Span) :=
  select (exclude [w] (cuts order holes w)) 0

def Avoids (order : List α) (holes : α → List Int) (z : Int) :=
  ∀ (i : Nat) (v : α), order[i]? = some v → z + i ∉ holes v

theorem cuts_bound (order : List α) (holes : α → List Int) (w : Span) :
    (cuts order holes w).length ≤ count order holes := by
  rw [cuts,List.length_flatMap,count]
  conv => rhs; rw [←List.zipIdx_map_fst 0 order,List.map_map]
  induction order.zipIdx with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (List.length_filterMap_le ..) ih

theorem avoids_iff (inside : w.has z) :
    z ∉ cuts order holes w ↔ Avoids order holes z := by
  simp only [cuts,List.mem_flatMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,
    List.mem_filterMap,not_exists,not_and,Avoids]
  unfold Span.has at inside
  constructor
  · intro clear i v hit bad
    exact clear v i hit _ bad (by simp [show w.low + i ≤ z + i ∧ z + i ≤ w.high + i by omega])
  · intro clear v i hit h mem same
    split at same <;> try contradiction
    cases same
    exact clear i v hit (by simpa using mem)

-- The same selector works in any given closed interval, even a
-- singleton. Failure rules out precisely the translations inside it.
theorem first_spec (order : List α) (holes : α → List Int) (w : Span) :
    match first order holes w with
    | none => ∀ t, w.has t → ¬Avoids order holes t
    | some s => w.has s ∧ Avoids order holes s ∧
        ∀ t, w.has t → Avoids order holes t → s ≤ t := by
  have fits (x : Int) : x ∈ values (exclude [w] (cuts order holes w)) ↔
      w.has x ∧ Avoids order holes x := by
    rw [RankedRuns.exclude_mem]
    simp only [List.mem_singleton,exists_eq_left]
    exact and_congr_right fun hit => avoids_iff hit
  have sorted := (RankedRuns.exclude_normal [w] (cuts order holes w)).sorted
  rw [first,RankedRuns.select_eq]
  cases h : values (exclude [w] (cuts order holes w)) with
  | nil =>
    intro t hit ok
    have mem := (fits t).mpr ⟨hit,ok⟩
    simp [h] at mem
  | cons s ss =>
    rw [h] at sorted
    have ok := (fits s).mp (by simp [h])
    refine ⟨ok.1,ok.2,?_⟩
    intro t inside clear
    have mem := (fits t).mpr ⟨inside,clear⟩
    rw [h] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Int.le_refl _
    exact Int.le_of_lt ((List.pairwise_cons.mp sorted).1 t tail)

private theorem covered {xs ys : List Int} (distinct : xs.Nodup) (all : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have member := all List.mem_cons_self
    have shorter : xs ⊆ ys.erase x := by
      intro y h
      have ne : y ≠ x := fun eq => fresh (eq ▸ h)
      exact (List.mem_erase_of_ne ne).mpr (all (List.mem_cons_of_mem _ h))
    have size := ih tail shorter
    rw [List.length_erase_of_mem member] at size
    have := List.length_pos_of_mem member
    simp; omega

theorem enough (room : count order holes < w.width) :
    ∃ s, first order holes w = some s := by
  have result := first_spec order holes w
  cases hit : first order holes w with
  | some s => exact ⟨s,rfl⟩
  | none =>
    rw [hit] at result
    have nd : w.values.Nodup := by
      rw [Span.values,List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact List.pairwise_lt_range.imp fun lt => by omega
    have all : w.values ⊆ cuts order holes w := by
      intro x member
      have inside := (Span.mem w x).mp member
      exact Decidable.byContradiction fun h => result x inside ((avoids_iff inside).mp h)
    have size := Nat.le_trans (covered nd all) (cuts_bound ..)
    simp [Span.values] at size
    exact (Nat.not_le_of_lt room size).elim

structure Topological (order : List α) (edge : α → α → Prop) : Prop where
  once : order.Nodup
  before : ∀ {u v}, edge u v → ∃ i j : Nat, order[i]? = some u ∧ order[j]? = some v ∧ i < j

variable [BEq α] [LawfulBEq α] {edge : α → α → Prop}

def value (order : List α) (z : Int) (v : α) := z + order.idxOf v

private theorem position {v : α} {i : Nat} (nd : order.Nodup) (hit : order[i]? = some v) :
    order.idxOf v = i := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  apply (List.findIdx_eq bound).mpr
  exact ⟨by simp,fun j lt =>
    beq_eq_false_iff_ne.mpr (List.pairwise_iff_getElem.mp nd j i (Nat.lt_trans lt bound) bound lt)⟩

-- Edges refer to the original vertices, which need not occur in
-- numerical order. Every two distinct vertices get different values.
structure Fits (order : List α) (holes : α → List Int) (edge : α → α → Prop) (z : Int) : Prop where
  atSlot : ∀ (i : Nat) (v : α), order[i]? = some v → value order z v = z+i
  clear : ∀ v ∈ order, value order z v ∉ holes v
  strict : ∀ {u v}, edge u v → value order z u < value order z v
  apart : ∀ u ∈ order, ∀ v ∈ order, u ≠ v → value order z u ≠ value order z v

theorem first_fits (topo : Topological order edge) (hit : first order holes w = some z) :
    w.has z ∧ Fits order holes edge z := by
  have result := first_spec order holes w
  rw [hit] at result
  obtain ⟨inside,clear,_⟩ := result
  have slot (i : Nat) (v : α) (h : order[i]? = some v) : value order z v = z+i := by
    rw [value,position topo.once h]
  refine ⟨inside,slot,?_,?_,?_⟩
  · intro v m
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp m
    rw [slot _ _ read]
    exact clear _ _ read
  · intro u v e
    obtain ⟨i,j,a,b,lt⟩ := topo.before e
    rw [slot _ _ a,slot _ _ b]
    omega
  · intro u mu v mv ne
    obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp mu
    obtain ⟨j,b⟩ := List.mem_iff_getElem?.mp mv
    have diff : i ≠ j := by rintro rfl; exact ne (Option.some.inj (a.symm.trans b))
    rw [slot _ _ a,slot _ _ b]
    omega

theorem translate (topo : Topological order edge) (holes : α → List Int) (start : Int) :
    let stop := start + count order holes
    ∃ s, first order holes ⟨start,stop⟩ = some s ∧ start ≤ s ∧ s ≤ stop ∧
      Fits order holes edge s := by
  obtain ⟨s,hit⟩ := enough (order:=order) (holes:=holes)
    (w:=⟨start,start + count order holes⟩) (by simp [Span.width]; omega)
  obtain ⟨interval,ok⟩ := first_fits topo hit
  exact ⟨s,hit,interval.1,interval.2,ok⟩

open AffineView (Domain)

-- If the supplied interval is the intersection of the translated
-- bounds, selection is exact within the family of common shifts.
theorem anchored_iff (topo : Topological order edge) (ds : α → Domain)
    (clip : ∀ s, w.has s ↔ ∀ (i : Nat) (v : α), order[i]? = some v →
      (∀ l ∈ (ds v).low, l ≤ s+i) ∧ ∀ h ∈ (ds v).high, s+i ≤ h) :
    (first order (fun v => (ds v).excluded) w).isSome ↔
      ∃ s, ∀ v ∈ order, (ds v).allows (value order s v) := by
  constructor
  · intro hit
    obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨inside,fit⟩ := first_fits topo found
    refine ⟨s,?_⟩
    intro v mem
    obtain ⟨i,atV⟩ := List.mem_iff_getElem?.mp mem
    have bounds := (clip s).mp inside i v atV
    rw [←fit.atSlot _ _ atV] at bounds
    exact ⟨bounds.1,bounds.2,fit.clear _ mem⟩
  · rintro ⟨s,legal⟩
    have slot (i : Nat) (v : α) (atV : order[i]? = some v) : (ds v).allows (s+i) := by
      simpa [value,position topo.once atV] using legal v (List.mem_of_getElem? atV)
    have spec := first_spec order (fun v => (ds v).excluded) w
    cases hit : first order (fun v => (ds v).excluded) w with
    | some => rfl
    | none =>
      rw [hit] at spec
      exact (spec s ((clip s).mpr (fun i v h => ⟨(slot i v h).1,(slot i v h).2.1⟩))
        fun i v h => (slot i v h).2.2).elim

def clamp (d : Domain) (x : Int) :=
  let y := max x (d.low.getD x)
  min y (d.high.getD y)

def Adjusted (d : Domain) :=
  (∀ l ∈ d.low, l ∉ d.excluded) ∧ (∀ h ∈ d.high, h ∉ d.excluded) ∧
  ∀ l ∈ d.low, ∀ h ∈ d.high, l ≤ h

-- A finite lower bound propagates forward along an edge. A finite
-- upper bound propagates backward. Either side can be unbounded.
def Propagated (a b : Domain) :=
  (∀ l ∈ a.low, ∃ r ∈ b.low, l < r) ∧ (∀ h ∈ b.high, ∃ g ∈ a.high, g < h)

theorem clamp_allows {a : Domain} {x : Int} (ok : Adjusted a) (clear : x ∉ a.excluded) :
    a.allows (clamp a x) := by
  obtain ⟨l,h,xs⟩ := a
  cases l <;> cases h <;> simp [clamp,Adjusted,Domain.allows] at * <;> grind

theorem clamp_strict {a b : Domain} {x y : Int} (bounds : Propagated a b) (lt : x < y) :
    clamp a x < clamp b y := by
  obtain ⟨l,h,_⟩ := a
  obtain ⟨r,g,_⟩ := b
  cases l <;> cases r <;> cases h <;> cases g <;>
    simp [clamp,Propagated] at bounds ⊢ <;> omega

-- Clamping a clear progression can coalesce unrelated vertices.
-- Only the strict edges and the unary domains are guaranteed here.
theorem fallback (topo : Topological order edge) (ds : α → Domain) (start : Int)
    (ok : ∀ v ∈ order, Adjusted (ds v))
    (bounds : ∀ {u v}, edge u v → Propagated (ds u) (ds v)) :
    let holes := fun v => (ds v).excluded
    ∃ s, first order holes ⟨start,start + count order holes⟩ = some s ∧
      let x := fun v => clamp (ds v) (value order s v)
      (∀ v ∈ order, (ds v).allows (x v)) ∧ ∀ u v, edge u v → x u < x v := by
  obtain ⟨s,hit,_,_,fit⟩ := translate topo (fun v => (ds v).excluded) start
  exact ⟨s,hit,fun v h => clamp_allows (ok v h) (fit.clear v h),
    fun _ _ e => clamp_strict (bounds e) (fit.strict e)⟩

-- These three vertices exclude the first three possible shifts.
#guard Id.run do
  let group := [8,2,4]
  let holes : Nat → List Int := fun v => if v = 8 then [-1] else if v = 2 then [1] else [3]
  let start := -((group.length / 2 : Nat) : Int)
  let some s := first group holes ⟨start,start + count group holes⟩ | return false
  return s == 2 && group.map (value group s) == [2,3,4] &&
    (first group holes ⟨start,1⟩).isNone

#guard Id.run do
  let a := -(2^270 : Int)
  let holes := fun (_ : Nat) => [a-1,a,a,0]
  return first [4] holes ⟨a,a+4⟩ == some (a+1) &&
    first [] holes ⟨a,a⟩ == some a &&
    clamp ⟨some 0,none,[]⟩ (-1) == clamp ⟨none,some 0,[]⟩ 0

#print axioms first_spec
#print axioms cuts_bound
#print axioms enough
#print axioms first_fits
#print axioms translate
#print axioms anchored_iff
#print axioms clamp_allows
#print axioms clamp_strict
#print axioms fallback
end No.FreeShift
