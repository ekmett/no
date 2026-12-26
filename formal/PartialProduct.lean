import ObservationSorted
import Shortest

/- Positive synchronized words on a partial deterministic table. A missing
   row has no successor. The public label order and the BFS stay unchanged. -/
namespace No.PartialProduct
set_option autoImplicit false
open ObservationHorizon (Samples tight boundedTight boundedTight_iff product_run shortenAlong)
open ObservationHorizon (sortBlocks boundedSorted boundedSorted_iff sortedTight)
open ProductGeometry (Geometry build update agrees valid_iff)
open Shortest (Graph Result)

structure Problem where
  n : Nat
  obs : Samples
  labels : List Nat
  step : Nat → Nat → Option Nat
  limits : ∀ p ∈ obs, p.1 < n ∧ p.2 < n
  bounded : ∀ i, i < n → ∀ j ∈ labels, ∀ y, step i j = some y → y < n

variable {d : Problem} {g : Geometry} {xs ys : List Nat}

def Accepts (d : Problem) (xs : List Nat) :=
  xs ≠ [] ∧ xs ⊆ d.labels ∧ ∀ p ∈ d.obs, xs.foldlM d.step p.1 = some p.2

-- Keep all invalid states absorbing. In particular, an absent transition
-- cannot count as a positive return to the initial vertex.
def move (d : Problem) (i j : Nat) :=
  if i < d.n then (d.step i j).getD d.n else i

def graph (d : Problem) (g : Geometry) : Graph (List Nat) :=
  ⟨d.labels,update (move d),g.valid,g.start,g.target⟩

theorem stuck {i : Nat} (dead : d.n ≤ i) (xs : List Nat) :
    xs.foldl (move d) i = i := by
  induction xs <;> simp [move,Nat.not_lt.mpr dead, *]

theorem run_iff {i y : Nat} (labels : xs ⊆ d.labels) (small : i < d.n) (goal : y < d.n) :
    xs.foldl (move d) i = y ↔ xs.foldlM d.step i = some y := by
  induction xs generalizing i with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨here,later⟩ := List.cons_subset.mp labels
    rw [List.foldl_cons,List.foldlM_cons,move,if_pos small]
    cases h : d.step i j with
    | none =>
      simp [stuck (Nat.le_refl d.n),Nat.ne_of_gt goal]
    | some z =>
      exact ih later (d.bounded _ small _ here _ h)

private theorem inputs (d : Problem) : ∀ p ∈ d.obs, p.1 < d.n :=
  fun p h => (d.limits p h).1

theorem accepts_iff (built : build d.n d.obs = some g) :
    (graph d g).Accepts xs ↔ Accepts d xs := by
  simp only [Graph.Accepts,graph,agrees built (inputs d),Accepts]
  refine and_congr_right fun _ => and_congr_right fun labels => ?_
  exact forall_congr' (fun p => forall_congr' fun mem =>
    run_iff labels (d.limits p mem).1 (d.limits p mem).2)

-- Bound the target using the public geometry API. A bounded completion
-- of the requested function witnesses a one-step journey to this tuple.
private theorem target_ok (built : build d.n d.obs = some g) :
    ∀ i ∈ g.target, i < g.bound := by
  obtain ⟨f,ok⟩ := ProductGeometry.consistent.mp (Option.isSome_iff_exists.mpr ⟨_,built⟩)
  let complete := fun (i _ : Nat) => if f i < d.n then f i else i
  have closed : ∀ i, i < d.n → ∀ j ∈ [0], complete i j < d.n := by
    intro i hi j _
    unfold complete
    split <;> assumption
  have reach : [0].foldl (update complete) g.start = g.target := by
    apply (agrees built (inputs d)).mpr
    intro p mem
    simp [complete,ok p mem,(d.limits p mem).2]
  have alive := ProductGeometry.viable (ys:=[]) built (inputs d) closed reach
  rw [reach] at alive
  exact (valid_iff.mp alive).1

theorem viable (built : build d.n d.obs = some g) : (graph d g).Viable := by
  intro us vs hit
  have bound : g.bound = d.n := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp built
    rfl
  have journey := hit.2.2
  change (us ++ vs).foldl (update (move d)) g.start = g.target at journey
  rw [List.foldl_append,update,product_run] at journey
  apply valid_iff.mpr
  refine ⟨?_,(vs.foldl (move d) ·),journey⟩
  intro i mem
  by_cases dead : i < g.bound
  · exact dead
  have bad : vs.foldl (move d) i ∈ g.target := journey ▸ List.mem_map_of_mem mem
  rw [stuck (by omega)] at bad
  exact target_ok built _ bad

-- Both horizon policies need a pool containing the live seed and the
-- live destinations of public actions. The pool is proof data only.
private def Supports (d : Problem) (g : Geometry) (fuel : Nat) :=
  ∃ pool : List (List Nat), pool.length = fuel ∧
    (g.valid g.start = true → g.start ∈ pool) ∧
    ∀ x, ∀ j ∈ d.labels, g.valid (update (move d) x j) = true →
      update (move d) x j ∈ pool

private theorem general_pool (built : build d.n d.obs = some g) :
    Supports d g (tight d.n d.obs) := by
  obtain ⟨pool,len,inside⟩ := ProductGeometry.finite built (inputs d)
  exact ⟨pool,len,inside _,fun _ _ _ => inside _⟩

-- Only the input observations must have a common sort. Every label
-- supplies a single destination sort across all its defined rows.
structure Sorted (d : Problem) (widths : List Nat) : Prop where
  size : d.n = widths.sum
  inputs : ∃ b ∈ sortBlocks widths, ∀ p ∈ d.obs, p.1 ∈ b
  destinations : ∀ j ∈ d.labels, ∃ b ∈ sortBlocks widths, ∀ i, i < d.n →
    ∀ z, d.step i j = some z → z ∈ b

variable {widths : List Nat}

private theorem sorted_pool (sorted : Sorted d widths) (built : build d.n d.obs = some g) :
    Supports d g (sortedTight widths d.obs) := by
  have bounded : g.bound = d.n := by
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp built
    rfl
  have good := inputs d
  rw [sorted.size] at good built
  obtain ⟨pool,len,inside⟩ := ProductGeometry.finite_sorted built good
  refine ⟨pool,len,?_,?_⟩
  · intro live
    obtain ⟨b,hb,start⟩ := sorted.inputs
    apply inside _ live
    refine ⟨b,hb,?_⟩
    intro i hi
    have mem := (ProductGeometry.start_perm built).subset hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (ObservationHorizon.mem_inputs.mp mem).2
    exact start _ hp
  · intro x j hj live
    obtain ⟨b,hb,dest⟩ := sorted.destinations j hj
    apply inside _ live
    refine ⟨b,hb,?_⟩
    intro z hz
    have small := (valid_iff.mp live).1 _ hz
    rw [bounded] at small
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    simp only [move] at small ⊢
    split at small
    next lo =>
      rw [if_pos lo]
      cases h : d.step i j with
      | none => simp [h] at small
      | some y => exact dest i lo y h
    next notLo => exact False.elim (notLo small)

private theorem shorten {fuel : Nat} (built : build d.n d.obs = some g)
    (pool : Supports d g fuel) (accepted : (graph d g).Accepts xs) :
    ∃ ys, (graph d g).Accepts ys ∧ ys.length ≤ fuel := by
  obtain ⟨pool,len,seed,inside⟩ := pool
  have valid (u v : List Nat) (eq : xs = u ++ v) :
      u.foldl (graph d g).move (graph d g).start ∈ pool := by
    have live := viable built u v (eq ▸ accepted)
    rcases List.eq_nil_or_concat u with rfl | ⟨us,j,rfl⟩
    · exact seed live
    rw [List.concat_eq_append,List.foldl_append] at live ⊢
    exact inside _ j (accepted.2.1 (by simp [eq])) live
  obtain ⟨ys,sub,ne,small,_,same⟩ := shortenAlong _ (valid [] xs rfl) accepted.1 valid
  exact ⟨ys,⟨ne,sub.subset.trans accepted.2.1,same.trans accepted.2.2⟩,len ▸ small⟩

theorem shorter (built : build d.n d.obs = some g) (accepted : (graph d g).Accepts xs) :
    ∃ ys, (graph d g).Accepts ys ∧ ys.length ≤ tight d.n d.obs :=
  shorten built (general_pool built) accepted

/-- The outer option refuses an insufficient budget. Only an admitted
    result with an empty word field is a negative answer. -/
private def searchWith (d : Problem) (cap : Nat) (bound : Option Nat) : Option Result := do
  let fuel ← bound
  match build d.n d.obs with
  | none => return ⟨none,0⟩
  | some g =>
    guard ((fuel+1) * d.labels.length * (g.start.length + 1) ≤ cap)
    return Shortest.search (graph d g) fuel

def search (d : Problem) (cap : Nat) :=
  searchWith d cap (boundedTight cap d.n d.obs)

/-- Low-level evaluation. The width check alone does not validate the sort
    discipline. Use Sorted.search with a proved inventory when interpreting
    absence. An outer none always denotes refusal. -/
def searchSorted (d : Problem) (widths : List Nat) (cap : Nat) : Option Result := do
  guard (d.n = widths.sum)
  searchWith d cap (boundedSorted cap widths d.obs)

/-- Erased evidence justifies using the smaller horizon. checked_sorted
    and certified_sorted apply directly to a result from this wrapper. -/
@[inline] def Sorted.search (_sorted : Sorted d widths) (cap : Nat) : Option Result :=
  searchSorted d widths cap

-- Each distinct observed input contributes one search coordinate.
-- Counting distinct observation pairs also covers conflicting requests.
theorem sorted_admitted {H cap : Nat} (sorted : Sorted d widths)
    (bound : boundedSorted cap widths d.obs = some H)
    (fits : (H+1) * d.labels.length * (d.obs.eraseDups.length + 1) ≤ cap) :
    (searchSorted d widths cap).isSome := by
  cases built : build widths.sum d.obs with
  | none => simp [searchSorted,guard,sorted.size,bound,searchWith,built]
  | some g =>
    have width := Nat.le_trans (Nat.le_of_eq (ProductGeometry.start_perm built).length_eq)
      (ObservationHorizon.distinct_le widths.sum d.obs)
    have fit := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right width 1)) fits
    simp [searchSorted,guard,sorted.size,bound,searchWith,built,fit]

#print axioms sorted_admitted

def probes (d : Problem) (result : Result) :=
  match build d.n d.obs with
  | none => 0
  | some g => result.expanded * d.labels.length * (g.start.length + 1)

def Correct (accept : List Nat → Prop) (r : Result) :=
  match r.word with
  | some xs => accept xs ∧ ∀ ys, accept ys → xs.length ≤ ys.length
  | none => ¬∃ xs, accept xs

private theorem checkWith {cap r bound}
    (support : ∀ fuel, bound = some fuel → ∀ g, build d.n d.obs = some g → Supports d g fuel)
    (hit : searchWith d cap bound = some r) :
    Correct (Accepts d) r ∧ probes d r ≤ cap := by
  simp only [searchWith,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨fuel,small,hit⟩ := hit
  split at hit
  next failed =>
    cases hit
    refine ⟨?_,by simp [probes,failed]⟩
    rintro ⟨xs,_,labels,exactResult⟩
    apply ProductGeometry.conflict (xs:=xs) (step:=move d) failed
    exact fun p hp => (run_iff labels (d.limits p hp).1 (d.limits p hp).2).mpr (exactResult p hp)
  next g built =>
    simp [guard,Option.bind_eq_some_iff] at hit
    obtain ⟨fit,rfl⟩ := hit
    have pool := support fuel small g built
    constructor
    · unfold Correct
      split
      next xs ok =>
        refine ⟨(accepts_iff built).mp (Shortest.sound ok).1,fun ys accepted =>
          Shortest.optimal (viable built) ok ((accepts_iff built).mpr accepted)⟩
      next miss =>
        rintro ⟨xs,accepted⟩
        obtain ⟨_,yes,short⟩ := shorten built pool ((accepts_iff built).mpr accepted)
        exact Shortest.complete (viable built) yes short miss
    · obtain ⟨pool,len,_,inside⟩ := pool
      have cost := Shortest.work_moves (g:=graph d g) inside fuel
      rw [len] at cost
      rw [probes,built]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cost)) fit

theorem checked {cap r} (hit : search d cap = some r) :
    Correct (Accepts d) r ∧ probes d r ≤ cap := by
  refine checkWith (bound:=boundedTight cap d.n d.obs) ?_ hit
  intro fuel small g built
  rw [(boundedTight_iff.mp small).2.2]
  exact general_pool built

theorem checked_sorted {cap r} (sorted : Sorted d widths)
    (hit : searchSorted d widths cap = some r) :
    Correct (Accepts d) r ∧ probes d r ≤ cap := by
  simp [searchSorted,guard,sorted.size] at hit
  refine checkWith ?_ hit
  intro fuel small g built
  rw [(boundedSorted_iff.mp small).2.2]
  exact sorted_pool sorted built

#print axioms checked_sorted
#print axioms run_iff
#print axioms accepts_iff
#print axioms viable
#print axioms shorter
#print axioms checked

-- Coverage is bidirectional and quantifies over all labels, including
-- those absent from the executable alphabet.
abbrev Relation := Nat → Nat → Nat → Prop

def Covers (d : Problem) (edge : Relation) :=
  ∀ i, i < d.n → ∀ j y, edge i j y ↔ j ∈ d.labels ∧ d.step i j = some y

def Walk (edge : Relation) : Nat → List Nat → Nat → Prop
  | i,[],y => i = y
  | i,j::js,y => ∃ z, edge i j z ∧ Walk edge z js y

def Satisfies (edge : Relation) (obs : Samples) (xs : List Nat) :=
  xs ≠ [] ∧ ∀ p ∈ obs, Walk edge p.1 xs p.2

variable {edge : Relation}

theorem walk_iff (coverage : Covers d edge) {i y : Nat} (small : i < d.n) :
    Walk edge i xs y ↔ xs ⊆ d.labels ∧ xs.foldlM d.step i = some y := by
  induction xs generalizing i with
  | nil => simp [Walk]
  | cons j xs ih =>
    simp only [Walk,List.cons_subset,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨z,row,rest⟩
      obtain ⟨mem,hit⟩ := (coverage _ small _ _).mp row
      obtain ⟨later,done⟩ := (ih (d.bounded _ small _ mem _ hit)).mp rest
      exact ⟨⟨mem,later⟩,z,hit,done⟩
    · rintro ⟨⟨mem,later⟩,z,hit,done⟩
      exact ⟨z,(coverage _ small _ _).mpr ⟨mem,hit⟩,
        (ih (d.bounded _ small _ mem _ hit)).mpr ⟨later,done⟩⟩

theorem satisfies_eq (coverage : Covers d edge) (nonempty : d.obs ≠ []) :
    Satisfies edge d.obs = Accepts d := by
  funext js
  apply propext
  apply and_congr_right
  intro _
  constructor
  · intro all
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨((walk_iff coverage (inputs d _ hp)).mp (all p hp)).1,
      fun t h => ((walk_iff coverage (inputs d _ h)).mp (all t h)).2⟩
  · rintro ⟨labels,all⟩ p h
    exact (walk_iff coverage (inputs d _ h)).mpr ⟨labels,all p h⟩

theorem certified {cap r} (coverage : Covers d edge) (nonempty : d.obs ≠ [])
    (hit : search d cap = some r) :
    Correct (Satisfies edge d.obs) r ∧ probes d r ≤ cap := by
  rw [satisfies_eq coverage nonempty]
  exact checked hit

theorem certified_sorted {cap r} (sorted : Sorted d widths) (coverage : Covers d edge)
    (nonempty : d.obs ≠ []) (hit : searchSorted d widths cap = some r) :
    Correct (Satisfies edge d.obs) r ∧ probes d r ≤ cap := by
  rw [satisfies_eq coverage nonempty]
  exact checked_sorted sorted hit

#print axioms certified_sorted

-- On a total table with the usual identity extension outside the
-- state range, even the tie choice and expansion clock agree.
theorem total (f : Nat → Nat → Nat)
    (full : ∀ i, i < d.n → ∀ j, d.step i j = some (f i j))
    (outside : ∀ i, d.n ≤ i → ∀ j, f i j = i) (g : Geometry) (fuel : Nat) :
    Shortest.search (graph d g) fuel =
      Shortest.search ⟨d.labels,update f,g.valid,g.start,g.target⟩ fuel := by
  have same : move d = f := by
    funext i j
    unfold move
    split
    · rename_i hi
      rw [full i hi]
      rfl
    · rename_i hi
      exact (outside _ (Nat.le_of_not_gt hi) _).symm
  rw [graph,same]

#print axioms walk_iff
#print axioms certified
#print axioms total

-- The first letter fixes 0 but is absent at 1. Only two swaps give
-- a positive return. Repeating input 0 does not enlarge the product.
private def trial (step : Nat → Nat → Option Nat) (alphabet := [0,1]) : Problem where
  n := 2
  obs := [(0,0),(1,1),(0,0)]
  labels := alphabet
  step := fun i j => (step i j).filter (· < 2)
  limits := by simp
  bounded := by
    intro i _ j _ y h
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2

#guard Id.run do
  let sparse := trial fun i j => if j == 1 then some (1-i) else if i == 0 then some 0 else none
  let answer := fun d => (search d 4096).map Result.word
  let tie := fun i _ => some i
  return answer sparse == some (some [1,1]) && (search sparse 0).isNone &&
    answer (trial fun _ _ => none) == some none &&
    answer (trial tie) == some (some [0]) &&
    answer (trial tie [1,0]) == some (some [1])

-- Swap in the first sort, then transfer both coordinates. An action
-- outside its domain cannot silently preserve a coordinate.
private def transfer : Problem where
  n := 4
  obs := [(0,3),(1,2)]
  labels := [0,1]
  step := fun i j => if i < 2 then some (if j == 0 then 1-i else i+2) else none
  limits := by simp
  bounded := by
    intro i _ j _ y hit
    split at hit
    · cases hit
      split <;> omega
    · contradiction

private theorem transfer_sorted : Sorted transfer [2,2] := by
  refine ⟨rfl,⟨[0,1],by decide,by decide⟩,?_⟩
  intro j _
  refine ⟨if j = 0 then [0,1] else [2,3],by split <;> decide,?_⟩
  intro i _ z h
  simp only [transfer] at h
  split at h
  · cases h
    split <;> simp_all <;> omega
  · contradiction

#guard Id.run do
  let cap := (sortedTight [2,2] transfer.obs + 1) * transfer.labels.length *
    ((ObservationHorizon.inputs transfer.n transfer.obs).length + 1)
  let some r := transfer_sorted.search cap | return false
  return r.word == some [0,1] && probes transfer r ≤ cap &&
    (search transfer cap).isNone && (transfer_sorted.search 0).isNone &&
    (search transfer 4096).map Result.word == some r.word &&
    (searchSorted transfer [1,2] cap).isNone

end No.PartialProduct
