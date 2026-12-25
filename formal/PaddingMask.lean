import Extraction
import Mask
import MerkleBatch
import Streaming

/- Fixed off-domain observations of the padding diagnostic's three
   randomized data columns. The statement includes ordered repetitions
   and public selector values. It excludes commitments, integer openings,
   adaptive choices and any other observations of the coins. -/
namespace No.PaddingMask
open Polynomial
variable {F : Type} [Lean.Grind.Field F]

-- Interpolate at arbitrary distinct outside points. The incremental
-- correction is zero at the first point and adjusts all later targets.
private def fit : List F → (F → F) → F → F
  | [], _, _ => 0
  | a :: xs, y, x => y a + (x-a) * fit xs (fun z => (y z - y a) / (z-a)) x

private theorem fit_degree (xs : List F) (y : F → F) :
    Degree (xs.length-1) (fit xs y) := by
  induction xs generalizing y with
  | nil => exact .constant 0
  | cons a xs ih =>
    cases xs with
    | nil =>
      have eq : fit [a] y = fun _ => y a := by funext; simp [fit] <;> grind
      rw [eq]
      exact .constant _
    | cons b xs =>
      have one : Degree 1 (fun x : F => x - a) := by
        have eq : (fun x : F => x-a) = fun x => -a + x*1 := by funext; grind
        rw [eq]
        exact .step _ (.constant _)
      have prod := one.mul (ih (fun z => (y z - y a) / (z-a)))
      apply Degree.add (const _ (y a))
      exact prod.weaken (by simp; omega)

private theorem fit_hits {xs : List F} (nodup : xs.Nodup) (y : F → F) (x : F) (hx : x ∈ xs) :
    fit xs y x = y x := by
  induction xs generalizing y with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    rw [fit]
    rcases List.mem_cons.mp hx with rfl|later
    · grind
    have ne : x ≠ a := fun h => fresh (h ▸ later)
    rw [ih rest _ later]
    grind

private theorem factors_nonzero {xs : List F} {x : F} (out : x ∉ xs) : Streaming.factors xs x ≠ 0 := by
  induction xs with
  | nil => rw [Streaming.factors]; grind
  | cons a xs ih =>
    simp only [List.mem_cons, not_or] at out
    have := ih out.2
    rw [Streaming.factors]
    grind

variable [DecidableEq F]

omit [Lean.Grind.Field F] in
private theorem unique_points (xs : List F) :
    xs.eraseDups.Nodup ∧ ∀ z, z ∈ xs.eraseDups ↔ z ∈ xs := by
  cases xs with
  | nil => simp
  | cons a xs =>
    have shorter : (xs.filter fun b => !b == a).length < (a::xs).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨nd,mem⟩ := unique_points (xs.filter fun b => !b == a)
    rw [List.eraseDups_cons]
    simp [List.nodup_cons, nd,mem]
    grind
termination_by xs.length

inductive Column where
  | x | y | z

-- Keep the full observation schedule public and fixed. The points
-- include any shifted or opposite evaluations that the observer sees.
structure Schedule (F : Type) where
  active : List F
  reserve : List F
  alignment : List F
  selectors : F → F × F
  challenges : List F
  points : List F

namespace Schedule

def n (s : Schedule F) := Merkle.Batch.padded s.active.length s.reserve.length
def roots (s : Schedule F) := s.active ++ s.reserve ++ s.alignment

structure Valid (s : Schedule F) : Prop where
  domain : Extraction.Roots s.n s.roots
  outside : ∀ x ∈ s.points, x^s.n ≠ 1
  enough : s.points.eraseDups.length ≤ s.reserve.length

abbrev Coins (s : Schedule F) := Column × {x // x ∈ s.reserve} → F
abbrev Targets (s : Schedule F) := Column × {x // x ∈ s.points} → F

variable (s : Schedule F)

def noise (coins : s.Coins) (j : Column) (x : F) :=
  if h : x ∈ s.reserve then coins (j,⟨x,h⟩) else 0

def observe (coins : s.Coins) : s.Targets := fun p =>
  Opening.interpolate s.n (s.noise coins p.1) s.roots p.2.val

private def correction (target : s.Targets) (j : Column) (x : F) :=
  let vanish := Streaming.factors (s.active ++ s.alignment)
  let value := fun y => if h : y ∈ s.points then target (j,⟨y,h⟩) / vanish y else 0
  vanish x * fit s.points.eraseDups value x

def lift (target : s.Targets) : s.Coins := fun p => s.correction target p.1 p.2.val

omit [Lean.Grind.Field F] [DecidableEq F] in
private theorem positive : 0 < s.n := by
  unfold n Merkle.Batch.padded
  omega

private theorem capacity (valid : s.Valid) {x} (seen : x ∈ s.points) :
    0 < s.points.eraseDups.length ∧ 0 < s.reserve.length := by
  have somePoint := (unique_points s.points).2 x |>.mpr seen
  have pos := List.length_pos_of_mem somePoint
  exact ⟨pos,Nat.lt_of_lt_of_le pos valid.enough⟩

-- Every nonrandom row has a zero correction. The remaining polynomial
-- has one coefficient per distinct observation and fits below degree n.
private theorem correction_degree (valid : s.Valid) {x} (seen : x ∈ s.points)
    (target : s.Targets) (j : Column) :
    Degree (s.n-1) (s.correction target j) := by
  have size := valid.domain.length
  simp only [roots,List.length_append] at size
  have room := valid.enough
  have pos := (s.capacity valid seen).1
  unfold correction
  apply ((Streaming.factors_degree _).mul (fit_degree _ _)).weaken
  simp only [List.length_append]
  omega

private theorem on_domain (target : s.Targets) (j : Column) (x : F) (hx : x ∈ s.roots) :
    s.correction target j x = s.noise (s.lift target) j x := by
  unfold noise
  split
  · rfl
  · rename_i free
    have hz : x ∈ s.active ++ s.alignment := by
      simp only [roots,List.mem_append] at hx ⊢
      grind
    simp only [correction,Streaming.vanishes hz]
    grind

theorem observe_lift (valid : s.Valid) (target : s.Targets) :
    s.observe (s.lift target) = target := by
  funext p
  obtain ⟨j,x,hx⟩ := p
  have away := valid.outside x hx
  have absent : x ∉ s.active ++ s.alignment := by
    intro hit
    apply away
    apply valid.domain.roots
    simp only [roots,List.mem_append] at hit ⊢
    grind
  have nz := factors_nonzero absent
  have uniq := unique_points s.points
  change Opening.interpolate s.n (s.noise (s.lift target) j) s.roots x = _
  rw [← Opening.eval _ _ valid.domain.roots away,
    Opening.agreement _ _ s.positive valid.domain.invertible valid.domain.distinct
      valid.domain.length valid.domain.roots away (s.correction_degree valid hx target j)
      (s.on_domain target j)]
  simp only [correction,fit_hits uniq.1 _ x ((uniq.2 x).mpr hx),dif_pos hx]
  grind

theorem onto (valid : s.Valid) : ∀ target : s.Targets, ∃ coins, s.observe coins = target :=
  fun target => ⟨_,s.observe_lift valid target⟩

omit [DecidableEq F] in
private theorem additive (n : Nat) (xs : List F) (a b : F → F) (x : F) :
    Opening.interpolate n (fun y => a y + b y) xs x =
      Opening.interpolate n a xs x + Opening.interpolate n b xs x := by
  induction xs with
  | nil => simp [Opening.interpolate] <;> grind
  | cons y ys ih =>
    simp only [Opening.interpolate,ih]
    grind

theorem observe_add (a b : s.Coins) (point) :
    s.observe (fun i => a i + b i) point = s.observe a point + s.observe b point := by
  unfold observe
  rw [← additive]
  congr 1
  funext x
  unfold noise
  split <;> grind

-- A completely full domain cannot also have a positive reservation.
-- The empty observation list is admissible without any random rows.
theorem full (valid : s.Valid) (packed : s.active.length = s.n) :
    s.reserve = [] ∧ s.alignment = [] ∧ s.points = [] := by
  have size := valid.domain.length
  simp only [roots,List.length_append] at size
  refine ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega),?_⟩
  cases h : s.points with
  | nil => rfl
  | cons x xs =>
    have pos := (s.capacity valid (x := x) (by simp [h])).2
    omega

theorem growth (valid : s.Valid) (seen : s.points ≠ []) {k : Nat}
    (packed : s.active.length = 2^k) : 2^(k+1) ≤ s.n := by
  have bigger : s.active.length < s.n := by
    have size := valid.domain.length
    simp only [roots,List.length_append] at size
    have ne : s.active.length ≠ s.n := fun h => seen (s.full valid h).2.2
    omega
  obtain ⟨m,power⟩ : s.n.isPowerOfTwo := by
    unfold n Merkle.Batch.padded
    rcases Nat.le_total 2 (s.active.length + s.reserve.length).nextPowerOfTwo with h|h
    · rw [Nat.max_eq_right h]; exact Nat.isPowerOfTwo_nextPowerOfTwo _
    · rw [Nat.max_eq_left h]; exact ⟨1,rfl⟩
  rw [power,packed] at bigger
  rw [power]
  exact Nat.pow_le_pow_right (by decide) ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bigger)

abbrev Data (F : Type) := Column → F → F

def activeData (data : Data F) (j : Column) (x : F) :=
  if x ∈ s.active then data j x else 0

def table (data : Data F) (coins : s.Coins) (x : F) : Air.Row F :=
  let cell := fun j => s.activeData data j x + s.noise coins j x
  let (a,m) := if x ∈ s.active then s.selectors x else (0,0)
  ⟨cell .x,cell .y,cell .z,a,m⟩

-- On active roots the data and both selectors are unchanged. All
-- other roots have zero selectors, independently of the blinding cells.
theorem real_row (valid : s.Valid) (data : Data F) (coins : s.Coins)
    {x : F} (live : x ∈ s.active) :
    s.table data coins x = ⟨data .x x,data .y x,data .z x,(s.selectors x).1,(s.selectors x).2⟩ := by
  have sep := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).2.2
  have free : x ∉ s.reserve := fun h => sep _ live _ h rfl
  simp [table,live,activeData,noise,free] <;> grind

theorem reserved_row (valid : s.Valid) (data : Data F) (coins : s.Coins)
    {x : F} (hit : x ∈ s.reserve) :
    s.table data coins x = Air.idle (coins (.x,⟨x,hit⟩)) (coins (.y,⟨x,hit⟩))
      (coins (.z,⟨x,hit⟩)) := by
  have sep := (List.nodup_append.mp (List.nodup_append.mp valid.domain.distinct).1).2.2
  have free : x ∉ s.active := fun h => sep _ h _ hit rfl
  simp [table,hit,activeData,noise,free,Air.idle] <;> grind

theorem alignment_row (valid : s.Valid) (data : Data F) (coins : s.Coins)
    {x : F} (hit : x ∈ s.alignment) : s.table data coins x = Air.idle 0 0 0 := by
  have sep := (List.nodup_append.mp valid.domain.distinct).2.2
  have a : x ∉ s.active := fun h => sep _ (List.mem_append_left _ h) _ hit rfl
  have b : x ∉ s.reserve := fun h => sep _ (List.mem_append_right _ h) _ hit rfl
  simp [table,activeData,noise,a,b,Air.idle] <;> grind

def extend (data : Data F) (coins : s.Coins) : F → Air.Row F :=
  Extraction.gather fun j => Opening.interpolate s.n (Extraction.column (s.table data coins) j) s.roots

private def primary (data : Data F) : s.Targets := fun p =>
  Opening.interpolate s.n (s.activeData data p.1) s.roots p.2.val

private theorem at_point (data : Data F) (coins : s.Coins) (j : Column) {x : F}
    (hit : x ∈ s.points) :
    Opening.interpolate s.n
      (fun t => s.activeData data j t + s.noise coins j t) s.roots x =
      masked s.observe (s.primary data) (fun _ => 1) coins (j,⟨x,hit⟩) := by
  rw [additive]
  simp [masked,observe,primary] <;> grind

-- Public inputs include the ordered challenge values, every query
-- location, selectors and the complete domain split. The simulator
-- never receives private data. It draws the same type of coins.
def view (data : Data F) (coins : s.Coins) :=
  (s,s.points.map (s.extend data coins))

def simulate (coins : s.Coins) := s.view (fun _ _ => 0) coins

theorem empty (h : s.points = []) (data : Data F) (coins : s.Coins) :
    s.view data coins = s.simulate coins := by
  simp [view,simulate,h]

-- This translation depends on the requested points. Expose it so a
-- transcript can choose its own shift and reconstruct it in reverse.
def offset (data : Data F) : s.Coins :=
  s.lift (fun p => s.primary data p - s.primary (fun _ _ => 0) p)

theorem shifted (valid : s.Valid) (data : Data F) (coins : s.Coins) :
    s.view data coins = s.simulate (fun i => coins i + s.offset data i) := by
  have same := mask_shift s.observe_add (a := s.primary data)
    (b := s.primary (fun _ _ => 0)) (vanish := fun _ => 1) (delta := s.offset data)
    (by intro; rw [offset,s.observe_lift valid]; grind) coins
  apply congrArg (Prod.mk s)
  apply List.map_congr_left
  intro x hx
  apply Extraction.ext
  intro col
  have hit (j : Column) := (s.at_point data coins j hx).trans
    ((congrFun same (j,⟨x,hx⟩)).trans
      (s.at_point (fun _ _ => 0) (fun i => coins i + s.offset data i) j hx).symm)
  cases col with
  | x => exact hit .x
  | y => exact hit .y
  | z => exact hit .z
  | add | mul => rfl

theorem simulator (valid : s.Valid) (data : Data F) :
    ∃ forward backward : s.Coins → s.Coins,
      (∀ r, backward (forward r) = r) ∧ (∀ r, forward (backward r) = r) ∧
      ∀ r, s.view data r = s.simulate (forward r) := by
  refine ⟨fun r i => r i + s.offset data i,fun r i => r i - s.offset data i,
    ?_,?_,s.shifted valid data⟩ <;> intro r <;> funext i <;> grind

-- Relabeling the complete space of independent choices by a bijection
-- preserves multiplicities. The bijection can depend on the full input.
theorem permute_coins {C : Type} (allCoins : List C) (once : allCoins.Nodup)
    (full : ∀ r, r ∈ allCoins) {f g : C → C}
    (left : ∀ r, g (f r) = r) (right : ∀ r, f (g r) = r) :
    (allCoins.map f).Perm allCoins := by
  classical
  have distinct : (allCoins.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun {x y} ne eq => ne ((left x).symm.trans ((congrArg g eq).trans (left y)))) once)
  apply List.perm_iff_count.mpr
  intro r
  have hit : r ∈ allCoins.map f := List.mem_map.mpr ⟨g r,full _,right _⟩
  rw [distinct.count,once.count,if_pos hit,if_pos (full r)]

-- In a finite uniform experiment enumerate the complete independent
-- product once. The two lists of observations agree up to permutation.
-- Any deterministic processing of the public transcript preserves this.
theorem uniform {B : Type} (valid : s.Valid) (data : Data F)
    (allCoins : List s.Coins) (once : allCoins.Nodup) (full : ∀ r, r ∈ allCoins)
    (process : Schedule F × List (Air.Row F) → B) :
    (allCoins.map (fun r => process (s.view data r))).Perm
      (allCoins.map (fun r => process (s.simulate r))) := by
  obtain ⟨f,g,left,right,same⟩ := s.simulator valid data
  have perm := permute_coins allCoins once full left right
  have obs := perm.map (fun r => process (s.simulate r))
  simpa only [List.map_map,Function.comp_def,same] using obs

-- Interpolation preserves the actual rows on the trace and the degree
-- ceiling for each column, including the two public selectors.
theorem interpolates (valid : s.Valid) (data : Data F) (coins : s.Coins)
    {x : F} (hit : x ∈ s.roots) :
    s.extend data coins x = s.table data coins x := by
  apply Extraction.ext
  intro j
  have same := (Opening.hits (Extraction.column (s.table data coins) j)
    valid.domain.invertible valid.domain.distinct valid.domain.roots x
    (valid.domain.roots x hit)).1 hit
  cases j <;> exact same

theorem degree (data : Data F) (coins : s.Coins) (j : Extraction.Slot) :
    Degree (s.n-1) (Extraction.column (s.extend data coins) j) := by
  have h := Opening.degree s.n (Extraction.column (s.table data coins) j) s.roots
  cases j <;> exact h

theorem constraints (valid : s.Valid) (data : Data F) (coins : s.Coins) :
    Air.Valid (s.roots.map (s.extend data coins)) ↔
      ∀ x ∈ s.active,
        Air.constraint ⟨data .x x,data .y x,data .z x,(s.selectors x).1,(s.selectors x).2⟩ = 0 := by
  have eq : s.roots.map (s.extend data coins) = s.roots.map (s.table data coins) :=
    List.map_congr_left fun _ h => s.interpolates valid data coins h
  rw [eq]
  constructor
  · intro holds x hx
    rw [← s.real_row valid data coins hx]
    exact holds _ (List.mem_map_of_mem (by simp [roots,hx]))
  · intro live r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    simp only [roots,List.mem_append] at hx
    rcases hx with (h|h)|h
    · rw [s.real_row valid data coins h]
      exact live x h
    · rw [s.reserved_row valid data coins h]; exact Air.inactive ..
    · rw [s.alignment_row valid data coins h]; exact Air.inactive ..

-- The controls exercise exact arithmetic only. The finite-uniform
-- permutation result does not require enumerating the field in code.
private def pair : Schedule Rat :=
  ⟨[1],[-1],[],fun _ => (1,0),[3],[3,3]⟩

#guard pair.n == 2 && pair.roots == [1,-1] &&
  pair.points.eraseDups.length == pair.reserve.length &&
  pair.points.all (fun x => x^pair.n != 1)

private def exampleData : Data Rat
  | .x, _ => 3
  | .y, _ => 4
  | .z, _ => 7

private def readout (rows : List (Air.Row Rat)) :=
  rows.map fun r => [r.x,r.y,r.z,r.add,r.mul]

#guard
  let coins : pair.Coins := fun i =>
    match i.1 with | .x => 2 | .y => 1 | .z => 6
  let shift := pair.lift (pair.primary exampleData)
  let actual := readout (pair.view exampleData coins).2
  let simulated := readout (pair.simulate (fun i => coins i + shift i)).2
  actual == simulated && actual == [[4,7,8,2,0],[4,7,8,2,0]]

#guard
  let r : Schedule Rat := ⟨[],[1,-1],[],fun _ => (0,0),[],[3,-2,3]⟩
  let wanted : r.Targets := fun i => i.2.val + 1
  let out := r.observe (r.lift wanted)
  out (.x,⟨3,by simp [r]⟩) == 4 && out (.z,⟨-2,by simp [r]⟩) == -1

#guard
  let packed : Schedule Rat := ⟨[1,-1],[],[],fun _ => (0,1),[],[]⟩
  let coins : packed.Coins := fun _ => 0
  (packed.view exampleData coins).2.isEmpty && (packed.simulate coins).2.isEmpty

#guard Merkle.Batch.padded 8 0 == 8 && Merkle.Batch.padded 8 1 == 16

#print axioms observe_lift
#print axioms onto
#print axioms observe_add
#print axioms full
#print axioms growth
#print axioms empty
#print axioms shifted
#print axioms simulator
#print axioms uniform
#print axioms interpolates
#print axioms degree
#print axioms constraints
end Schedule
end No.PaddingMask
