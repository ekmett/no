import GoldMixHonest
import FastExtend
import FriVector

/- Cache one base-field extension for each of the 35 free simulator
   columns. All lookups use the original fourfold index, before removing
   repeated addresses or coalescing sibling paths. -/
namespace No.SimulationRows
open GoldCubic (E embed)
open Goldilocks (F encoding)
open GoldRate (Axis)
open GoldMix (Spec)
open GoldMixHonest (plan)
open GoldMerkle (point rotate)
open EarlyGeometry (depth)
open ProtectedBatch (goldPoint group)
open Merkle.Batch (paired)
open EarlyRows (Column)

abbrev Row := Column Axis → F
abbrev Coins (s : Spec) := EarlyView.Coins F Axis s.bytes 2048

structure Axes (T : Type) where
  x : T
  y : T
  z : T

private def all {T : Type} (f : Axis → T) : Axes T := ⟨f .x,f .y,f .z⟩

private def pick {T : Type} (a : Axes T) : Axis → T
  | .x => a.x
  | .y => a.y
  | .z => a.z

private theorem atAxis {T : Type} (f : Axis → T) (a : Axis) : pick (all f) a = f a := by
  cases a <;> rfl

structure Tables where
  bits : Array (Array F)
  helper : Axes (Array F)
  sums : Axes (Array (Array F))

def build (s : Spec) (c : Coins s) : Tables :=
  let w := GoldMix.width 2048 s
  let free := EarlyView.pad s.bytes 2048 c
  let v := EarlyMasked.fill s.bytes (fun _ _ => 0) free
  let extend := fun j => FastExtend.table (depth w) (EarlyGeometry.h encoding w)
    (EarlyGeometry.outer encoding w) (EarlyGeometry.shift encoding) (fun i => v i j)
  ⟨Array.ofFn (fun j : Fin 8 => extend (.bit j)),all (fun a => extend (.late a)),
    all (fun a => Array.ofFn (fun j : Fin 8 => extend (.acc a j)))⟩

def Tables.row (t : Tables) (i : Nat) : Row
  | .bit b => (t.bits[b.val]?.getD #[])[i]?.getD 0
  | .late a => (pick t.helper a)[i]?.getD 0
  | .acc a j => ((pick t.sums a)[j.val]?.getD #[])[i]?.getD 0

def trace (s : Spec) (c : Coins s) :=
  EarlyView.read encoding s.bytes 2048 (fun _ _ => 0) c

variable (s : Spec) (c : Coins s)
  (fit : depth (GoldMix.width 2048 s) ≤ 30)
  {i : Nat} (hi : i < 2^(depth (GoldMix.width 2048 s)+2))

include fit hi in
theorem lookup : (build s c).row i = trace s c (goldPoint (GoldMix.width 2048 s) i) := by
  funext j
  cases j <;> simp only [Tables.row,build,atAxis,Array.getElem?_ofFn,
    dif_pos (Fin.isLt _),Option.getD_some,FastExtend.lookup _ _ _ _ _ hi]
  all_goals
    rw [FFT.extended _ _ _ _ (EarlyGeometry.outer_ok encoding (GoldMix.width 2048 s) fit) hi]
    rfl

private def bits (r : Row) : GoldTables.First := fun j => r (.bit j)

private def helpers (r : Row) : GoldTables.Last :=
  ProtectedBatch.helpers (fun a => r (.late a)) (fun a j => r (.acc a j))

def payload (w : Nat) (f : GoldTables.Mix) (t : Tables) (i : Nat) :=
  let here := t.row i
  let next := t.row (rotate (depth w) i)
  f i (point w i) (bits here) (helpers here) (bits next) (helpers next) 0

include fit hi in
theorem payload_eq (ws : List E) :
    let w := GoldMix.width 2048 s
    let t := trace s c
    payload w (GoldMix.mix w s ws) (build s c) i =
      (plan s ws).payload (goldPoint w i) (t (goldPoint w i))
        (t (goldPoint w (rotate (depth w) i))) := by
  intro w t
  let j := rotate (depth w) i
  have hj : j < 2^(depth w + 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold payload
  rw [lookup s c fit hi,lookup s c fit hj]
  have cell := GoldMixHonest.equation s ws t (fun _ => 0) i fit hi
  refine Eq.trans cell ?_
  let a := plan s ws
  have mem : point w i ∈ a.xs :=
    List.mem_map.mpr ⟨goldPoint w i,GoldMixHonest.on_grid fit i hi,ProtectedBatch.embedded w i⟩
  change MaskedView.mix a.xs (fun _ => 0) (a.weighted t) (point w i) = _
  rw [MaskedView.mix,if_pos mem,GoldMixHonest.next w fit i]
  have eq := a.payload_eq t (goldPoint w i)
  change _ = Batch.sum (fun _ => 0) (a.weighted t) (embed (goldPoint w i)) at eq
  rw [ProtectedBatch.embedded] at eq
  exact eq.symm

-- Use exactly the same cached selectors and two public digit tables as
-- the verifier. There is no assumption that the weight sampler succeeds.
def release (ws : List E) (ids : List Nat) (V : E → E) :
    EarlyMixedView.Plan.View F E Axis :=
  let w := GoldMix.width 2048 s
  let tables := build s c
  let cells := group (depth w) ids
  let cache := GoldSelectors.cache w s
  let coeff := GoldCompress.build w s ws
  let mix := GoldMix.cachedMix w s ws cache coeff
  let masks := (paired (depth w+1) ids).map fun i => V (point w i) - payload w mix tables i
  (V, (cells.map (goldPoint w),cells.map tables.row),masks)

include fit in
private theorem recover (ws : List E) (V : E → E) (ids : List Nat) :
    let w := GoldMix.width 2048 s
    let ms := (paired (depth w+1) ids).map fun i =>
      V (point w i) - payload w (GoldMix.mix w s ws) (build s c) i
    let xs := (group (depth w) ids).map (goldPoint w)
    ms = (plan s ws).recover V xs (xs.map (trace s c)) := by
  let w := GoldMix.width 2048 s
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    let j := i % 2^(depth w+1)
    have lo : j < 2^(depth w+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have left : j < 2^(depth w+2) := by rw [Nat.pow_succ]; omega
    have right : j + 2^(depth w+1) < 2^(depth w+2) := by rw [Nat.pow_succ 2 (depth w+1)]; omega
    simp only [paired,group,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      EarlyMixedView.Plan.recover] at ih ⊢
    rw [payload_eq s c fit left ws,payload_eq s c fit right ws,ih]
    simp only [plan,GoldMixHonest.planAt,ProtectedSetup.inclusion,ProtectedBatch.embedded]
    rfl

include fit in
theorem release_eq (ws : List E) (ids : List Nat) (M : (plan s ws).Masks) :
    release s c ws ids M.val =
      (plan s ws).simulate (fun _ => ProtectedDraws.ask encoding s.bytes 2048 ids)
        ids.length M c := by
  let w := GoldMix.width 2048 s
  let cells := group (depth w) ids
  let xs := cells.map (goldPoint w)
  let t := trace s c
  have samples : EarlyView.simulate encoding s.bytes 2048
      (ProtectedDraws.ask encoding s.bytes 2048 ids) ids.length c =
      (xs,xs.map t) := by
    unfold EarlyView.simulate EarlyView.view
    dsimp only
    rw [ProtectedDraws.gold_points _ _ _ _ fit]
    rfl
  have rows : cells.map (build s c).row = xs.map t := by
    unfold xs
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact lookup s c fit (GoldMerkle.range _ _ _ ((ProtectedBatch.group_iff ..).mp hi))
  unfold EarlyMixedView.Plan.simulate
  refine Eq.trans ?_ (congrArg ((plan s ws).release M.val) samples.symm)
  unfold release
  dsimp only
  rw [rows]
  exact congrArg (fun masks => (M.val,(xs,xs.map t),masks)) (recover s c fit ws M.val ids)

open ProtectedSetup (script Chosen Limits)
open NativeProjection (Selection)
open LinkedComplete (Field)

variable {P : Record.Plan} (lim : Limits P)
  {sel : Selection} {u : Field sel} (ok : Chosen P sel u)
  (a : WireOpening.Reply (Field sel))

-- Freeze each digit column once. Supplying the raw coefficient function
-- to the transforms would repeat the whole AD request at every lookup.
@[noinline] def packed : Axes (Array (Field sel)) :=
  let p := script lim ok
  let weights := ScalarSound.weights P sel p.late.s p.late.b p.late.u
  all fun axis => (weights axis).toArray

def coeff (words : Axes (Array (Field sel))) (axis : Axis) (i : Nat) :=
  PrimeField.val sel.field ((pick words axis)[i]?.getD 0)

theorem packed_eq :
    coeff (sel:=sel) (packed lim ok) = ((script lim ok).plan a).s.coeff := by
  funext j i
  cases j <;> rfl

def early (ws : List E) (ids : List Nat) (M : (script lim ok).Masks)
    (coins : (script lim ok).Draws) :=
  let words := packed lim ok
  let s : Spec := ⟨GoldSample.bytes P 1,sel.field.q,coeff (sel:=sel) words,
    fun j => PrimeField.val sel.field (a.get (MaskedAD.slot j))⟩
  release s coins ws ids M.val

theorem early_eq (ws : List E) (ids : List Nat) (count : ids.length = 512)
    (M : (script lim ok).Masks) (coins : (script lim ok).Draws) :
    let p := script lim ok
    let q := {p.plan a with weights := ws}
    early lim ok a ws ids M coins =
      q.simulate (fun _ => ProtectedDraws.ask p.base (GoldSample.bytes P 1) p.reserve ids)
        p.steps M coins := by
  intro p q
  unfold early
  dsimp only
  rw [packed_eq lim ok a]
  have fit : depth q.w ≤ 30 := (EarlyGeometry.fits _).mpr p.room
  have steps : p.steps = ids.length := count.symm
  rw [steps]
  exact release_eq (p.plan a).s coins fit ws ids M

#print axioms lookup
#print axioms payload_eq
#print axioms release_eq
#print axioms packed_eq
#print axioms early_eq
end No.SimulationRows
