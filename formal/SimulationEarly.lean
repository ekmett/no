import SimulationTables
import SimulationRows
import SimulationCost

/- Count the actual extension calls of the early simulated rows.
   The 35 trace columns have scalar values. The two public compression
   tables have cubic values, so their transform counts stay separate. -/
namespace No.SimulationEarly
open SimulationTransform (Work tableProfile)
open SimulationRows (Axes Tables Coins)
open SimulationTables (compress selectors)
open ProtectedSetup (Limits Chosen script)
open ProtectedPrefix (gold)
open GoldRate (Axis)
open GoldMix (Spec)
open Goldilocks (F encoding)
open GoldCubic (E)
open EarlyGeometry (depth)
set_option autoImplicit false

structure Cost where
  columns : Work
  compression : Work
  selectors : Nat
  deriving Repr, DecidableEq

instance : Zero Cost := ⟨⟨0,0,0⟩⟩

def profile (k : Nat) : Cost :=
  ⟨(tableProfile k).times 35,tableProfile k + tableProfile k,4*(9*2^k+3)⟩

def Within (P : Record.Plan) (c : Cost) := c = 0 ∨ c = profile (gold P)
theorem zero_bound (P : Record.Plan) : Within P 0 := .inl rfl

variable {T : Type} {n : Nat}

private def collect (f : Fin n → T × Work) :=
  let xs := List.ofFn f
  ((xs.map Prod.fst).toArray,xs.foldr (fun p w => p.2+w) 0)

private def axes (f : Axis → T × Work) :=
  let (x,a) := f .x
  let (y,b) := f .y
  let (z,c) := f .z
  (Axes.mk x y z,a+b+c)

def build (s : Spec) (c : Coins s) : Tables × Work :=
  let w := GoldMix.width 2048 s
  let free := EarlyView.pad s.bytes 2048 c
  let v := EarlyMasked.fill s.bytes (fun _ _ => 0) free
  let extend := fun j => SimulationTransform.table (depth w) (EarlyGeometry.h encoding w)
    (EarlyGeometry.outer encoding w) (EarlyGeometry.shift encoding) (fun i => v i j)
  let (bits,a) := collect fun j : Fin 8 => extend (.bit j)
  let (helper,b) := axes fun j => extend (.late j)
  let (sums,d) := axes fun j => collect fun k : Fin 8 => extend (.acc j k)
  (⟨bits,helper,sums⟩,a+b+d)

def release (s : Spec) (c : Coins s) (ws : List E) (ids : List Nat) (V : E → E) :
    EarlyMixedView.Plan.View F E Axis × Cost :=
  let w := GoldMix.width 2048 s
  let (tables,fees) := build s c
  let cells := ProtectedBatch.group (depth w) ids
  let (cache,entries) := selectors w s
  let (coeff,work) := compress w s ws
  let mix := GoldMix.cachedMix w s ws cache coeff
  let masks := (Merkle.Batch.paired (depth w+1) ids).map fun i =>
    V (GoldMerkle.point w i) - SimulationRows.payload w mix tables i
  ((V,(cells.map (ProtectedBatch.goldPoint w),cells.map tables.row),masks),⟨fees,work,entries⟩)

variable {P : Record.Plan} (lim : Limits P)
  {sel : NativeProjection.Selection} {u : LinkedComplete.Field sel} (ok : Chosen P sel u)
  (a : WireOpening.Reply (LinkedComplete.Field sel))
  (ws : List E) (ids : List Nat) (M : (script lim ok).Masks) (coins : (script lim ok).Draws)

def early :=
  let words := SimulationRows.packed lim ok
  let s : Spec := ⟨GoldSample.bytes P 1,sel.field.q,SimulationRows.coeff (sel:=sel) words,
    fun j => PrimeField.val sel.field (a.get (MaskedAD.slot j))⟩
  release s coins ws ids M.val

private theorem collect_pairs (f : Fin n → T) (w : Work) :
    collect (fun i => (f i,w)) = (Array.ofFn f,w.times n) := by
  unfold collect
  rw [← List.toArray_ofFn]
  have pair : (List.ofFn (fun i => (f i,w))).map Prod.fst = List.ofFn f ∧
      (List.ofFn (fun i => (f i,w))).foldr (fun p s => p.2+s) 0 = w.times n := by
    induction n with
    | zero =>
      simp only [List.ofFn_zero,List.map_nil,List.foldr_nil,Work.times,Nat.zero_mul]
      exact ⟨trivial,rfl⟩
    | succ n ih =>
      obtain ⟨xs,work⟩ := ih (fun i => f i.succ)
      simp only [List.ofFn_succ,List.map_cons,List.foldr_cons,xs,work,true_and]
      simp only [Work.times,Nat.succ_mul]
      simp only [Nat.add_comm _ w.leaves,Nat.add_comm _ w.scaled,Nat.add_comm _ w.outputs,
        Nat.add_comm _ w.twiddles]
      rfl
  exact Prod.mk.injEq .. |>.mpr ⟨congrArg List.toArray pair.1,pair.2⟩

private theorem addAll (w : Work) :
    w.times 8 + (w+w+w) + (w.times 8 + w.times 8 + w.times 8) = w.times 35 := by
  cases w with
  | mk a b c d =>
    change Work.mk (8*a+(a+a+a)+(8*a+8*a+8*a)) (8*b+(b+b+b)+(8*b+8*b+8*b))
      (8*c+(c+c+c)+(8*c+8*c+8*c)) (8*d+(d+d+d)+(8*d+8*d+8*d)) = _
    simp only [Work.times,Work.mk.injEq]
    omega

theorem build_eq (s : Spec) (c : Coins s) :
    build s c = (SimulationRows.build s c,(tableProfile (depth (GoldMix.width 2048 s))).times 35) := by
  simp only [build,SimulationTransform.table_eq,collect_pairs,axes,addAll]
  rfl

theorem release_eq (s : Spec) (c : Coins s) (ws : List E) (ids : List Nat) (V : E → E) :
    release s c ws ids V =
      (SimulationRows.release s c ws ids V,profile (depth (GoldMix.width 2048 s))) := by
  simp only [release,build_eq,SimulationTables.selectors_eq,SimulationTables.compress_eq]
  rfl

theorem early_exact :
    early lim ok a ws ids M coins =
      (SimulationRows.early lim ok a ws ids M coins,profile (gold P)) := by
  simp only [early,release_eq,SimulationRows.early,Prod.mk.injEq,true_and]
  rfl

theorem early_eq :
    (early lim ok a ws ids M coins).1 = SimulationRows.early lim ok a ws ids M coins := by
  rw [early_exact]

theorem early_bound : Within P (early lim ok a ws ids M coins).2 := by
  rw [early_exact]
  exact .inr rfl

-- These maxima concern the transform and selector traversals. They
-- exclude twist-vector preparation, higher-level row arithmetic and
-- the cost of each arithmetic primitive or caller-supplied function.
structure Maxima (c : Cost) : Prop where
  columnLeaves : c.columns.leaves ≤ 45875200
  columnScales : c.columns.scaled ≤ 449576960
  columnOutputs : c.columns.outputs ≤ 899153920
  columnTwiddles : c.columns.twiddles ≤ 45875130
  compressionLeaves : c.compression.leaves ≤ 2621440
  compressionScales : c.compression.scaled ≤ 25690112
  compressionOutputs : c.compression.outputs ≤ 51380224
  compressionTwiddles : c.compression.twiddles ≤ 2621436
  selectorEntries : c.selectors ≤ 9437196

private theorem table_bound (k : Nat) (size : k ≤ 18) :
    let w := tableProfile k
    w.leaves ≤ 1310720 ∧ w.scaled ≤ 12845056 ∧ w.outputs ≤ 25690112 ∧
      w.twiddles ≤ 1310718 := by
  have a := Nat.pow_le_pow_right (show 0 < 2 by decide) size
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.add_le_add_right size 2)
  have x := Nat.mul_le_mul size a
  have y := Nat.mul_le_mul (Nat.add_le_add_right size 2) b
  change 2^k+2^(k+2) ≤ _ ∧ k*2^k/2+(k+2)*2^(k+2)/2 ≤ _ ∧
    k*2^k+(k+2)*2^(k+2) ≤ _ ∧ (2^k-1)+(2^(k+2)-1) ≤ _
  omega

include lim in
theorem limits {c : Cost} (bound : Within P c) : Maxima c := by
  have size := (GoldEnvelope.depth_bounds lim).2
  rcases bound with rfl|rfl
  · constructor <;> decide
  obtain ⟨l,s,o,t⟩ := table_bound (gold P) size
  have n := Nat.pow_le_pow_right (show 0 < 2 by decide) size
  let w := tableProfile (gold P)
  change Maxima ⟨⟨35*w.leaves,35*w.scaled,35*w.outputs,35*w.twiddles⟩,
    ⟨w.leaves+w.leaves,w.scaled+w.scaled,w.outputs+w.outputs,w.twiddles+w.twiddles⟩,
    4*(9*2^gold P+3)⟩
  constructor <;> dsimp only [w] <;> omega

#print axioms build_eq
#print axioms release_eq
#print axioms early_exact
#print axioms early_eq
#print axioms early_bound
#print axioms limits
end No.SimulationEarly
