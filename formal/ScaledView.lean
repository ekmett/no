import ReserveView
import ScaledComplete

/- One public schedule, with a fresh independent degree below 2n mask
   for all 25 weighted columns. Its only disclosed values are at the
   signed sample points. The mixed vector itself may be disclosed. -/
namespace No.ScaledView
open PaddingMask ScalarReserve SplitReserve
open WireOpening (Reply)
noncomputable section
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F]

structure Setup (F : Type) [Lean.Grind.Field F] [DecidableEq F] where
  s : Schedule F
  b : F
  u : F
  scale : F
  samples : List F
  domain : List F
  weights : List F
  layout : Geometry s b u scale samples
  cosets : TwoCoset.Geometry s.n u scale domain
  onDomain : samples ⊆ domain
  width : weights.length = 25

namespace Setup
variable (p : Setup F)
abbrev Mask := MaskedView.Space p.s.n p.domain

def positive : 0 < p.s.reserve.length := List.length_pos_of_mem p.layout.hit

-- Use a single polynomial on every queried point. The argument for
-- existence uses only the schedule roots and the full reserve tape.
def aux (d : p.s.Coins) (j : Column) : Batch.Col F :=
  (ReserveFactor.factor p.s p.layout.valid p.positive d j).choose

theorem aux_eq (d : p.s.Coins) (j : Column) (x : F) :
    noise p.s d j x = ReserveFactor.Z p.s x * p.aux d j x :=
  (ReserveFactor.factor p.s p.layout.valid p.positive d j).choose_spec.2 x

def X (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) := wires p.s data p.b k d

def observed (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) :=
  ReserveView.observe p.s p.b p.u p.scale p.samples data k d

theorem observations (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) :
    p.observed data k d =
      ⟨p.X data k d p.u,fun j => p.aux d j p.u,
        p.samples.map fun x => (x,p.X data k d x,fun j => p.aux d j (p.scale*x))⟩ := by
  have back (x : F) (away : x^p.s.n ≠ 1) :
      (fun j => noise p.s d j x / ReserveFactor.Z p.s x) = fun j => p.aux d j x := by
    have nz := ReserveFactor.nonzero p.s p.layout.valid away
    funext j
    rw [p.aux_eq]
    grind
  simp only [observed,ReserveView.observe,ReserveView.expose,view,List.map_map,
    Function.comp_def,back p.u p.layout.away]
  congr 1
  apply List.map_congr_left
  intro x hx
  dsimp only
  rw [back _ (p.layout.shifted x hx).1]
  rfl

-- The exact input needed by the composition theorem, and the original
-- opening equation for this same witness at the distinguished point.
def Represents {plan : Rows} (r : plan.Witness) (cast : Nat → F) (data : Schedule.Data F) :=
  (∀ k d, Air.Valid (p.s.roots.map (p.X data k d))) ∧
  ∀ k, Rows.claims cast plan p.s.n p.s.active p.u
       (MaskedWire.respond p.s r cast (seed p.s p.b k) p.u) =
    HonestFri.claims (p.s.extend data (seed p.s p.b k)) p.u

theorem represent {plan : Rows} {q : Nat} (e : Air.Encoding F q) (r : plan.Witness)
    (order : p.s.active.map p.s.selectors = MaskedWire.selectors plan)
    (honest : Record.check plan.plan r.inputs = true) :
    ∃ data, p.Represents r e.cast data := by
  obtain ⟨data,bridge⟩ := MaskedWire.bridge p.s p.layout.valid order r e
  refine ⟨data,?_,fun k => funext ((bridge _).2.2.2 p.u p.layout.away)⟩
  intro k d
  let tape := total p.s p.b k d
  apply (p.s.constraints p.layout.valid data tape).mpr
  intro x hx
  rw [← p.s.real_row p.layout.valid data tape hx]
  have active := r.active e honest
  rw [← (bridge tape).1] at active
  exact active _ (List.mem_map_of_mem hx)

def reduced (v : View F) :=
  ScaledMix.reduced p.s p.u (HonestFri.claims (fun _ => v.outside) p.u) v.atOutside

theorem claims {plan : Rows} {r : plan.Witness} {cast : Nat → F} {data : Schedule.Data F}
    (good : p.Represents r cast data) (k : Seed F) (d : p.s.Coins) :
    p.reduced (p.observed data k d) = Rows.claims cast plan p.s.n p.s.active p.u
      (MaskedWire.respond p.s r cast (seed p.s p.b k) p.u) := by
  rw [good.2 k,p.observations]
  have sub := difference p.s data p.b k d p.u
  have noiseAt : (fun j => noise p.s d j p.u) =
      fun j => ReserveFactor.Z p.s p.u * p.aux d j p.u := funext (fun j => p.aux_eq d j _)
  rw [noiseAt] at sub
  funext j
  cases j <;> simp only [reduced,ScaledMix.reduced,ScaledMix.adjust,HonestFri.claims,
    Extraction.column,← sub,subtract,X] <;> grind

theorem recover {plan : Rows} {r : plan.Witness} {cast : Nat → F} {data : Schedule.Data F}
    (good : p.Represents r cast data) (k : Seed F) (d : p.s.Coins) :
    ReserveView.recover p.s p.u plan cast (p.observed data k d) =
      MaskedWire.respond p.s r cast (seed p.s p.b k) p.u := by
  have eq := p.claims good k d
  have x := congrFun eq .x
  have y := congrFun eq .y
  have z := congrFun eq .z
  let v := p.observed data k d
  change ReserveView.recover p.s p.u plan cast v = _
  unfold ReserveView.recover MaskedWire.recover
  have cancel (v w : F) : v+w-v=w := by grind
  change WireOpening.Reply.mk (p.reduced v .x - _) (p.reduced v .y - _)
    (p.reduced v .z - _) = _
  unfold v
  rw [x,y,z]
  simp [Rows.claims,RetainedOpening.claims,Rows.query,WireOpening.Reply.get,cancel]

def weighted (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) :=
  ScaledComplete.weighted p.s.n p.s.reserve.length p.u p.scale p.weights
    (p.X data k d) (p.aux d)

theorem low {plan : Rows} {r : plan.Witness} {cast : Nat → F} {data : Schedule.Data F}
    (good : p.Represents r cast data) (k : Seed F) (d : p.s.Coins) :
    Composition.Fits p.domain (2*p.s.n-1) (Batch.sum (fun _ => 0) (p.weighted data k d)) := by
  have deg : Air.TraceDegree (p.X data k d) p.s.n :=
    ⟨p.s.degree data (total p.s p.b k d) .x,p.s.degree data (total p.s p.b k d) .y,
      p.s.degree data (total p.s p.b k d) .z,p.s.degree data (total p.s p.b k d) .add,
      p.s.degree data (total p.s p.b k d) .mul⟩
  have size := ReserveFactor.size p.s p.layout.valid
  exact ScaledComplete.payload p.cosets deg p.layout.valid.domain (good.1 k d)
    p.positive (by omega) (fun j => (ReserveFactor.factor p.s p.layout.valid p.positive d j).choose_spec.1)
    p.width

-- Compute the 25 weighted values at a sample, using only the
-- outside row, R(u), the sampled row, R(scale*x) and public inputs.
def localValue (a : Air.Row F) (r : Column → F) (x : F)
    (row : Air.Row F) (shifted : Column → F) :=
  let cols := ScaledMix.columns p.s.n p.s.reserve.length p.u p.scale
    (fun _ => row) (fun j _ => shifted j) (HonestFri.claims (fun _ => a) p.u) r
  Batch.sum (fun _ => 0) (cols.zip p.weights) x

omit [DecidableEq F] in
private theorem eval (x : F) (base : Batch.Col F) (vs : List (Batch.Col F)) (weights : List F) :
    Batch.sum base (vs.zip weights) x =
      ((vs.map (· x)).zip weights).foldl (fun z e => z + e.2*e.1) (base x) := by
  induction vs generalizing base weights with
  | nil => rfl
  | cons v vs ih =>
    cases weights with
    | nil => rfl
    | cons w ws => exact ih (Batch.mix base v w) ws

theorem local_eq (t : F → Air.Row F) (R : Column → F → F) (x : F) :
    p.localValue (t p.u) (fun j => R j p.u) x (t x) (fun j => R j (p.scale*x)) =
      Batch.sum (fun _ => 0) (ScaledComplete.weighted p.s.n p.s.reserve.length
        p.u p.scale p.weights t R) x := by
  unfold localValue ScaledComplete.weighted
  dsimp only
  rw [eval,eval]
  rfl

abbrev Transcript (F : Type) := View F × (F → F) × List (F × F)

def release (v : View F) (V : F → F) : Transcript F :=
  (v,V,v.samples.map fun (x,row,shifted) =>
    (x,V x - p.localValue v.outside v.atOutside x row shifted))

def actual (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) (M : p.Mask) :
    Transcript F :=
  let V := MaskedView.mix p.domain M.val (p.weighted data k d)
  (p.observed data k d,V,p.samples.map fun x => (x,M.val x))

theorem release_eq (data : Schedule.Data F) (k : Seed F) (d : p.s.Coins) (M : p.Mask) :
    p.actual data k d M =
      p.release (p.observed data k d) (MaskedView.mix p.domain M.val (p.weighted data k d)) := by
  unfold actual release
  dsimp only
  rw [p.observations]
  simp only [List.map_map,Function.comp_def,Prod.mk.injEq,true_and]
  apply List.map_congr_left
  intro x hit
  dsimp only
  rw [local_eq,MaskedView.mix,if_pos (p.onDomain hit),MaskedMix.sum_eq]
  simp only [weighted,show ∀ a b : F, a+b-b = a by intro a b; grind]

theorem conditional {plan : Rows} {r : plan.Witness} {cast : Nat → F} {data : Schedule.Data F}
    (good : p.Represents r cast data) (k : Seed F) (d : p.s.Coins)
    (masks : List p.Mask) (once : masks.Nodup) (full : ∀ M, M ∈ masks) :
    (masks.map (p.actual data k d)).Perm
      (masks.map fun V => p.release (p.observed data k d) V.val) := by
  have perm := (MaskedView.translation (p.low good k d) masks once full).map
    (p.release (p.observed data k d))
  rw [show p.actual data k d = _ from funext (p.release_eq data k d)]
  simpa only [List.map_map,Function.comp_def] using perm

end Setup
end

#print axioms Setup.represent
#print axioms Setup.claims
#print axioms Setup.recover
#print axioms Setup.low
#print axioms Setup.local_eq
#print axioms Setup.conditional
end No.ScaledView
