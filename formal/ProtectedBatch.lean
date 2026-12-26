import AdaptiveMerkle
import GoldPublic
import GoldRotatedLate

/- The five protected v3 trees in commitment order. Tree tags do not
   change with the draws. Both stages use signed addresses, but only
   the two base-field Goldilocks tables include the rotated rows. -/
namespace No.ProtectedBatch
open Merkle.Batch SaltedBatch ScalarView PrimeField
open Goldilocks (F)
open GoldCubic (E)
open PaddingMask (Column)
open Encoding (Bytes)
noncomputable section

def tags : List Tag := [⟨0,0⟩,⟨1,0⟩,⟨1,1⟩,⟨2,0⟩,⟨2,1⟩]

def schedule (l g : Nat) : Schedule where
  trees := tags
  unique := by decide
  height t := if t.stage = 1 then l+2 else g+2
  skip _ := 2
  ids _ := []
  bounded := by simp [InRange]

def requests (l g : Nat) (native gold : List Nat) (t : Tag) :=
  if t.stage = 1 then paired (l+1) native
  else if t = ⟨2,1⟩ then paired (g+1) gold
  else GoldMerkle.indices g gold

def choice (l g : Nat) (native gold : List Nat) : (schedule l g).Choice where
  ids := requests l g native gold
  bounded := by
    intro t _
    simp only [schedule,requests]
    split
    · exact paired_range _ _
    · split
      · exact paired_range _ _
      · exact GoldMerkle.range _ _

theorem salt_count (l g : Nat) :
    (schedule l g).sites.length = 2*2^(l+2) + 3*2^(g+2) := by
  simp [Schedule.sites,schedule,tags]
  omega

private def axis : Nat → Column
  | 0 => .x
  | 1 => .y
  | _ => .z

-- The three helper bits come first. The accumulator columns follow
-- in X, Y, Z order with the low digit first.
def helpers (h : Column → F) (a : Column → Fin 8 → F) : GoldTables.Last := fun i =>
  if i.val < 3 then h (axis i.val) else
    a (axis ((i.val-3)/8)) ⟨(i.val-3)%8,Nat.mod_lt _ (by decide)⟩

theorem helpers_eq (first : GoldTables.First) (h : Column → F) (a : Column → Fin 8 → F)
    (i : EarlyRows.Column Column) :
    GoldMix.join first (helpers h a) i = GoldCubic.embed
      (match i with | .bit j => first j | .late c => h c | .acc c j => a c j) := by
  cases i with
  | bit => rfl
  | late c => cases c <;> rfl
  | acc c j =>
    have each (c : Column) : ∀ j : Fin 8,
        GoldMix.join first (helpers h a) (.acc c j) = GoldCubic.embed (a c j) := by
      intro u
      have mem : u ∈ List.finRange 8 := List.mem_iff_getElem.mpr ⟨u.val,by simp,by simp⟩
      simp [List.finRange_succ] at mem
      rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> cases c <;> rfl
    exact each c j

def codec (sel : NativeProjection.Selection) (latePoint : Nat → Residue sel.field)
    (earlyPoint : Nat → F) : Script.Codec (Residue sel.field) F E where
  locate i := match i.1.stage, i.1.purpose with
    | 0,_ => .bits (earlyPoint i.2)
    | 1,0 => .trace (latePoint i.2)
    | 1,_ => .auxiliary (latePoint i.2)
    | 2,0 => .helpers (earlyPoint i.2)
    | _,_ => .mask (earlyPoint i.2)
  trace := BatchBytes.rowBytes (fun x => Encoding.little 32 (val sel.field x))
  auxiliary m r := GoldRotatedLate.auxBytes (m,r)
  bits := GoldMerkle.early.emit
  helpers h a := GoldMerkle.late.emit (helpers h a)
  mask := GoldMerkle.cubic.emit

variable {P : Record.Plan} {sel : NativeProjection.Selection}
  (p : Script P sel F E) (lp : Nat → Residue sel.field) (gp : Nat → F)
  (z : List LateMask.Coin → Script.Data F)
  (data : PaddingMask.Schedule.Data (Residue sel.field))
  (d : p.late.s.Coins) (bs : List LateMask.Coin) (M : p.late.Mask)
  (draw : p.Draws) (m : p.Masks) (i : Nat)

theorem bits_eq {r : Rows.Witness (MaskedSound.layout P)} (good : p.Honest r bs (z bs)) :
    p.committed z data (codec sel lp gp) (d,bs,M,draw,m) (⟨0,0⟩,i) =
      GoldMerkle.early.emit fun j =>
        EarlyMasked.first p.base (EarlyGeometry.depth p.w) (EarlyGeometry.h p.base p.w)
          (GoldView.body r bs)
          (fun k j => EarlyView.pad (GoldSample.bytes P 1) p.reserve draw k (.bit j)) j (gp i) := by
  apply congrArg GoldMerkle.early.emit
  funext j
  exact congrFun ((good draw).1 j) (gp i)

theorem trace_eq :
    p.committed z data (codec sel lp gp) (d,bs,M,draw,m) (⟨1,0⟩,i) =
      BatchBytes.rowBytes (fun x => Encoding.little 32 (val sel.field x))
        (ScalarReserve.wires p.late.s data p.late.b (secret sel bs) d (lp i)) := rfl

theorem aux_eq :
    p.committed z data (codec sel lp gp) (d,bs,M,draw,m) (⟨1,1⟩,i) =
      GoldRotatedLate.auxBytes (M.val (lp i),fun j =>
        (ReserveFactor.factor p.late.s p.late.layout.valid p.late.positive d j).choose
          (p.late.scale * lp i)) := rfl

-- One group per draw, before sorting or deduplication. Rotations
-- wrap modulo the full coset. Only the two signs disclose mask cells.
def group (g : Nat) (xs : List Nat) := xs.flatMap fun i =>
  let j := i % (2^(g+1))
  let u := j + 2^(g+1)
  [j,u,GoldMerkle.rotate g j,GoldMerkle.rotate g u]

theorem group_iff (g : Nat) (xs : List Nat) (i : Nat) :
    i ∈ group g xs ↔ i ∈ GoldMerkle.indices g xs := by
  simp only [GoldMerkle.indices,List.mem_append,List.mem_map,group,paired,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem ordered_group (g : Nat) (xs : List Nat) :
    ordered (group g xs) = ordered (GoldMerkle.indices g xs) :=
  aliases (group_iff g xs)

variable {l g : Nat} {late early : List Nat} (policy : Schedule.Roots → AdaptiveScaled.Policy p.late)
  (roots : Schedule.Roots) (o : Script.Observation sel F E)

-- The hypothesis fixes the point lists computed from the public draws,
-- without assuming anything about the observed row values.
structure Samples (l g : Nat) (late early : List Nat) : Prop where
  native : (policy roots).ask (AdaptiveScaled.head o.1.1) o.1.2.1 = (paired (l+1) late).map lp
  gold : o.2.2.2.2.1.1 = (group g early).map gp

theorem reached (samples : Samples p lp gp policy roots o l g late early) (tag : Tag)
    (live : tag ∈ tags) (hit : i ∈ requests l g late early tag) :
    AdaptiveMerkle.reached p policy (codec sel lp gp) roots o (tag,i) := by
  simp only [tags,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl|rfl|rfl|rfl|rfl
  · change i ∈ GoldMerkle.indices g early at hit
    change gp i ∈ o.2.2.2.2.1.1
    rw [samples.gold]
    exact List.mem_map_of_mem ((group_iff g early i).mpr hit)
  · change lp i ∈ (policy roots).ask (AdaptiveScaled.head o.1.1) o.1.2.1
    rw [samples.native]
    exact List.mem_map_of_mem (show i ∈ paired (l+1) late from hit)
  · change lp i ∈ (policy roots).ask (AdaptiveScaled.head o.1.1) o.1.2.1
    rw [samples.native]
    exact List.mem_map_of_mem (show i ∈ paired (l+1) late from hit)
  · change i ∈ GoldMerkle.indices g early at hit
    change gp i ∈ o.2.2.2.2.1.1
    rw [samples.gold]
    exact List.mem_map_of_mem ((group_iff g early i).mpr hit)
  · unfold AdaptiveMerkle.reached Script.reached
    dsimp only [codec]
    rw [samples.gold]
    have here := List.mem_map_of_mem (f:=gp) (show i ∈ paired (g+1) early from hit)
    refine Eq.mp (congrArg (fun xs => gp i ∈ xs) ?_) here
    clear samples hit here
    induction early with
    | nil => rfl
    | cons j js ih =>
      let a := j % 2^(g+1)
      exact congrArg (fun xs => gp a :: gp (a+2^(g+1)) :: xs) ih

theorem covers (earlyWeights : Schedule.Roots → Script.Late sel → List E)
    (ask : Schedule.Roots → p.Ask) (x : p.Input)
    (samples : Samples p lp gp policy roots
      (AdaptiveMerkle.emit p policy earlyWeights ask z data roots x) l g late early) :
    ((schedule l g).select (choice l g late early)).Covers
      (p.committed z data (codec sel lp gp) x)
      (Script.read (codec sel lp gp) (AdaptiveMerkle.emit p policy earlyWeights ask z data roots x)) := by
  rintro ⟨t,i⟩ live hit
  exact AdaptiveMerkle.point p policy earlyWeights ask z data _ roots x (t,i)
    (reached p lp gp i policy roots _ samples t live.1 hit)

-- Field points of the Goldilocks trace and the wraparound next-row
-- rotation. The two signs use positions exactly half a domain apart.
def goldPoint (w i : Nat) :=
  EarlyGeometry.shift Goldilocks.encoding * EarlyGeometry.outer Goldilocks.encoding w ^ i

theorem embedded (w i : Nat) : GoldCubic.embed (goldPoint w i) = GoldMerkle.point w i := by
  rw [goldPoint,← GoldCubic.embed_mul,GoldCubic.embed_pow]
  simp only [GoldMerkle.point,EarlyGeometry.shift,EarlyGeometry.outer,GoldMerkle.enc,
    GoldCubic.encoding,GoldCubic.embed_pow]

theorem gold_group (w : Nat) (fit : EarlyGeometry.depth w ≤ 30) (xs : List Nat) :
    (group (EarlyGeometry.depth w) xs).map (goldPoint w) =
      xs.flatMap fun j =>
        let x := goldPoint w (j % 2^(EarlyGeometry.depth w + 1))
        let y := EarlyGeometry.g Goldilocks.encoding w * x
        [x,-x,y,-y] := by
  have rotated (i) : goldPoint w (GoldMerkle.rotate (EarlyGeometry.depth w) i) =
      EarlyGeometry.g Goldilocks.encoding w * goldPoint w i := by
    have inj {x y : F} (eq : GoldCubic.embed x = GoldCubic.embed y) : x = y :=
      congrArg GoldCubic.E.c0 eq
    apply inj
    rw [embedded,GoldMerkle.next w fit,← GoldCubic.embed_mul,embedded]
    simp only [EarlyGeometry.g,EarlyGeometry.outer,GoldMerkle.enc,GoldCubic.encoding,
      GoldCubic.embed_pow]
  have opp (i) : goldPoint w (i+2^(EarlyGeometry.depth w + 1)) = -goldPoint w i := by
    have h := EarlyGeometry.half Goldilocks.encoding w fit
    rw [← Nat.pow_succ'] at h
    rw [goldPoint,goldPoint,Lean.Grind.Semiring.pow_add,h]
    grind
  unfold group
  rw [List.map_flatMap]
  apply congrArg (List.flatMap · xs)
  funext j
  simp only [List.map_cons,List.map_nil,rotated,opp]
  grind

theorem native_group (root shift : Residue sel.field) (half : root^(2^(l+1)) = -1)
    (xs : List Nat) :
    (paired (l+1) xs).map (fun i => shift * root^i) =
      xs.flatMap fun j =>
        let x := shift * root^(j % 2^(l+1))
        [x,-x] := by
  rw [paired,List.map_flatMap]
  apply congrArg (List.flatMap · xs)
  funext j
  simp only [List.map_cons,List.map_nil,Lean.Grind.Semiring.pow_add]
  grind

#print axioms bits_eq
#print axioms trace_eq
#print axioms aux_eq
#print axioms helpers_eq
#print axioms salt_count
#print axioms covers
#print axioms gold_group
#print axioms native_group
end
end No.ProtectedBatch
