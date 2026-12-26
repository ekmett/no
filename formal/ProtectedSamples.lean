import ProtectedPrefix
import ProtectedDraws

/- Convert the two lists of draw words to the observed row schedules.
   The native observer requests opposite pairs. The Gold observer also
   requests the next-row rotation, in groups of four without deduplication. -/
namespace No.ProtectedDraws
open ProtectedBatch (goldPoint group)
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
open ScalarView
open Goldilocks (F)
open GoldCubic (E)
open PaddingMask (Column)
noncomputable section

def query (e : Air.Encoding F Goldilocks.p) (bytes reserve i : Nat) :
    EarlyView.Query e bytes reserve :=
  let w := EarlyMasked.width bytes reserve
  let j := i % (2*2^EarlyGeometry.depth w)
  ⟨EarlyGeometry.shift e * EarlyGeometry.outer e w ^ j,
    List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (by decide)
      (Nat.two_pow_pos _))),rfl⟩⟩

def ask (e : Air.Encoding F Goldilocks.p) (bytes reserve : Nat) (ids : List Nat) :
    EarlyView.Ask e bytes reserve Column :=
  fun xs _ => (ids[xs.length/4]?).map (query e bytes reserve)

theorem take (e : Air.Encoding F Goldilocks.p) (bytes reserve : Nat) (ids : List Nat)
    (oracle : F → EarlyRows.Column Column → F) (n : Nat) (le : n ≤ ids.length) :
    EarlyView.branch e bytes reserve (ask e bytes reserve ids) oracle n =
      (ids.take n).flatMap fun i =>
        EarlyView.sites e bytes reserve (query e bytes reserve i).val := by
  induction n with
  | zero => simp [EarlyView.branch]
  | succ n ih =>
    rw [EarlyView.branch,ih (by omega),List.take_succ_eq_append_getElem (by omega : n < ids.length)]
    have len : ((ids.take n).flatMap fun i =>
        EarlyView.sites e bytes reserve (query e bytes reserve i).val).length / 4 = n := by
      rw [List.length_flatMap]
      simp only [EarlyView.sites,List.length_cons,List.length_nil,List.map_const',
        List.sum_replicate_nat,List.length_take,Nat.min_eq_left (by omega : n ≤ ids.length)]
      omega
    simp only [ask,len,List.getElem?_eq_getElem (by omega : n < ids.length),
      Option.map_some,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem gold_points (bytes reserve : Nat) (ids : List Nat)
    (oracle : F → EarlyRows.Column Column → F)
    (fit : EarlyGeometry.depth (EarlyMasked.width bytes reserve) ≤ 30) :
    let w := EarlyMasked.width bytes reserve
    EarlyView.branch Goldilocks.encoding bytes reserve (ask Goldilocks.encoding bytes reserve ids)
      oracle ids.length = (group (EarlyGeometry.depth w) ids).map (goldPoint w) := by
  intro w
  rw [take _ _ _ _ _ _ (by omega),List.take_length,ProtectedBatch.gold_group w fit]
  simp only [query,Nat.pow_succ',EarlyView.sites,goldPoint,w]

namespace Draws
variable {P : Record.Plan} {sel : Selection} {l g : Nat}
  (d : Draws sel l g) (p : Script P sel F E)
  (weights : Roots → AdaptiveScaled.Head (Field sel) → {ws : List (Field sel) // ws.length = 25})
  (root shift : Field sel) (cert : root^(2^(l+1)) = -1)
  (domain : p.late.domain = Coset.points (2^(l+2)) root shift)
  (room : 2049 ≤ p.late.s.reserve.length)

def policy (roots : Roots) : AdaptiveScaled.Policy p.late where
  weights a := (weights roots a).val
  width a := (weights roots a).property
  ask a V := MaskedView.samples root shift (l+1) (d.native roots a V).ids
  inside := by
    intro a V x hx
    rw [← MaskedView.paired_eq cert] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [domain]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (Merkle.Batch.paired_range _ _ _ hi),rfl⟩
  enough := by
    intro a V
    rw [TwoCoset.sample_length,Stream.count]
    exact room

def observer (roots : Roots) : p.Ask :=
  fun late V => ask p.base (GoldSample.bytes P 1) p.reserve (d.gold roots late V).ids

variable (earlyWeights : Roots → Script.Late sel → List E)
  (z : List LateMask.Coin → Script.Data F)
  (data : PaddingMask.Schedule.Data (Field sel)) (roots : Roots)

theorem points (base : p.base = Goldilocks.encoding)
    (depth : g = EarlyGeometry.depth p.w) (steps : p.steps = 512) (x : p.Input) :
    let pol := d.policy p weights root shift cert domain room
    let o := AdaptiveMerkle.emit p pol earlyWeights (d.observer p) z data roots x
    ProtectedBatch.Samples p (fun i => shift * root^i) (goldPoint p.w) pol roots o l g
      (d.ids roots o).1 (d.ids roots o).2 := by
  intro pol o
  constructor
  · exact (MaskedView.paired_eq cert shift (d.late roots o).ids).symm
  · rcases x with ⟨coins,bs,M,draw,m⟩
    let ids := (d.early roots o).ids
    let oracle := EarlyView.read p.base (GoldSample.bytes P 1) p.reserve (z bs) draw
    change EarlyView.branch p.base (GoldSample.bytes P 1) p.reserve
      (ask p.base (GoldSample.bytes P 1) p.reserve ids) oracle p.steps =
        (group g ids).map (goldPoint p.w)
    have count : p.steps = ids.length := steps.trans (d.early roots o).count.symm
    rw [count,depth,base]
    exact gold_points _ _ _ _ ((EarlyGeometry.fits p.w).mpr p.room)

end Draws

namespace Profile
open ProtectedPrefix GoldRequest LinkedComplete
variable (P : Record.Plan) (sel : Selection)

theorem sizes :
    (layout P).used sel = rows P ∧ ((layout P).late sel).reserve.length = spares P := by
  obtain ⟨enough,size⟩ := spares_spec P
  have length : (NativeProjection.roots sel (active P + spares P)).length =
      active P + spares P := (Coset.length ..).trans size
  simp only [ProtectedSelection.Layout.used,layout,schedule,List.length_take,List.length_drop,
    length]
  unfold rows spares at *
  omega

theorem rounds_eq : rounds (active P+2049) = height P+1 := by
  have pos : 2 ≤ rows P := Nat.le_max_left ..
  have lo : 1 ≤ (rows P).log2 := (Nat.le_log2 (by omega)).mpr pos
  unfold rounds NativeProjection.depth height
  unfold rows at lo ⊢
  omega

theorem cert (cap : rows P ≤ 2^15) :
    generator sel (active P+2049) ^ (2^(height P+1) : Nat) = -1 := by
  rw [← rounds_eq]
  exact PrimeField.checked_radix sel.passed (dimensions (active P+2049) cap).2.1

variable {P sel} {u : Field sel} {A : Type} {n : Nat}
    (a : ProtectedPrefix.Script P A n sel u)

theorem domain (cap : rows P ≤ 2^15) :
    a.c.p.late.domain = Coset.points (2^(height P+2))
      (generator sel (active P+2049)) ((layout P).shift sel) := by
  have size : NativeProjection.size (rows P) = rows P := by
    have first := (spares_spec P).1
    have eq : rows P = active P+spares P := by unfold rows spares at *; omega
    rw [eq]; exact (spares_spec P).2
  have count : ((layout P).late sel).n = rows P := by
    change NativeProjection.size ((layout P).used sel) = _
    rw [(sizes P sel).1,size]
  have same : generator sel (rows P) = generator sel (active P+2049) := by
    unfold generator rounds NativeProjection.depth
    rw [size]; rfl
  have half := (dimensions (active P+2049) cap).2.2.1
  rw [rounds_eq] at half
  rw [a.domain,(sizes P sel).1,count,same,CausalFri.extension,
    show 2^(height P+2) = 2*2^(height P+1) by rw [Nat.pow_succ'],
    Coset.opposite _ (cert P sel cap),half]
  rfl

theorem room : 2049 ≤ a.c.p.late.s.reserve.length := by
  rw [a.late,(sizes P sel).2]; exact (spares_spec P).1

theorem width : a.c.p.w = EarlyMasked.width (scalarBytes P) 2048 := by
  rw [Script.w,a.reserve]
  rfl

theorem depth : gold P = EarlyGeometry.depth a.c.p.w := by
  rw [width]
  unfold gold GoldProtocol.depth EarlyGeometry.depth EarlyMasked.width
  change _ = (max (max (scalarBytes P) 231 + 2048) 231).log2 + 1
  rw [Nat.max_eq_left (show 231 ≤ max (scalarBytes P) 231 + 2048 by omega)]
  rfl

variable (cap : rows P ≤ 2^15) (d : Draws sel (height P) (gold P))
    (weights : Roots → AdaptiveScaled.Head (Field sel) → {ws : List (Field sel) // ws.length = 25})

def policy := d.policy a.c.p weights (generator sel (active P+2049)) ((layout P).shift sel)
  (cert P sel cap) (domain a cap) (room a)

theorem samples (steps : a.c.p.steps = 512)
    (z : List LateMask.Coin → Script.Data F) (data : PaddingMask.Schedule.Data (Field sel))
    (roots : Roots) (x : a.c.p.Input) :
    let pol := policy a cap d weights
    let o := AdaptiveMerkle.emit a.c.p pol a.c.early (d.observer a.c.p) z data roots x
    ProtectedBatch.Samples a.c.p ((layout P).latePoint sel) (layout P).earlyPoint pol roots o
      (height P) (gold P) (d.ids roots o).1 (d.ids roots o).2 := by
  have hit := d.points a.c.p weights _ _ (cert P sel cap) (domain a cap) (room a)
    a.c.early z data roots a.base (depth a) steps x
  rw [width a] at hit
  exact hit
end Profile

end
#print axioms take
#print axioms gold_points
#print axioms Draws.points
#print axioms Profile.domain
#print axioms Profile.samples
end No.ProtectedDraws
