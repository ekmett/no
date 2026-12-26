import GoldPaddedPrior
import GoldPaddedInput
import GoldPlainHelpers
import SimulationMasks

/- Use the same biased carries as the plain writer, then fill the
   inactive rows and add the cubic mask from the accepted Gold tape. -/
namespace No.GoldPaddedHelpers
open Encoding (Bytes)
open GoldCubic (E)
open Goldilocks (F encoding)
open GoldMix (Spec)
open GoldMixHonest (Trace)
open EarlyGeometry (depth)
open NativeProjection (Selection)
open LinkedComplete (Field)
open OrdinaryPrivacy (RecordInput)
open ProtectedPrefix (Prefix)
open ProtectedSetup (Limits Chosen script)
open GoldPadded (witness)

variable {P : Record.Plan} {sel : Selection} {u : Field sel}
    (p : Prefix) (lim : Limits P) (ok : Chosen P sel u) (w : RecordInput P)
    (valid : RetainedRecord.Valid P) {keys : List LateMask.Coin}

include valid in
private theorem answers (len : keys.length = 3) :
    let a := script lim ok
    GoldPlainCarry.Answers (GoldView.body w.r keys) (a.plan (a.reply w.r keys)).s := by
  intro a
  let k := a.late.layout
  have hit := ScalarView.answers (sel:=sel) w.r valid a.late.s a.late.b a.late.u
    k.valid k.hit k.away keys len
  have short : sel.field.q < 2^254 := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  refine ⟨hit.1,by rw [hit.1]; exact a.limit,
    Nat.lt_trans (by decide) sel.field.prime.1,short,fun _ _ _ => DigitRequests.coeff_lt _ _ _,?_⟩
  intro j
  let cs := ScalarSound.weights P sel a.late.s a.late.b a.late.u j
  have size : cs.length = (GoldView.body w.r keys).length := by
    rw [hit.1]; exact ScalarOpening.length _ _ _ _ _ _ j
  exact (DigitRequests.linear sel.field _ cs size).trans
    (congrArg (PrimeField.val sel.field) (hit.2 j))

theorem honest (len : keys.length = 3) :
    (script lim ok).Honest w.r keys (witness p lim ok w valid keys) := by
  let a := script lim ok
  let s := (a.plan (a.reply w.r keys)).s
  have good := answers lim ok w valid len
  intro draw
  refine ⟨?_,good.padded 2048 (EarlyView.pad s.bytes 2048 draw)
    ((EarlyGeometry.fits _).mpr a.room)⟩
  intro j
  apply congrArg (FFT.polynomial _ _)
  funext i
  simp only [witness,GoldPlainCarry.rows,GoldPlainCarry.input,EarlyMasked.fill,EarlyMasked.count,
    EarlyRows.table,good.len]
  split <;> rfl


open GoldPaddedPrior (width depth_eq payload)
open ProtectedPrefix (gold)
open GoldMerkle (point)

-- Cells are consumed in three successive row-major regions. The
-- cubic coefficients start immediately after the accumulator pads.
private def free (b n : Nat) :=
  8*(n-b) + 3*(n-231) + 24*(n-max b 231)

@[macro_inline] private def pad (b : Nat) (pads : List F) : GoldPlainHelpers.Pad :=
  let n := 2^depth (EarlyMasked.width b 2048)
  let k := 8*(n-b)
  let l := 3*(n-231)
  let a := pads.toArray
  fun i c =>
    if i < n ∧ EarlyMasked.count b c ≤ i then
      let j := match c with
        | .bit t => 8*(i-b)+t.val
        | .late u => k + 3*(i-231) + GoldMix.axis u
        | .acc u t => k + l + 24*(i-max b 231) + 8*GoldMix.axis u + t.val
      a[j]?.getD 0
    else 0

@[macro_inline] def make (b : Bytes) (s : Spec) (pads : List F) : Nat → GoldTables.Last :=
  let fill := pad s.bytes pads
  GoldPlainHelpers.makeAt 2048 fill b s

private def coefficients (P : Record.Plan) (pads : List F) :=
  let n := 2^depth (width P)
  let start := free (GoldRequest.scalarBytes P) n
  let xs := pads.toArray
  List.ofFn fun i : Fin (2*n) =>
    let j := start + 3*i.val
    (⟨xs[j]?.getD 0,xs[j+1]?.getD 0,xs[j+2]?.getD 0⟩ : E)

@[macro_inline] def mask (P : Record.Plan) (pads : List F) : Nat → E :=
  let table := SimulationMasks.cubic (depth (width P)) (coefficients P pads)
  fun i => table[i]?.getD 0

def mixed (s : Spec) (ws : List E) (bits : Nat → GoldTables.First)
    (helpers : Nat → GoldTables.Last) (mask : Nat → E) :=
  GoldPlainHelpers.mixedAt 2048 mask s ws bits helpers

private theorem pad_eq (pads : List F) :
    pad (GoldRequest.scalarBytes P) pads =
      EarlyView.pad (GoldSample.bytes P 1) 2048 (ProtectedTape.read (script lim ok) pads).1 := by
  funext i c
  let b := GoldRequest.scalarBytes P
  change pad b pads i c = EarlyView.pad b 2048 (ProtectedTape.read (script lim ok) pads).1 i c
  simp only [pad,EarlyView.pad,List.getElem?_toArray]
  split
  · next ok =>
    rw [dif_pos ok.1,dif_pos ok.2]
    cases c with
    | bit => rfl
    | late a | acc a => cases a <;> rfl
  · split
    · split
      · rename_i both x y; exact (both ⟨x,y⟩).elim
      · rfl
    · rfl

private theorem coefficients_eq (pads : List F) :
    coefficients P pads = (ProtectedTape.coefficients (script lim ok) pads).val := by
  exact congrArg (fun z => z.2.val) (ProtectedTape.inputs_eq (script lim ok) pads)

include lim in
private theorem fit : depth (width P) ≤ 30 := by
  rw [depth_eq]; exact Nat.le_trans (GoldEnvelope.depth_bounds lim).2 (by decide)

private theorem sampled {n : Nat} {xs : List E} (dom : Extraction.Domain n xs)
    (cs : MaskSampler.Coeff E n) {x : E} (hx : x ∈ xs) :
    MaskSampler.eval cs.val x = (MaskSampler.sample dom cs).val x := (if_pos hx).symm

private theorem mask_eq (pads : List F) (i : Nat) (live : i < 2^(depth (width P)+2)) :
    mask P pads i =
      GoldMixHonest.mask (width P) (ProtectedTape.read (script lim ok) pads).2.val i := by
  have present : point (width P) i ∈
      (EarlyRows.points encoding (width P)).map GoldCubic.embed := by
    rw [← GoldEnvelope.gold_domain _ (fit lim),GoldFriBuild.domain,Nat.log2_two_pow,
      GoldFri.generator_eq]
    apply List.mem_map.mpr
    exact ⟨i,List.mem_range.mpr (by rw [Nat.pow_succ',Nat.pow_succ'] at live; omega),rfl⟩
  rw [mask]
  dsimp only
  rw [coefficients_eq lim ok,SimulationMasks.cubic_eq (fit lim)
    (ProtectedTape.coefficients (script lim ok) pads) i live,GoldFri.generator_eq]
  exact sampled (ProtectedRandom.domain (script lim ok))
    (ProtectedTape.coefficients (script lim ok) pads) present

private noncomputable def trace (keys : List LateMask.Coin) (pads : List F) : Trace :=
  EarlyView.read encoding (GoldSample.bytes P 1) 2048 (witness p lim ok w valid keys)
    (ProtectedTape.read (script lim ok) pads).1

open GoldPadded (view committed)
open SaltedBatch.Schedule (Roots)
open GoldMixActual (spec)
open SaltedMerkle (Tree)

private theorem make_eq (keys : List LateMask.Coin) (native : List (Field sel))
    (pads : List F) (rs : Roots) (i : Nat) (live : i < 2^(depth (width P)+2)) :
    make (payload P w.r.words keys) (spec P sel u (view p lim ok w keys native pads valid rs)) pads i =
      GoldMixHonest.helpers (width P) (trace p lim ok w valid keys pads) i := by
  rw [GoldPadded.spec_eq]
  let a := script lim ok
  let s := (a.plan (a.reply w.r keys)).s
  unfold make
  change GoldPlainHelpers.makeAt 2048 (pad (GoldRequest.scalarBytes P) pads)
    (GoldView.body w.r keys) s i = _
  rw [pad_eq lim ok]
  exact GoldPlainHelpers.makeAt_eq 2048 _ _ s (fit lim) i live

theorem helper_row (keys : List LateMask.Coin) (native : List (Field sel))
    (pads : List F) (valid : RetainedRecord.Valid P) (rs : Roots) (i : Nat) (live : i < 2^(gold P+2)) :
    let o := view p lim ok w keys native pads valid rs
    GoldMerkle.late.emit (make (payload P w.r.words keys) (spec P sel u o) pads i) =
      committed p lim ok w keys native pads valid (Tree.helper.tag,i) := by
  rw [← depth_eq] at live
  intro o
  unfold o
  rw [make_eq p lim ok w valid keys native pads rs i live]
  rfl

theorem mask_row (keys : List LateMask.Coin) (native : List (Field sel))
    (pads : List F) (valid : RetainedRecord.Valid P) (i : Nat) (live : i < 2^(gold P+2)) :
    GoldMerkle.cubic.emit (mask P pads i) =
      committed p lim ok w keys native pads valid (Tree.mask.tag,i) := by
  rw [← depth_eq] at live
  rw [mask_eq lim ok pads i live,GoldMixHonest.mask,← ProtectedBatch.embedded]
  rfl

theorem mixed_eq (len : keys.length = 3) {first : List F}
    (size : first.length = ProtectedBytes.firstCount P) (native : List (Field sel))
    (tail : List F) (valid : RetainedRecord.Valid P) (rs : Roots) :
    let pads := first ++ tail
    let o := view p lim ok w keys native pads valid rs
    let s := spec P sel u o
    let b := payload P w.r.words keys
    let ws := ProtectedWeights.early p P sel u rs o.1
    mixed s ws (GoldPaddedPrior.bits P b first) (make b s pads) (mask P pads) =
      (FriEnvelope.input P sel o).early := by
  intro pads o s b ws
  let t := trace p lim ok w valid keys pads
  let M := (ProtectedTape.read (script lim ok) pads).2.val
  have room : GoldMix.width 2048 s < 2^18 := by
    change max (GoldRequest.scalarBytes P) 231 + 2048 < 2^18
    have := lim.early
    omega
  have bits (i : Nat) (hi : i < 2^(depth (GoldMix.width 2048 s)+2)) :
      GoldPaddedPrior.bits P b first i = GoldMixHonest.bits (GoldMix.width 2048 s) t i := by
    change i < 2^(depth (width P)+2) at hi
    rw [depth_eq] at hi
    unfold b
    rw [GoldPaddedPrior.bits_read p lim ok w len size tail i hi]
    funext j
    exact (congrFun ((honest p lim ok w valid len
      (ProtectedTape.read (script lim ok) pads).1).1 j) _).symm
  have eq := GoldPlainHelpers.mixedAt_eq 2048 (M:=M) ws room bits
    (make_eq p lim ok w valid keys native pads rs) (mask_eq lim ok pads)
  refine eq.trans ?_
  have dep : depth (GoldMix.width 2048 s) = gold P := depth_eq P
  rw [dep]
  have release : o.2.2.2.1 = GoldMixHonest.vectorAt 2048 s ws t M :=
    GoldMixActual.release p lim ok (witness p lim ok w valid) (GoldPadded.data p lim ok w) rs
      (GoldPadded.input lim ok keys native pads)
  exact congrArg (FriVector.earlyTable (2^gold P)) release.symm

#print axioms honest
#print axioms helper_row
#print axioms mask_row
#print axioms mixed_eq
end No.GoldPaddedHelpers
