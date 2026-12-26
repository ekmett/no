import GoldWindows
import GoldPaddedTrace
import GoldPaddedInput
import FriEnvelope

/- The native padded composition uses the authenticated trace and the
   four auxiliary cells at each domain point. The same eight outside
   values determine the corrected three-coordinate Gold request. -/
namespace No.GoldPaddedMix
open ProtectedPrefix (Prefix height rows layout)
open ProtectedSetup (Limits Chosen script)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open GoldRequest (active spares)
open AdaptiveScaled (Head head)
open SaltedBatch.Schedule (Roots)
open OrdinaryPrivacy (RecordInput)
open GoldPadded (input data witness view)
open Goldilocks (F)

-- The verifier request reads just the outside point and the five
-- ordinary claims from the native transcript, plus the rotated triple.
def spec (P : Record.Plan) (sel : Selection) (u : Field sel) (claim : Head (Field sel)) :
    Option GoldMix.Spec :=
  GoldRequest.deriveScalar P (spares P) sel
    ⟨⟨none,0,[],[]⟩,claim.1,0,0,u,[],[],[],0,[]⟩ claim.2

-- All five trace columns share one denominator, as do all three
-- rotated columns. Each row reads the corresponding inverse tables.
private def sample {K : Type} [Lean.Grind.Field K] (a b d e q u : K)
    (claim : Head K) (weights : List K) (x : K) (row : Air.Row K)
    (aux : K × (PaddingMask.Column → K)) :=
  let ordinary := Extraction.slots.flatMap fun j =>
    let v := Extraction.column (fun _ => row) j x
    [v, a*v, (v-HonestFri.claims (fun _ => claim.1) u j)*d]
  let shifted := [PaddingMask.Column.x,.y,.z].flatMap fun j =>
    let v := aux.2 j
    [(v-claim.2 j)*e, a*v, b*v]
  let cols := Air.constraint row * q :: (ordinary ++ shifted)
  aux.1 + (cols.zip weights).foldl (fun c p => c + p.2*p.1) 0

private theorem sample_eq {K : Type} [Lean.Grind.Field K] [DecidableEq K]
    (s : ScaledView.Setup K) (T : K → Air.Row K) (R : PaddingMask.Column → K → K)
    (m x : K) :
    sample (x^s.s.n) (x^(2*s.s.n-s.s.reserve.length)) (x-s.u)⁻¹ (x-s.u/s.scale)⁻¹
      (x^s.s.n-1)⁻¹ s.u (T s.u,fun j => R j s.u) s.weights
      x (T x) (m,fun j => R j (s.scale*x)) =
    m + Batch.sum (fun _ => 0)
      (ScaledComplete.weighted s.s.n s.s.reserve.length s.u s.scale s.weights T R) x := by
  rw [← s.local_eq,ScaledView.Setup.localValue]
  rw [ScaledView.Setup.eval]
  simp only [sample,ScaledMix.columns,MaskedMix.columns,Extraction.components,Extraction.parts,
    Extraction.quotient,ScaledMix.tests,List.cons_append,List.map_cons,List.map_append,
    List.map_flatMap,List.map_nil,Lean.Grind.Field.div_eq_mul_inv]

-- Use the previously computed claim from weight selection.
def vectorAt (P : Record.Plan) (sel : Selection) (u : Field sel)
    (trace : GoldPaddedTrace.Trace sel) (claim : Head (Field sel))
    (weights : List (Field sel)) : Array (Field sel) :=
  let n := rows P
  let k := height P
  let h := spares P
  let shift := (layout P).shift sel
  let g := generator sel (active P+2049)
  let z := u / GoldRotatedLate.rotation sel (4*n) shift
  let N := 2^(k+2)
  let points := GoldWindows.geometric N g shift
  let powers := GoldWindows.geometric N (g^n) (shift^n)
  let high := GoldWindows.geometric N (g^(2*n-h)) (shift^(2*n-h))
  let ordinary := GoldWindows.batch N fun i => points[i]?.getD 0 - u
  let rotated := GoldWindows.batch N fun i => points[i]?.getD 0 - z
  let vanish := GoldWindows.batch N fun i => powers[i]?.getD 0 - 1
  Array.ofFn fun i : Fin N =>
    sample (powers[i.val]?.getD 0) (high[i.val]?.getD 0)
      (ordinary[i.val]?.getD 0) (rotated[i.val]?.getD 0) (vanish[i.val]?.getD 0)
      u claim weights (points[i.val]?.getD 0) (trace.trace i.val) (trace.aux i.val)

def vector (P : Record.Plan) (sel : Selection) (u : Field sel)
    (trace : GoldPaddedTrace.Trace sel) (weights : List (Field sel)) : Array (Field sel) :=
  vectorAt P sel u trace (trace.claim u) weights

variable {P : Record.Plan} {sel : Selection} {u : Field sel}
    (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (w : RecordInput P) (keys : List LateMask.Coin) (native : List (Field sel))
    (pads : List F) (valid : RetainedRecord.Valid P) (rs : Roots)

private theorem request :
    let o := view p lim ok w keys native pads valid rs
    spec P sel u (head o.1.1) = some (GoldMixActual.spec P sel u o) := by
  intro o
  let c := (ProtectedPrivacy.run p lim ok).c
  let x := input lim ok keys native pads
  let h := (c.policy rs).recovery (c.represents w.r w.checked)
    (ScalarView.secret sel keys) x.1 x.2.2.1
  refine (GoldRequest.deriveScalar_iff ..).mpr ⟨rfl,o.2.1,?_,rfl⟩
  exact h.2.trans (congrArg (Rows.claims (PrimeField.encoding sel.field).cast
    (MaskedSound.layout P) c.p.late.s.n c.p.late.s.active u) h.1.symm)

private theorem point (i : Nat) (hi : i < 2^(height P + 2)) :
    let x := input lim ok keys native pads
    let T := GoldLateActual.trace lim ok (data p lim ok w) x
    let U := GoldLateActual.auxiliary lim ok x
    let o := view p lim ok w keys native pads valid rs
    let a := head o.1.1
    let ws := (ProtectedWeights.weights p P sel u rs a).val
    let shift := (layout P).shift sel
    let scale := GoldRotatedLate.rotation sel (4*rows P) shift
    let y := shift * generator sel (active P+2049)^i
    sample (y^rows P) (y^(2*rows P-spares P)) (y-u)⁻¹ (y-u/scale)⁻¹
      (y^rows P-1)⁻¹ u a ws y (T y)
      (GoldRotatedLate.aux x.2.2.1.val U y) = o.1.2.1 y := by
  intro x T U o a ws shift scale y
  let c := (ProtectedPrivacy.run p lim ok).c
  let s := c.p.late
  let t := (c.policy rs).batch a
  let R := s.aux x.1
  have at_u : a.2 = fun j => R j u :=
    congrArg SplitReserve.View.atOutside
      (s.observations (data p lim ok w) (ScalarView.secret sel keys) x.1)
  have mixed : o.1.2.1 = MaskedView.mix s.domain x.2.2.1.val
      (ScaledComplete.weighted s.s.n s.s.reserve.length u s.scale ws T R) := rfl
  have onGrid : y ∈ s.domain := by
    rw [show s.domain = _ from
      ProtectedDraws.Profile.domain (ProtectedPrivacy.run p lim ok) lim.native]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have count : s.s.n = rows P := ProtectedSetup.count P sel
  have reserve : s.s.reserve.length = spares P := (ProtectedDraws.Profile.sizes P sel).2
  have rot : scale = s.scale := ProtectedSetup.rotation P sel shift
  rw [mixed,MaskedView.mix,if_pos onGrid,MaskedMix.sum_eq,← count,← reserve,rot]
  change sample _ _ _ _ _ _ (a.1,a.2) ws y _ _ = _
  rw [at_u]
  exact sample_eq t T R (x.2.2.1.val y) y

theorem spec_eq (_hk : keys.length = 3) (hn : native.length = 2*rows P + 3*spares P) :
    let o := view p lim ok w keys native pads valid rs
    let a := GoldPaddedTrace.build P w.r.words sel keys native
    spec P sel u (a.claim u) = some (GoldMixActual.spec P sel u o) := by
  dsimp only
  rw [GoldPaddedTrace.claim_eq p lim ok w keys native pads hn
    valid rs]
  exact request p lim ok w keys native pads valid rs

theorem vector_eq (_hk : keys.length = 3) (hn : native.length = 2*rows P + 3*spares P) :
    let o := view p lim ok w keys native pads valid rs
    let a := GoldPaddedTrace.build P w.r.words sel keys native
    let ws := (ProtectedWeights.weights p P sel u rs (head o.1.1)).val
    vector P sel u a ws = (FriEnvelope.input P sel o).late := by
  simp only [vector,vectorAt,FriEnvelope.input,FriVector.tabulate]
  congr 1
  funext i
  obtain ⟨tr,aux⟩ := GoldPaddedTrace.lookup p lim ok w keys native pads hn i.val i.isLt
  rw [tr,aux,GoldPaddedTrace.claim_eq p lim ok w keys native pads hn
    valid rs]
  have powers (g s : Field sel) (j : Nat) : s^j * (g^j)^i.val = (s*g^i.val)^j := by
    rw [Coset.product_power,Coset.power_power,Coset.power_power,Nat.mul_comm]
  simp only [GoldWindows.batch_eq _ _ i.isLt,GoldWindows.geometric_eq _ _ _ i.isLt,powers]
  exact point p lim ok w keys native pads valid rs i.val i.isLt

#print axioms spec_eq
#print axioms vector_eq
end No.GoldPaddedMix
