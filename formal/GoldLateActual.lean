import GoldLateAccept
import ProtectedPrivacy

/- The same 25 sampled weights drive the adaptive policy, the late
   FRI composition and the native verifier. This specializes the
   arithmetic check to the commitments' actual field rows. -/
namespace No.GoldLateActual
open Encoding ProtectedPrefix GoldRequest
open ProtectedSetup (Limits Chosen script)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open SaltedBatch.Schedule (Roots)
open PaddingMask (Column Schedule)
open ScalarView.Script (Late)
open GoldLateAccept (Tables Mixed scale seed)
open GoldEnvelope (Native native extend)
open GoldRotatedLate (message extraWeights coefficients)
noncomputable section

variable {p : Prefix} {P : Record.Plan} {sel : Selection} {u : Field sel}
  {roots : Roots} {v : Late sel} {n : Native sel} {base : Bytes}

theorem actual_weights {ws : ProtectedWeights.Native sel}
    (bind : seed p P roots = some base)
    (hit : native p P sel u roots v = some n)
    (sample : ProtectedWeights.native p P sel u roots (AdaptiveScaled.head v.1) = some ws) :
    ∃ c w, GoldLate.quotientWeight p.hash p.fuel n.transcript = some c ∧
      extraWeights p.hash p.fuel sel.field (GoldRotatedLate.message base u (GoldLateAccept.scale P sel)
        v.1.outside v.1.atOutside) = some w ∧
      ws.val = c :: (n.transcript.weights ++ coefficients w) := by
  obtain ⟨digest,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨weights,mix,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  obtain ⟨b,binding,sample⟩ := Option.bind_eq_some_iff.mp sample
  have : b = base := Option.some.inj (binding.symm.trans bind)
  subst b
  obtain ⟨d,table,sample⟩ := Option.bind_eq_some_iff.mp sample
  have : d = digest := Option.some.inj (table.symm.trans read)
  subst d
  obtain ⟨xs,eq,sample⟩ := Option.bind_eq_some_iff.mp sample
  have : xs = weights := Option.some.inj (eq.symm.trans mix)
  subst xs
  obtain ⟨w,more,sample⟩ := Option.bind_eq_some_iff.mp sample
  obtain ⟨c,first,sample⟩ := Option.bind_eq_some_iff.mp sample
  dsimp only at sample
  split at sample
  · cases sample; exact ⟨c,w,first,more,rfl⟩
  · contradiction

theorem native_shape (hit : native p P sel u roots v = some n) (cap : rows P ≤ 2^15) :
    n.transcript.g = generator sel (active P+2049) ∧
    n.transcript.shift = (layout P).shift sel ∧ n.transcript.header.size/4 = rows P ∧
    n.transcript.claim = v.1.outside ∧ n.transcript.outside = u := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  change 4 * 2^height P / 4 = rows P
  rw [Nat.mul_div_cancel_left _ (by decide), GoldLateAccept.rows_eq cap]

variable (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (z : List LateMask.Coin → ScalarView.Script.Data Goldilocks.F)
    (data : Schedule.Data (Field sel)) (roots : Roots) (x : (script lim ok).Input)

def observation :=
  let c := (ProtectedPrivacy.run p lim ok).c
  AdaptiveMerkle.emit c.p c.policy c.early c.ask z data roots x

def trace := (script lim ok).late.X data (ScalarView.secret sel x.2.1) x.1

def auxiliary (j : Column) (y : Field sel) :=
  let a := (script lim ok).late
  a.aux x.1 j (a.scale*y)

theorem committed (n : Native sel)
    (hit : native p P sel u roots (observation p lim ok z data roots x).1 = some n)
    (i : Nat) :
    let c := (ProtectedPrivacy.run p lim ok).c
    let row := c.p.committed z data c.codec x
    let y := n.transcript.shift * n.transcript.g^i
    row (⟨1,0⟩,i) = GoldRotatedLate.rowBytes (trace lim ok data x y) ∧
    row (⟨1,1⟩,i) = GoldRotatedLate.auxBytes (GoldRotatedLate.aux x.2.2.1.val
      (auxiliary lim ok x) y) := by
  obtain ⟨root,shift,_⟩ := native_shape hit lim.native
  rw [root,shift]
  rcases x with ⟨d,bs,M,draw,m⟩
  exact ⟨rfl,rfl⟩

theorem mixed_actual {c : Field sel} {w : GoldRotatedLate.Weights sel.field}
    (hit : native p P sel u roots (observation p lim ok z data roots x).1 = some n)
    (weights : let v := (observation p lim ok z data roots x).1
      (ProtectedWeights.weights p P sel u roots (AdaptiveScaled.head v.1)).val =
        c :: (n.transcript.weights ++ coefficients w)) :
    let v := (observation p lim ok z data roots x).1
    Mixed n.transcript (height P+1) (spares P) (GoldLateAccept.scale P sel) c v.1.atOutside
      w v.2.1 (trace lim ok data x) x.2.2.1.val (auxiliary lim ok x) := by
  let v := (observation p lim ok z data roots x).1
  let a := (script lim ok).late
  let ws := (ProtectedWeights.weights p P sel u roots (AdaptiveScaled.head v.1)).val
  let k := ScalarView.secret sel x.2.1
  let T := trace lim ok data x
  let R := a.aux x.1
  obtain ⟨root,shift,size,claim,point⟩ := native_shape hit lim.native
  have xt : v.1.outside = T u := rfl
  have rt : v.1.atOutside = fun j => R j u :=
    congrArg SplitReserve.View.atOutside (a.observations data k x.1)
  have columns : n.transcript.claimAt = HonestFri.claims T u := by
    funext j
    unfold NativeFri.Transcript.claimAt
    rw [claim,xt]
    cases j <;> rfl
  have out : v.2.1 = MaskedView.mix a.domain x.2.2.1.val
      (ScaledComplete.weighted a.s.n a.s.reserve.length u a.scale ws T R) := by
    rcases x with ⟨d,bs,M,draw,m⟩
    rfl
  have count : a.s.n = rows P := ProtectedSetup.count P sel
  have reserve : a.s.reserve.length = spares P := (ProtectedDraws.Profile.sizes P sel).2
  have rot : GoldLateAccept.scale P sel = a.scale := ProtectedSetup.rotation P sel _
  have domain : a.domain = Coset.points (2^(height P+2))
      (generator sel (active P+2049)) ((layout P).shift sel) :=
    ProtectedDraws.Profile.domain (ProtectedPrivacy.run p lim ok) lim.native
  intro t
  change Mixed n.transcript _ _ _ _ v.1.atOutside _ v.2.1 _ _ _
  intro i hi
  have member : n.transcript.shift * n.transcript.g^i ∈ a.domain := by
    rw [domain,root,shift]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (Merkle.Batch.paired_range _ _ _ hi),rfl⟩
  change ws = c :: _ at weights
  rw [out,MaskedView.mix,if_pos member,ScaledComplete.weighted,size,← count,← reserve,
    point,rot,columns,weights,rt]
  rfl

/-- No additional mixed-vector hypothesis is required for an honest
    observation. Both the weight stream and the values at sampled rows
    come from the same public script. -/
theorem verify {ctx tail : Bytes}
    (width : NativeMerkle.Proper p.hash) (nonce : p.nonce.length = 32)
    (count : active P ≤ 16384) (initial : n.packet.initial.length = 32)
    (length : (extend sel n tail).proof.length ≤ 3*2^20)
    (selected : field p P ((roots[0]?).getD 0) = some sel)
    (point : outside p P sel ((roots[0]?).getD 0) ((roots[1]?).getD 0) ((roots[2]?).getD 0) = some u)
    (hit : native p P sel u roots (observation p lim ok z data roots x).1 = some n)
    (context : GoldEnvelope.commitment p P sel u roots (observation p lim ok z data roots x).1 = some ctx)
    (sample : let a := AdaptiveScaled.head (observation p lim ok z data roots x).1.1
      ProtectedWeights.native p P sel u roots a = some (ProtectedWeights.weights p P sel u roots a))
    (tables : Tables p.hash p.nonce n.packet n.transcript (height P+1) tail
      (trace lim ok data x) x.2.2.1.val (auxiliary lim ok x)) :
    GoldRotatedLate.verify p.hash p.fuel (raw p) (compiled p P) (ProtectedDraws.start p P roots)
      p.nonce (active P) (spares P) (scalarBytes P) (2^gold P) (extend sel n tail) P =
      some ⟨⟨sel,n.transcript,ctx⟩,(observation p lim ok z data roots x).1.1.atOutside⟩ := by
  obtain ⟨b,bind,draw⟩ := Option.bind_eq_some_iff.mp point
  have seedEq : seed p P roots = some b := bind
  obtain ⟨_,_,weight,extra,ws⟩ := actual_weights seedEq hit sample
  exact GoldLateAccept.verify width nonce count lim.native lim.early initial length selected
    seedEq draw hit context extra weight tables (mixed_actual p lim ok z data roots x hit ws)

variable {r : Rows.Witness (MaskedSound.layout P)}

theorem fitted (good : (script lim ok).Represents r data) :
    Composition.Fits
      (CausalFri.extension (2^height P) (generator sel (active P+2049)) ((layout P).shift sel))
      (2^(height P+1)-1) (observation p lim ok z data roots x).1.2.1 := by
  let s := (script lim ok).late
  let k := ScalarView.secret sel x.2.1
  let q := (ProtectedPrivacy.run p lim ok).c.policy roots
  let b := q.batch (AdaptiveScaled.head (s.observed data k x.1))
  have low := b.low (r:=r) (cast:=(PrimeField.encoding sel.field).cast) (data:=data) good k x.1
  have fit := x.2.2.1.property.1.add low
  have dom : s.domain = CausalFri.extension (2^height P) (generator sel (active P+2049))
      ((layout P).shift sel) := by
    have cert := ProtectedDraws.Profile.cert P sel lim.native
    rw [Nat.pow_succ'] at cert
    change (ProtectedPrivacy.run p lim ok).c.p.late.domain = _
    rw [ProtectedDraws.Profile.domain _ lim.native,CausalFri.extension,Nat.pow_succ',Nat.pow_succ',
      Coset.opposite _ cert]
  have n : s.s.n = 2^height P :=
    (ProtectedSetup.count P sel).trans (GoldLateAccept.rows_eq lim.native).symm
  rw [← dom,Nat.pow_succ',← n]
  obtain ⟨v,degree,eq⟩ := fit
  refine ⟨v,degree,?_⟩
  intro y hy
  change v y = MaskedView.mix s.domain x.2.2.1.val (b.weighted data k x.1) y
  rw [eq _ hy,MaskedView.mix,if_pos hy,MaskedMix.sum_eq x.2.2.1.val]

-- Successful sampling of the 25 coefficients cannot leave a genuine
-- mixed vector without a tape except at a native challenge failure.
theorem native_or_refusal (good : (script lim ok).Represents r data)
    (width : ∀ msg, (p.hash.b3 msg (512*4)).length = 512*4)
    (sample : let a := AdaptiveScaled.head (observation p lim ok z data roots x).1.1
      ProtectedWeights.native p P sel u roots a = some (ProtectedWeights.weights p P sel u roots a)) :
    (∃ n, native p P sel u roots (observation p lim ok z data roots x).1 = some n) ∨
    ∃ msg e, NativeFri.challenge p.hash p.fuel sel.field msg = .error e := by
  obtain ⟨_,_,sample⟩ := Option.bind_eq_some_iff.mp sample
  obtain ⟨digest,digestOk,sample⟩ := Option.bind_eq_some_iff.mp sample
  obtain ⟨weights,mix,_⟩ := Option.bind_eq_some_iff.mp sample
  let v := (observation p lim ok z data roots x).1
  let a := AdaptiveScaled.head v.1
  have ran := GoldLateHonest.complete (sel:=sel) (fuel:=p.fuel) (pin:=ProtectedDraws.start p P roots)
    (table:=digest) (claim:=a.1) (fitted p lim ok z data roots x good) width
  rcases ran with ⟨tape,hit⟩ | err
  · have sampled : ProtectedDraws.nativeDraw p P sel u roots a v.2.1 = some tape := by
      unfold ProtectedDraws.nativeDraw
      rw [digestOk]
      exact hit
    left
    unfold native
    dsimp only [a,v] at sampled
    simp only [digestOk,sampled,mix,Option.bind_eq_bind,Option.bind_some]
    exact ⟨_,rfl⟩
  · exact .inr err

#print axioms actual_weights
#print axioms native_shape
#print axioms committed
#print axioms mixed_actual
#print axioms verify
#print axioms fitted
#print axioms native_or_refusal
end
end No.GoldLateActual
