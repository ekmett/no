import GoldMixActual
import GoldAvailable
import GoldLateActual
import GoldEnvelope
import GoldVerifier

/- Route the two independently checked stage outputs through the existing
   padded reader. The carrier is the exact frame emitted by the observer. -/
namespace No.GoldEnvelope
open ProtectedPrefix Encoding
open ScalarView.Script (Observation)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open SaltedBatch.Schedule (Roots)
open Goldilocks (F)
open GoldCubic (E)
open ProtectedWire.Shape (Parts)
noncomputable section

variable {p : Prefix} {P : Record.Plan} {sel : Selection} {u : Field sel}
  {rs : Roots} {o : Observation sel F E} {parts : Parts} {n : Native sel}
  {c : Bytes} {out : GoldFriBuild.Output} {proof : Bytes}

structure Public (p : Prefix) (P : Record.Plan) : Prop where
  parsed : TextRecord.decodePlan p.source = some P
  supported : Compare.supported P = true
  zero : GoldRequest.zeroCap P = true
  limits : ProtectedSetup.Limits P

private def result (p : Prefix) (P : Record.Plan) (rs : Roots) (o : Observation sel F E)
    (parts : Parts) (n : Native sel) (c : Bytes) (out : GoldFriBuild.Output) : GoldProtocol.Result :=
  let f := assemble p P sel rs parts n out
  ⟨P,2^gold P,ProtectedDraws.start p P rs,p.nonce,
    ⟨⟨sel,n.transcript,c⟩,some o.1.1.atOutside⟩,f.early,f.helper,f.mask,f.opening⟩

private theorem roots :
    GoldVerifier.roots (result p P rs o parts n c out) = some (keys p rs) := by
  let read := fun b : Bytes =>
    if fit : b.length = 32 then some (⟨b,fit⟩ : MerklePrefix.Pin) else none
  have one (w : SaltedBatch.Word) : read (word w) = some (NativeMerkle.pin (word w)) := by
    simp [read,word,little_length,NativeMerkle.pin]
  change (do
    let first ← read (word (rs[0]?.getD 0))
    let last ← read (word (rs[3]?.getD 0))
    let mask ← some <$> read (word (rs[4]?.getD 0))
    pure (GoldTables.Roots.mk first last mask (some p.nonce))) = _
  rw [one,one,one]
  rfl

theorem requestSize {spec : GoldMix.Spec}
    (req : GoldRequest.deriveScalar P (GoldRequest.spares P) sel n.transcript
      o.1.1.atOutside = some spec) :
    spec.bytes = GoldRequest.scalarBytes P ∧
    EarlyGeometry.depth (GoldMix.width 2048 spec) = gold P := by
  obtain ⟨_,_,_,rfl⟩ := (GoldRequest.deriveScalar_iff ..).mp req
  refine ⟨rfl,?_⟩
  change (max (max (GoldRequest.scalarBytes P) 231 + 2048) 231).log2 + 1 = _
  rw [Nat.max_eq_left (by omega)]
  rfl

-- Join at the unique result of the public late reader. In particular the
-- selected field and the extra three claims do not come from side inputs.
theorem accepted {spec : GoldMix.Spec} {pkt : GoldTables.Packet}
    (pub : Public p P)
    (frame : GoldProtocol.parse .padded (raw p) proof =
      some (assemble p P sel rs parts n out))
    (late : GoldRotatedLate.verify p.hash p.fuel (raw p) (compiled p P)
      (ProtectedDraws.start p P rs) p.nonce (GoldRequest.active P) (GoldRequest.spares P)
      (GoldRequest.scalarBytes P) (2^gold P) (extend sel n parts.native) P =
      some ⟨⟨sel,n.transcript,c⟩,o.1.1.atOutside⟩)
    (req : GoldRequest.deriveScalar P (GoldRequest.spares P) sel n.transcript
      o.1.1.atOutside = some spec)
    (early : GoldMix.readChecked p.hash.b3 2048 spec c (keys p rs)
      (GoldFriRead.stream p.hash.b3 (2^gold P) out ++ parts.gold) = some pkt) :
    GoldVerifier.verify p.hash p.fuel .padded p.source proof = true := by
  let f := assemble p P sel rs parts n out
  let r := result p P rs o parts n c out
  have bound : GoldRequest.active P + GoldRequest.spares P ≤ 32768 := by
    rw [ProtectedSetup.size_eq]
    exact pub.limits.native
  have route : GoldProtocol.route p.hash p.fuel .padded P (raw p) (compiled p P)
      (ProtectedDraws.start p P rs) p.nonce f.late = some r.reply := by
    unfold GoldProtocol.route
    simp only [guard,if_pos bound,Option.bind_eq_bind]
    refine Option.bind_eq_some_iff.mpr ⟨(),rfl,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,late,rfl⟩
  refine GoldVerifier.verify_iff.mpr ⟨r,keys p rs,spec,pkt,?_,roots,req,?_,early⟩
  · unfold GoldProtocol.readChecked
    refine Option.bind_eq_some_iff.mpr ⟨_,pub.parsed,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_,frame,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),by simp [guard,pub.supported,pub.zero],?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(),if_pos pub.limits.early,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,route,rfl⟩
  · obtain ⟨len,size⟩ := requestSize req
    change (spec.bytes == GoldRequest.scalarBytes P &&
      2^gold P == (2^EarlyGeometry.depth (GoldMix.width 2048 spec) : Nat)) = true
    simp [len,size]

open ProtectedSetup (Limits Chosen script)
open ProtectedPrivacy (run)
open GoldLateActual (observation)

private theorem mixed {K : Type} [Lean.Grind.Field K] [DecidableEq K] {d : Nat}
    {xs : List K} {ws : List (Batch.Col K × K)} (m : MaskedView.Space d xs)
    (low : Composition.Fits xs (2*d-1) (Batch.sum (fun _ => 0) ws)) :
    Composition.Fits xs (2*d-1) (MaskedView.mix xs m.val ws) := by
  obtain ⟨q,deg,eq⟩ := m.property.1.add low
  refine ⟨q,deg,fun x h => ?_⟩
  rw [eq x h,MaskedView.mix,if_pos h,MaskedMix.sum_eq m.val]

theorem gold_domain (w : Nat) (fit : EarlyGeometry.depth w ≤ 30) :
    GoldFriBuild.domain (2^EarlyGeometry.depth w) =
      (EarlyRows.points Goldilocks.encoding w).map GoldCubic.embed := by
  have half := EarlyGeometry.half Goldilocks.encoding w fit
  rw [GoldFriBuild.domain,Nat.log2_two_pow,GoldFri.generator_eq,
    EarlyRows.points,EarlyGeometry.pairs,← Coset.opposite _ half]
  rw [show 4*2^EarlyGeometry.depth w = 2*(2*2^EarlyGeometry.depth w) by omega]
  unfold Coset.points
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact (ProtectedBatch.embedded w i).symm

variable (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
  (z : List LateMask.Coin → ScalarView.Script.Data F)
  (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots) (x : (script lim ok).Input)

private theorem degree (a : ScalarView.Script P sel F E)
    (policy : Roots → AdaptiveScaled.Policy a.late)
    (early : Roots → ScalarView.Script.Late sel → List E)
    (ask : Roots → a.Ask) (x : a.Input)
    {r : Rows.Witness (MaskedSound.layout P)}
    (honest : a.Represents r data)
    (good : a.Honest r x.2.1 (z x.2.1)) :
    let o := AdaptiveMerkle.emit a policy early ask z data rs x
    Composition.Fits a.late.domain (2*a.late.s.n-1) o.1.2.1 ∧
    Composition.Fits ((EarlyRows.points a.base a.w).map a.inclusion.up)
      (2*2^EarlyGeometry.depth a.w-1) o.2.2.2.1 ∧
    a.late.reduced o.1.1 = Rows.claims (PrimeField.encoding sel.field).cast
      (MaskedSound.layout P) a.late.s.n a.late.s.active a.late.u o.2.1 := by
  rcases x with ⟨d,bs,M,draw,m⟩
  let k := ScalarView.secret sel bs
  let q := policy rs
  let v := q.actual data k d M
  let t := q.batch (AdaptiveScaled.head (a.late.observed data k d))
  have claim := q.recovery honest k d M
  have eq : a.recover v = a.reply r bs := claim.1
  refine ⟨mixed M (t.low honest k d),?_,?_⟩
  · let plan := a.early (AdaptiveMerkle.choices a policy early) rs v
    have valid : EarlyAgreement.Valid plan.n (EarlyGeometry.g plan.e plan.w) plan.R
        (fun i x => EarlyView.read plan.e plan.s.bytes plan.r (z bs) draw x i) := by
      unfold plan ScalarView.Script.early
      rw [eq]
      exact (good draw).2
    exact mixed m (plan.low a.room (z bs) draw valid)
  · change a.late.reduced v.1 =
      Rows.claims (PrimeField.encoding sel.field).cast (MaskedSound.layout P)
        a.late.s.n a.late.s.active a.late.u (a.recover v)
    rw [eq]
    exact claim.2

theorem fits {r : Rows.Witness (MaskedSound.layout P)}
    (honest : (script lim ok).Represents r data)
    (good : (script lim ok).Honest r x.2.1 (z x.2.1)) :
    Fits P sel u (observation p lim ok z data rs x) := by
  let a := run p lim ok
  have h := degree z data rs a.c.p a.c.policy a.c.early a.c.ask x honest good
  have domain : a.c.p.late.domain = CausalFri.extension (2^height P)
      (generator sel (GoldRequest.active P+2049)) ((layout P).shift sel) := by
    have cert := ProtectedDraws.Profile.cert P sel lim.native
    rw [ProtectedDraws.Profile.domain _ lim.native,
      show 2^(height P+2) = 2*2^(height P+1) by rw [Nat.pow_succ'],
      Coset.opposite _ cert,CausalFri.extension,Nat.pow_succ']
  refine ⟨?_,?_,h.2.2⟩
  · have size : a.c.p.late.s.n = rows P := ProtectedSetup.count P sel
    rw [← domain,Nat.pow_succ',GoldLateAccept.rows_eq lim.native,← size]
    exact h.1
  · rw [ProtectedDraws.Profile.depth a,gold_domain _ ((EarlyGeometry.fits _).mpr a.c.p.room)]
    exact h.2.1


-- The observed triple, including the subtraction of the reserve term,
-- is exactly what the early statement uses.
theorem request_exact (fit : Fits P sel u o) {t : Native sel}
    (hit : native p P sel u rs o.1 = some t) :
    GoldRequest.deriveScalar P (GoldRequest.spares P) sel t.transcript o.1.1.atOutside =
      some (GoldMixActual.spec P sel u o) := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact (GoldRequest.deriveScalar_iff ..).mpr ⟨rfl,o.2.1,fit.scalar,rfl⟩

def geometry (sel : Selection) (nonce : p.nonce.length = 32) (bounds : Limits P) :
    ProtectedWire.Shape where
  nonce := p.nonce
  freshSize := nonce
  sel := sel
  l := height P
  g := gold P
  native := by
    have pos : 2 ≤ rows P := Nat.le_max_left ..
    have bound : (rows P).log2 < 16 :=
      (Nat.log2_lt (by omega)).mpr (Nat.lt_of_le_of_lt bounds.native (by decide))
    unfold height; omega
  gold := by
    have room : max (GoldRequest.scalarBytes P) 231 + 2048 < 2^18 := by
      have := bounds.early
      omega
    have bound := (Nat.log2_lt (by omega : max (GoldRequest.scalarBytes P) 231 + 2048 ≠ 0)).mpr room
    change (max (GoldRequest.scalarBytes P) 231 + 2048).log2 + 1 + 2 ≤ 20
    omega

#print axioms fits
#print axioms accepted
#print axioms request_exact
end
end No.GoldEnvelope
