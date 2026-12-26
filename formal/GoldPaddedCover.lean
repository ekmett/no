import GoldPaddedProof
import GoldPaddedNativeCost
import GoldPaddedCubicCost

/- Exhaustion on the reached padded branch. A successful native fold
   fixes the serialized commitment used by the early sampler. Every
   returned frame passes the padded verifier on the original suite. -/
namespace No.GoldPaddedCover
open Encoding (Bytes)
open NativeWorld (Tape hashes)
open NativeProjection (Selection)
open LinkedComplete (Field)
open SingleRelease (Source)
open GoldPaddedTape (Prior)
open GoldPaddedWriter (Draws Selected)
open OrdinaryPrivacy (RecordInput)
open ProtectedPrefix (Prefix gold)
open ProtectedSetup (Limits Chosen script)
open SaltedBatch.Schedule (Roots)
open Goldilocks (F)
open GoldCubic (E)
open GoldPaddedScope (ctx first late point selected)
open GoldPaddedLateStable (stage Reached)
open GoldPaddedCubicCost (Cubic mixed)

variable {P : Record.Plan} {sel : Selection} {u : Field sel}

private theorem resumed (p : Prefix) (lim : Limits P) (ok : Chosen P sel u) (rs : Roots)
    (st : GoldPaddedVector.Start P sel) (o : ScalarView.Script.Observation sel F E)
    (fit : GoldEnvelope.Fits P sel u o)
    (same : let i := FriEnvelope.input P sel o
      GoldPaddedVector.resume p P sel rs st = GoldPaddedVector.prepare p P sel u rs i.claim i.late)
    (done : st.ok = true) :
    (∃ ws, ProtectedWeights.native p P sel u rs (AdaptiveScaled.head o.1.1) = some ws) ∧
    (∃ packet, GoldEnvelope.native p P sel u rs o.1 = some packet) ∧
    st.context = GoldEnvelope.commitment p P sel u rs o.1 := by
  let i := FriEnvelope.input P sel o
  let r := GoldPaddedVector.prepare p P sel u rs i.claim i.late
  have pass : GoldPaddedVector.finish p P sel rs r i.early = SimulationVector.drive p P sel u rs i :=
    GoldPaddedVector.finish_eq p P sel u rs i
  have packet : r.packet = FriEnvelope.native p P sel u rs i :=
    (congrArg SimulationVector.Pass.packet pass).trans (SimulationVector.packet ..)
  have weights : st.nativeWeights =
      ProtectedWeights.native p P sel u rs (AdaptiveScaled.head o.1.1) :=
    congrArg GoldPaddedVector.Prepared.nativeWeights same
  have ready : st.packet = GoldEnvelope.native p P sel u rs o.1 :=
    (congrArg GoldPaddedVector.Prepared.packet same).trans (packet.trans
      (FriEnvelope.native_eq p P sel u rs o lim.native ok.nz fit.late))
  rw [GoldPaddedVector.Start.ok,weights,ready,Bool.and_eq_true] at done
  refine ⟨Option.isSome_iff_exists.mp done.1,Option.isSome_iff_exists.mp done.2,?_⟩
  refine (congrArg GoldPaddedVector.Prepared.context same).trans ?_
  change r.packet.bind (FriEnvelope.commitment p P sel rs i.claim) = _
  rw [packet]
  exact SimulationVector.commit_eq p P sel u rs o lim.native ok.nz fit.late

private theorem delivered (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (z : List LateMask.Coin → ScalarView.Script.Data F)
    (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots)
    (x : (script lim ok).Input) (c : SaltedBatch.Coins) (nonce : p.nonce.length = 32)
    (branch : GoldHonest.Branch p lim ok z data rs x c nonce)
    (fit : GoldEnvelope.Fits P sel u (GoldLateActual.observation p lim ok z data rs x))
    {digest : Bytes} {ws : List E}
    (drawn : GoldMix.weights p.hash.b3 digest (GoldEnvelope.keys p rs) = some ws) :
    let o := GoldLateActual.observation p lim ok z data rs x
    let context := GoldMix.context p.hash.b3 digest (GoldEnvelope.keys p rs)
    (∃ v, ProtectedWeights.native p P sel u rs (AdaptiveScaled.head o.1.1) = some v) →
    (∃ packet, GoldEnvelope.native p P sel u rs o.1 = some packet) →
    GoldEnvelope.commitment p P sel u rs o.1 = some digest →
    (FriVector.early p.hash.b3 (2^gold P) context (FriEnvelope.input P sel o).early).isSome →
    ∃ b, GoldHonest.output p lim ok z data rs x c = some b ∧
      GoldVerifier.verify p.hash p.fuel .padded p.source b = true := by
  intro o context native packet committed early
  obtain ⟨v,hv⟩ := native
  obtain ⟨n,hn⟩ := packet
  change (FriVector.early p.hash.b3 (2^gold P) context
    (FriVector.earlyTable (2^gold P) o.2.2.2.1)).isSome at early
  rw [FriVector.early_eq _ _ fit.early,Option.isSome_map] at early
  obtain ⟨out,built⟩ := Option.isSome_iff_exists.mp early
  obtain ⟨five,parts,sent,roots⟩ := GoldHonest.aligned p lim ok z data rs x c nonce branch
  have bound := GoldHonest.size p lim ok z data rs x c nonce parts sent
  have valid := (GoldEnvelope.limits branch.width lim nonce ok.nz bound hn built).2.2.2
  have hc : GoldEnvelope.context p P sel u rs o.1 = some context := by
    rw [GoldEnvelope.context,committed]; rfl
  have result := (GoldEnvelope.success p P sel u rs o parts five roots).mpr
    ⟨n,context,out,hn,hc,built,valid⟩
  have earlyWeights : ProtectedWeights.gold p P sel u rs o.1 = some ws := by
    rw [ProtectedWeights.gold,committed]; exact drawn
  have success : (ProtectedWeights.bytes p P sel u rs o (GoldHonest.packets p lim ok z data rs x c)).isSome := by
    simp only [ProtectedWeights.bytes,hv,Option.bind_eq_bind,Option.bind_some,earlyWeights,sent]
    exact result
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp success
  exact ⟨b,hit,GoldHonest.verify p lim ok z data rs x c nonce branch fit hit⟩

-- Only the first three roots are needed for the native pass. The
-- other two may now be computed from the selected outside reply.
open GoldPaddedWriter (start native fold early roots render)

private theorem prepared (hash : NativeFri.Suite) (src : Source P) (w : RecordInput P)
    (d : Draws sel) (size : d.Fits P) (law : NativeJoint.Xof hash)
    (hit : Selected hash src w.r.words d) :
    let p := GoldPaddedWriter.context hash src d.prior
    let z := start p P w.r.words d.prior
    let n := native p P d.prior w.r.words sel d.native
    let claim := n.table.claim d.u
    let st := fold p P z n d.u claim
    st.ok = true →
    ∃ spec digest, GoldPaddedMix.spec P sel d.u claim = some spec ∧ st.context = some digest ∧
      let e := early p P sel d.prior z spec d.tail
      let k := GoldEnvelope.keys p (roots z n e)
      ∀ ws, GoldMix.weights hash.b3 digest k = some ws →
        let v := GoldPaddedHelpers.mixed spec ws z.bits e.helpers e.mask
        (FriVector.early hash.b3 (2^gold P) (GoldMix.context hash.b3 digest k) v).isSome →
        ∃ b, render hash src w.r.words d = some b ∧
          GoldVerifier.verify hash src.fuel .padded src.text b = true := by
  intro p z n claim st done
  let lim := src.limits
  let ok := GoldPaddedWriter.selected w d hash src hit
  let valid := RetainedRecord.valid src.parsed
  let s := GoldPaddedWriter.spec p lim w d ok valid
  let e := early p P sel d.prior z s d.tail
  let rs := GoldPaddedWriter.pins p lim w d ok valid
  let o := GoldPadded.view p lim ok w d.prior.keys d.native d.pads valid rs
  let i := FriEnvelope.input P sel o
  have fit := GoldPaddedWriter.fits p lim w d ok valid size rs
  have align : roots z n e = rs := GoldPaddedWriter.aligned p lim w d ok valid size
  have same : GoldPaddedVector.resume p P sel rs st =
      GoldPaddedVector.prepare p P sel d.u rs i.claim i.late := by
    unfold i o
    rw [← align]
    exact GoldPaddedWriter.resume_eq p lim w d ok valid size
  obtain ⟨weights,nativeOK,context⟩ := resumed p lim ok rs st o fit same done
  have branch := GoldPaddedWriter.branch w d ok valid size hash src law hit
  obtain ⟨digest,committed⟩ :=
    GoldEnvelope.commitment_live branch.width fit nativeOK.choose_spec
  refine ⟨s,digest,GoldPaddedMix.spec_eq p lim ok w d.prior.keys d.native d.pads valid []
    size.1 size.2.2,context.trans committed,?_⟩
  intro actual k ws drawn v proof
  have eq : k = GoldEnvelope.keys p rs := congrArg (GoldEnvelope.keys p) align
  rw [eq] at drawn proof
  have gold : ProtectedWeights.early p P sel d.u rs o.1 = ws := by
    rw [ProtectedWeights.early,ProtectedWeights.gold,committed]
    exact congrArg (fun r : Option (List E) => r.getD []) drawn
  have mixedOK : v = i.early := by
    have input := GoldPaddedHelpers.mixed_eq p lim ok w size.1 size.2.1 d.native d.tail valid rs
    dsimp only at input
    have ss := GoldPaddedWriter.spec_at p lim w d ok valid rs
    unfold Draws.pads at ss
    rw [← ss] at input
    dsimp only [v,actual,z,s,early,start]
    rw [← gold]
    dsimp only [o,i,Draws.pads]
    exact input
  rw [mixedOK] at proof
  rw [GoldPaddedWriter.render_eq w d ok valid size hash src]
  exact delivered p lim ok _ _ _ _ _ _ branch fit drawn weights nativeOK committed proof

variable (src : Source P) (w : RecordInput P) (prior : Prior)
    (f : (s : Selection) → List (Field s)) (tail : Selection → List F) (x : Tape)

open GoldPaddedScope (ideal Miss Outside)

private theorem branch_eq (chosen : selected src w.r.words prior sel x)
    (draw : point src w.r.words prior f sel x = some u) :
    ideal src w.r.words prior f tail x =
      render (hashes x) src w.r.words (sel:=sel) ⟨prior,f sel,u,tail sel⟩ := by
  rw [GoldPaddedScope.ideal_eq src w.r.words prior f sel x tail chosen]
  let p := ctx src prior x
  let z := first src w.r.words prior x
  have pick : ProtectedPrefix.field p P z.root = some sel := chosen
  dsimp only [p,z,ctx,first] at pick
  dsimp only [point,late,ctx,first] at draw
  simp only [GoldPaddedWriter.ideal,pick,draw,Option.bind_eq_bind,Option.bind_some]

theorem cover (fuel : src.fuel = 256) (len : prior.keys.length = 3)
    (size : prior.bits.length = ProtectedBytes.firstCount P)
    (hn : ∀ sel, selected src w.r.words prior sel x →
      (f sel).length = 2*ProtectedPrefix.rows P + 3*GoldRequest.spares P) :
    (∃ b, ideal src w.r.words prior f tail x = some b ∧
      GoldVerifier.verify (hashes x) 256 .padded src.text b = true) ∨
    Miss src w.r.words prior x ∨ Outside src w.r.words prior f x ∨
    GoldPaddedNativeCost.Native src w.r.words prior f x ∨ Cubic src w.r.words prior f tail x := by
  cases pick : NativeProjection.select (hashes x) (GoldPaddedScope.key src w.r.words prior x) with
  | none => exact .inr (.inl pick)
  | some a =>
    have chosen : selected src w.r.words prior a x := pick
    cases pt : point src w.r.words prior f a x with
    | none => exact .inr (.inr (.inl ⟨a,chosen,pt⟩))
    | some v =>
      cases ok : (stage src w.r.words prior f a v x).ok with
      | false => exact .inr (.inr (.inr (.inl ⟨a,v,chosen,pt,ok⟩)))
      | true =>
        let d : Draws a := ⟨prior,f a,v,tail a⟩
        have reached : Selected (hashes x) src w.r.words d := ⟨chosen,pt⟩
        obtain ⟨s,c,hs,hc,ready⟩ := prepared (hashes x) src w d ⟨len,size,hn a chosen⟩
          (NativeWorld.xof x) reached ok
        have actual : Reached src w.r.words prior f a v s x c := ⟨chosen,pt,ok,hs,hc⟩
        let k := GoldPaddedLateStable.keys src w.r.words prior f (tail a) a s x
        cases hw : GoldMix.weights (hashes x).b3 c k with
        | none => exact .inr (.inr (.inr (.inr ⟨a,v,s,c,actual,.inl hw⟩)))
        | some ws =>
          let mix := mixed src w.r.words prior tail a s x ws
          cases hg : FriVector.early (hashes x).b3 (2^gold P)
              (GoldMix.context (hashes x).b3 c k) mix with
          | none => exact .inr (.inr (.inr (.inr ⟨a,v,s,c,actual,.inr ⟨ws,hw,hg⟩⟩)))
          | some out =>
            obtain ⟨b,made,verified⟩ := ready ws hw (Option.isSome_iff_exists.mpr ⟨out,hg⟩)
            rw [fuel] at verified
            exact .inl ⟨b,(branch_eq src w prior f tail x chosen pt).trans made,verified⟩

-- The original ideal writer takes a single common Goldilocks suffix.
-- A field-indexed supply is needed only for tapes with a shared cursor.
theorem cover_const (rest : List F) (x : Tape) (fuel : src.fuel = 256)
    (len : prior.keys.length = 3) (size : prior.bits.length = ProtectedBytes.firstCount P)
    (hn : ∀ sel, selected src w.r.words prior sel x →
      (f sel).length = 2*ProtectedPrefix.rows P + 3*GoldRequest.spares P) :
    (∃ b, GoldPaddedWriter.ideal (hashes x) src w.r.words prior f rest = some b ∧
      GoldVerifier.verify (hashes x) 256 .padded src.text b = true) ∨
    Miss src w.r.words prior x ∨ Outside src w.r.words prior f x ∨
    GoldPaddedNativeCost.Native src w.r.words prior f x ∨
      Cubic src w.r.words prior f (fun _ => rest) x := by
  apply Or.imp_left _ (cover src w prior f (fun _ => rest) x fuel len size hn)
  rintro ⟨b,issued,verified⟩
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp issued
  exact ⟨b,hit,verified⟩

#print axioms cover
#print axioms cover_const
end No.GoldPaddedCover
