import GoldPaddedBindings
import GoldCRTReader

/- Relate the array writer to the honest scalar protocol. A refusal
   before the last tape read cannot yield a frame in either description. -/
namespace No.GoldPaddedWriter
open Encoding
open ProtectedPrefix (Prefix)
open ProtectedSetup (Chosen Limits)
open GoldPadded (witness data input view)
open OrdinaryPrivacy (RecordInput)
open NativeProjection (Selection)
open SingleRelease (Source)
open NativeFri (Suite)
open GoldPaddedTape (Prior)
open GoldPaddedVector (resume)
open SaltedBatch.Schedule (Roots)

variable {P : Record.Plan} {sel : Selection} (p : Prefix) (lim : Limits P)
    (w : RecordInput P) (d : Draws sel) (ok : Chosen P sel d.u)
    (valid : RetainedRecord.Valid P) (size : d.Fits P)

include size

private theorem resume_eq :
    let z := start p P w.r.words d.prior
    let n := native p P d.prior w.r.words sel d.native
    let e := early p P sel d.prior z (spec p lim w d ok valid) d.tail
    let rs := roots z n e
    let o := view p lim ok w d.prior.keys d.native d.pads valid rs
    let i := FriEnvelope.input P sel o
    resume p P sel rs (fold p P z n d.u (n.table.claim d.u)) =
      GoldPaddedVector.prepare p P sel d.u rs i.claim i.late := by
  intro z n e rs o i
  let claim := n.table.claim d.u
  let ws := ProtectedWeights.weights p P sel d.u rs claim
  have same : ProtectedWeights.weights p P sel d.u [z.root,n.trace,n.aux] claim = ws :=
    congrArg (fun x => Option.getD x (⟨List.replicate 25 0,List.length_replicate⟩ :
      ProtectedWeights.Native sel)) (ProtectedWeights.prior p P sel d.u claim
        z.root n.trace n.aux [] [e.last,e.blind])
  have head : claim = AdaptiveScaled.head o.1.1 :=
    GoldPaddedTrace.claim_eq p lim ok w d.prior.keys d.native d.pads size.2.2 valid rs
  have weights : ws = ProtectedWeights.weights p P sel d.u rs (AdaptiveScaled.head o.1.1) :=
    congrArg (ProtectedWeights.weights p P sel d.u rs) head
  have mix : GoldPaddedMix.vectorAt P sel d.u n.table claim ws.val = i.late := by
    rw [weights]
    exact GoldPaddedMix.vector_eq p lim ok w d.prior.keys d.native d.pads valid rs size.1 size.2.2
  unfold fold
  rw [same]
  refine (GoldPaddedVector.resume_eq p P sel d.u z.root n.trace n.aux e.last e.blind claim _).trans ?_
  exact congr (congrArg (GoldPaddedVector.prepare p P sel d.u rs) head) mix

private theorem send_eq (width : p.nonce.length = 32) :
    let z := start p P w.r.words d.prior
    let n := native p P d.prior w.r.words sel d.native
    let s := spec p lim w d ok valid
    let e := early p P sel d.prior z s d.tail
    let rs := roots z n e
    let x := input lim ok d.prior.keys d.native d.pads
    send p P d.prior z n e s (fold p P z n d.u (n.table.claim d.u)) =
      GoldHonest.output p lim ok (witness p lim ok w valid) (data p lim ok w) rs x
        (coins p lim w d ok valid) := by
  intro z n s e rs x
  let o := view p lim ok w d.prior.keys d.native d.pads valid rs
  let i := FriEnvelope.input P sel o
  let st := resume p P sel rs (fold p P z n d.u (n.table.claim d.u))
  let v := GoldPaddedHelpers.mixed s (st.goldWeights.getD []) z.bits e.helpers e.mask
  let pass := GoldPaddedVector.finish p P sel rs st v
  have fit := fits p lim w d ok valid size rs
  have stage : st = GoldPaddedVector.prepare p P sel d.u rs i.claim i.late :=
    resume_eq p lim w d ok valid size
  have weights : st.goldWeights.getD [] = ProtectedWeights.early p P sel d.u rs o.1 :=
    (congrArg (fun q => q.goldWeights.getD []) stage).trans
      (GoldPaddedVector.weights_eq p P sel d.u rs o lim.native ok.nz fit.late)
  have mixed : v = i.early := by
    have eq := GoldPaddedHelpers.mixed_eq p lim ok w size.1 size.2.1 d.native d.tail valid rs
    dsimp only at eq
    have ss := spec_at p lim w d ok valid rs
    unfold Draws.pads at ss
    rw [← ss] at eq
    dsimp only [v,z,e,s,early,start]
    rw [weights]
    exact eq
  have result := GoldPaddedVector.output_eq p lim ok (witness p lim ok w valid)
    (data p lim ok w) rs x (coins p lim w d ok valid) fit
  change pass.emit p P sel rs (GoldPaddedTrees.packetsAt p P sel d.prior.salts
    (rows z n e) rs (pass.ids P sel).1 (pass.ids P sel).2) = _
  have ids : pass.ids P sel =
      GoldHonest.ids p lim ok (witness p lim ok w valid) (data p lim ok w) rs x := by
    unfold pass
    rw [stage,mixed]
    exact result.1
  have packs : GoldPaddedTrees.packetsAt p P sel d.prior.salts
      (rows z n e) rs (pass.ids P sel).1 (pass.ids P sel).2 =
      GoldHonest.packets p lim ok (witness p lim ok w valid) (data p lim ok w) rs x
        (coins p lim w d ok valid) := by
    rw [ids]
    exact packets_eq p lim w d ok valid size width
  rw [packs]
  unfold pass
  rw [stage,mixed]
  exact result.2

omit size in
private theorem resumed (t : Prior) (z : First) (n : Native sel) (s : GoldMix.Spec)
    (st : GoldPaddedVector.Start P sel) (tail : List Goldilocks.F) :
    (do guard st.ok; send p P t z n (early p P sel t z s tail) s st) =
      send p P t z n (early p P sel t z s tail) s st := by
  cases test : st.ok with
  | true => rfl
  | false =>
    let e := early p P sel t z s tail
    let rs := roots z n e
    let ready := resume p P sel rs st
    let m := GoldPaddedHelpers.mixed s (ready.goldWeights.getD []) z.bits e.helpers e.mask
    let ids := (GoldPaddedVector.finish p P sel rs ready m).ids P sel
    exact (GoldPaddedVector.refused p P sel rs st test m
      (GoldPaddedTrees.packetsAt p P sel t.salts (rows z n e) rs ids.1 ids.2)).symm

variable (hash : Suite) (src : Source P)

theorem render_eq :
    let p := context hash src d.prior
    let lim := src.limits
    render hash src w.r.words d =
      GoldHonest.output p lim ok (witness p lim ok w valid) (data p lim ok w)
        (pins p lim w d ok valid) (input lim ok d.prior.keys d.native d.pads)
        (coins p lim w d ok valid) := by
  intro q bounds
  let z := start q P w.r.words d.prior
  let n := native q P d.prior w.r.words sel d.native
  let s := spec q bounds w d ok valid
  let st := fold q P z n d.u (n.table.claim d.u)
  have eq : GoldPaddedMix.spec P sel d.u (n.table.claim d.u) = some s :=
    GoldPaddedMix.spec_eq q bounds ok w d.prior.keys d.native d.pads valid [] size.1 size.2.2
  change (do guard st.ok
             let a ← GoldPaddedMix.spec P sel d.u (n.table.claim d.u)
             send q P d.prior z n (early q P sel d.prior z a d.tail) a st) = _
  rw [eq]
  refine (resumed q d.prior z n s st d.tail).trans ?_
  rw [← aligned q bounds w d ok valid size]
  exact send_eq q bounds w d ok valid size d.prior.nonce.property

theorem branch (law : NativeJoint.Xof hash) (hit : Selected hash src w.r.words d) :
    let p := context hash src d.prior
    let lim := src.limits
    GoldHonest.Branch p lim ok (witness p lim ok w valid) (data p lim ok w)
      (pins p lim w d ok valid) (input lim ok d.prior.keys d.native d.pads)
      (coins p lim w d ok valid) d.prior.nonce.property := by
  intro q bounds
  have width : NativeMerkle.Proper q.hash := fun m => law.size .blake m 32
  refine ⟨(setup hash src d.prior law).plan,width,?_,?_,?_,?_⟩
  · rw [← aligned q bounds w d ok valid size]
    exact hit.1
  · rw [← aligned q bounds w d ok valid size]
    exact hit.2
  · exact GoldPaddedTrees.pinned q P sel d.prior.salts (values q bounds w d ok valid)
      d.prior.nonce.property bounds
  · exact GoldPaddedTrees.consistent q P sel d.prior.salts (values q bounds w d ok valid)
      d.prior.nonce.property bounds width

omit size in
theorem selected (hit : Selected hash src w.r.words d) : Chosen P sel d.u :=
  ProtectedSetup.accepted (context hash src d.prior) hit.2

def Refused (hit : Selected hash src w.r.words d) : Prop :=
  let q := context hash src d.prior
  let x := selected w d hash src hit
  let v := RetainedRecord.valid src.parsed
  let rs := pins q src.limits w d x v
  GoldEnvelope.Refused q P sel d.u rs
    (view q src.limits x w d.prior.keys d.native d.pads v rs)

theorem emission (law : NativeJoint.Xof hash) (hit : Selected hash src w.r.words d) :
    (∃ b, render hash src w.r.words d = some b ∧
      GoldCRTReader.verify hash src.fuel .padded src.text b = true) ↔
    ¬Refused w d hash src hit := by
  let q := context hash src d.prior
  let x := selected w d hash src hit
  let v := RetainedRecord.valid src.parsed
  let rs := pins q src.limits w d x v
  simp only [GoldCRTReader.raw .padded (.inl rfl),render_eq w d x v size hash src]
  exact GoldHonest.complete q src.limits x _ _ rs _ _ d.prior.nonce.property
    (branch w d x v size hash src law hit) (law.size .blake) (fits q src.limits w d x v size rs)

theorem valid_frame (law : NativeJoint.Xof hash) (hit : Selected hash src w.r.words d)
    {b : Bytes} (issued : render hash src w.r.words d = some b) :
    GoldCRTReader.verify hash src.fuel .padded src.text b = true := by
  let q := context hash src d.prior
  let x := selected w d hash src hit
  let v := RetainedRecord.valid src.parsed
  rw [GoldCRTReader.raw .padded (.inl rfl)]
  rw [render_eq w d x v size hash src] at issued
  exact GoldHonest.verify q src.limits x _ _ _ _ _ d.prior.nonce.property
    (branch w d x v size hash src law hit) (fits q src.limits w d x v size _) issued

#print axioms render_eq
#print axioms branch
#print axioms emission
#print axioms valid_frame
end No.GoldPaddedWriter
