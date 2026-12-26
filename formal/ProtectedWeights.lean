import ProtectedSetup
import ProtectedStreams
import GoldEnvelope

/- The native batch draws its quotient weight, fifteen trace weights
   and nine auxiliary weights from the pre-FRI header and claims. The
   early batch waits for the final late commitment and both helper roots. -/
namespace No.ProtectedWeights
open ProtectedPrefix ProtectedDraws
open NativeProjection (Selection)
open LinkedComplete (Field)
open AdaptiveScaled (Head)
open SaltedBatch.Schedule (Roots)
open ScalarView.Script (Observation Late)
open Encoding (Bytes)
noncomputable section

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)
    (roots : Roots) (a : Head (Field sel))

-- Every omitted field in this projection is ignored by quotientWeight.
def quotient (digest : Bytes) :=
  GoldLate.quotientWeight p.hash p.fuel (p:=sel.field)
    ⟨GoldLateHonest.header digest (height P),a.1,0,0,u,[],[],[],0,[]⟩

theorem quotient_eq (t : NativeFri.Transcript sel.field) (r : PaddingMask.Column → Field sel) :
    quotient p P sel t.outside (t.claim,r) t.header.table =
      GoldLate.quotientWeight p.hash p.fuel t := rfl

abbrev Native (sel : Selection) := {ws : List (Field sel) // ws.length = 25}

def native : Option (Native sel) := do
  let pin := start p P roots
  let base ← binding p P pin (word (roots[1]?.getD 0)) (word (roots[2]?.getD 0))
  let digest ← table p P sel u roots a
  let shift := (layout P).shift sel
  let header := GoldLateHonest.header digest (height P)
  let ordinary ← (NativeFri.mix p.hash p.fuel sel.field pin header shift a.1).toOption
  let rot := GoldRotatedLate.rotation sel (4*rows P) shift
  let more ← GoldRotatedLate.extraWeights p.hash p.fuel sel.field
    (GoldRotatedLate.message base u rot a.1 a.2)
  let c ← quotient p P sel u a digest
  let ws := c :: (ordinary ++ GoldRotatedLate.coefficients more)
  if h : ws.length = 25 then return ⟨ws,h⟩ else failure

def gold (v : Late sel) : Option (List GoldCubic.E) := do
  let c ← GoldEnvelope.commitment p P sel u roots v
  GoldMix.weights p.hash.b3 c (GoldEnvelope.keys p roots)

def weights := (native p P sel u roots a).getD ⟨List.replicate 25 0,List.length_replicate⟩
def early (v : Late sel) := (gold p P sel u roots v).getD []

def streams := build p P sel u (GoldEnvelope.context p P sel u)

theorem prior (bits trace aux : SaltedBatch.Word) (left right : Roots) :
    native p P sel u (bits::trace::aux::left) a =
      native p P sel u (bits::trace::aux::right) a := rfl

variable (o : Observation sel Goldilocks.F GoldCubic.E)

-- Empty fallback lists and dummy paths make the public observation
-- functions total. No sampler failure may yield a serialized proof.
def bytes (packets : SaltedBatch.Schedule.View) : Option Bytes := do
  let _ ← native p P sel u roots (AdaptiveScaled.head o.1.1)
  let _ ← gold p P sel u roots o.1
  GoldEnvelope.render p P sel u roots o (ProtectedWire.Shape.serialize packets)

def see (_ : SaltedBatch.Parents) (o : Observation sel Goldilocks.F GoldCubic.E)
    (packets : SaltedBatch.Schedule.View) : SaltedBatch.Schedule.Reads (Option Bytes) 0 :=
  .done (bytes p P sel u roots o packets)

theorem revealed {packets : SaltedBatch.Schedule.View} {proof : Bytes}
    (hit : bytes p P sel u roots o packets = some proof) :
    let d := streams p P sel u
    let h := AdaptiveScaled.head o.1.1
    native p P sel u roots h = some (weights p P sel u roots h) ∧
    gold p P sel u roots o.1 = some (early p P sel u roots o.1) ∧
    nativeDraw p P sel u roots h o.1.2.1 = some (d.late roots o) ∧
    ∃ parts n ctx out,
      ProtectedWire.Shape.serialize packets = some parts ∧
      GoldEnvelope.native p P sel u roots o.1 = some n ∧
      GoldEnvelope.context p P sel u roots o.1 = some ctx ∧
      GoldFriBuild.build p.hash.b3 (2^ProtectedPrefix.gold P) ctx o.2.2.2.1 = some out ∧
      (d.early roots o).betas = HonestFri.betas out.t ∧
      (d.early roots o).ids = out.ids ∧
      GoldProtocol.parse .padded (raw p) proof =
        some (GoldEnvelope.assemble p P sel roots parts n out) := by
  obtain ⟨_,h₁,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,h₂,render⟩ := Option.bind_eq_some_iff.mp rest
  cases split : ProtectedWire.Shape.serialize packets with
  | none => rw [split] at render; contradiction
  | some parts =>
    rw [split] at render
    obtain ⟨_,n,ctx,out,hn,hc,hg,parsed⟩ := (GoldEnvelope.render_iff _ _ _ _ _ _ _).mp render
    have late := hn
    unfold GoldEnvelope.native at late
    obtain ⟨_,_,late⟩ := Option.bind_eq_some_iff.mp late
    obtain ⟨tape,draw,_⟩ := Option.bind_eq_some_iff.mp late
    have exactLate := native_hit p P sel u (GoldEnvelope.context p P sel u) roots o draw
    have exactEarly := early_hit p P sel u (GoldEnvelope.context p P sel u) roots o hc hg
    exact ⟨by simp [weights,h₁],by simp [early,h₂],draw.trans (congrArg some exactLate.symm),
      parts,n,ctx,out,rfl,hn,hc,hg,exactEarly.1,exactEarly.2,parsed⟩

end
#print axioms quotient_eq
#print axioms prior
#print axioms revealed
end No.ProtectedWeights
