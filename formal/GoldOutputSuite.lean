import ProtectedViewSuite
import GoldHonest

/- Identical public streams give identical chosen sites before any
   protected packets are computed. Fixing the salt and label tapes
   then fixes the packets and the honest byte observer's result. -/
namespace No.ProtectedSuite.Agrees
open Encoding
open ProtectedPrefix (Prefix)
open ProtectedSetup (Limits Chosen script)
open GoldLateActual (observation)
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
open ScalarView.Script (Observation Late)
open Goldilocks (F)
open GoldCubic (E)

variable {p : Prefix} {full : NativeFri.Suite} (eq : Agrees p.hash full)
    {P : Record.Plan} (parsed : TextRecord.decodePlan p.source = some P)
    {sel : Selection} {u : Field sel} (lim : Limits P) (ok : Chosen P sel u)

private theorem policy_eq {a : ScaledView.Setup (Field sel)}
    {x y : AdaptiveScaled.Policy a} (first : x.weights = y.weights) (next : x.ask = y.ask) :
    x = y := by
  cases x; cases y; cases first; cases next; rfl

include eq parsed

theorem weights (sel : Selection) (u : Field sel) :
    ProtectedWeights.weights {p with hash:=full} P sel u = ProtectedWeights.weights p P sel u := by
  funext roots a
  rw [ProtectedWeights.weights,ProtectedWeights.weights,eq.nativeWeights parsed]

theorem early (sel : Selection) (u : Field sel) :
    ProtectedWeights.early {p with hash:=full} P sel u = ProtectedWeights.early p P sel u := by
  funext roots v
  rw [ProtectedWeights.early,ProtectedWeights.early,eq.goldWeights parsed]

theorem policy :
    (ProtectedPrivacy.run {p with hash:=full} lim ok).c.policy = (ProtectedPrivacy.run p lim ok).c.policy := by
  funext roots
  apply policy_eq
  · change (fun a => (ProtectedWeights.weights {p with hash:=full} P sel u roots a).val) =
      fun a => (ProtectedWeights.weights p P sel u roots a).val
    rw [eq.weights parsed]
  · let ask := fun d : ProtectedDraws.Draws sel (ProtectedPrefix.height P) (ProtectedPrefix.gold P) =>
      fun a V => MaskedView.samples (LinkedComplete.generator sel (GoldRequest.active P+2049))
        ((ProtectedPrefix.layout P).shift sel) (ProtectedPrefix.height P+1) (d.native roots a V).ids
    exact congrArg ask (eq.streams parsed sel u)

theorem observer :
    (ProtectedPrivacy.run {p with hash:=full} lim ok).c.ask = (ProtectedPrivacy.run p lim ok).c.ask :=
  congrArg (fun d => ProtectedDraws.Draws.observer d (script lim ok)) (eq.streams parsed sel u)

variable (z : List LateMask.Coin → ScalarView.Script.Data F)
    (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots) (x : (script lim ok).Input)
    (c : SaltedBatch.Coins)

theorem obs :
    observation {p with hash:=full} lim ok z data rs x =
      observation p lim ok z data rs x := by
  let emit := fun pol e ask => AdaptiveMerkle.emit (script lim ok) pol e ask z data rs x
  have same := congr (congr (congrArg emit (eq.policy parsed lim ok))
    (eq.early parsed sel u)) (eq.observer parsed lim ok)
  exact same

theorem ids :
    GoldHonest.ids {p with hash:=full} lim ok z data rs x =
      GoldHonest.ids p lim ok z data rs x := by
  rw [GoldHonest.ids,GoldHonest.ids,eq.obs parsed,eq.streams parsed]

theorem packets :
    GoldHonest.packets {p with hash:=full} lim ok z data rs x c =
      GoldHonest.packets p lim ok z data rs x c := by
  let draw := fun pair : List Nat × List Nat =>
    let s := ProtectedBatch.schedule (ProtectedPrefix.height P) (ProtectedPrefix.gold P)
    (s.select (ProtectedBatch.choice _ _ pair.1 pair.2)).packets c
      (GoldHonest.rows p lim ok z data x) c.opened
  have packed (w : Prefix) :
      GoldHonest.packets w lim ok z data rs x c =
        draw (GoldHonest.ids w lim ok z data rs x) := by
    unfold GoldHonest.packets observation
    dsimp only
    rw [ProtectedPrivacy.actual w lim ok rs z data x]
    rfl
  rw [packed,packed,eq.ids parsed]

theorem output :
    GoldHonest.output {p with hash:=full} lim ok z data rs x c =
      GoldHonest.output p lim ok z data rs x c := by
  rw [GoldHonest.output,GoldHonest.output,eq.bytes parsed,eq.obs parsed,eq.packets parsed]

#print axioms weights
#print axioms early
#print axioms obs
#print axioms packets
#print axioms output
end No.ProtectedSuite.Agrees
