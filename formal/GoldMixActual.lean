import GoldMixHonest
import ProtectedPrivacy

/- The arithmetic release and all three early table encodings are
   computed from the same protected branch of the padded protocol. -/
namespace No.GoldMixActual
open ProtectedSetup (Limits Chosen script)
open ProtectedPrefix (Prefix layout)
open GoldMixHonest
open ScalarView.Script (Observation)
open Goldilocks (F)
open GoldCubic (E)
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
noncomputable section

variable {P : Record.Plan} {sel : Selection} {u : Field sel}

def spec (P : Record.Plan) (sel : Selection) (u : Field sel) (o : Observation sel F E) :=
  EarlyRows.statement (GoldRequest.scalarBytes P) sel.field
    (ScalarSound.weights P sel ((layout P).late sel) ((layout P).b sel) u)
    (fun j => o.2.1.get (MaskedAD.slot j))

private theorem emit (p : ScalarView.Script P sel F E)
    (policy : Roots → AdaptiveScaled.Policy p.late)
    (early : Roots → ScalarView.Script.Late sel → List E)
    (ask : Roots → p.Ask)
    (z : List LateMask.Coin → ScalarView.Script.Data F)
    (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots)
    (d : p.late.s.Coins) (bs : List LateMask.Coin) (N : p.late.Mask) (draw : p.Draws)
    (m : p.Masks) :
    let o := AdaptiveMerkle.emit p policy early ask z data rs (d,bs,N,draw,m)
    let a := p.early (AdaptiveMerkle.choices p policy early) rs o.1
    let t := EarlyView.read p.base (GoldSample.bytes P 1) p.reserve (z bs) draw
    o.2.2.2.1 = MaskedView.mix a.xs m.val (a.weighted t) := rfl

theorem release (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (z : List LateMask.Coin → ScalarView.Script.Data F)
    (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots) (x : (script lim ok).Input) :
    let c := (ProtectedPrivacy.run p lim ok).c
    let o := AdaptiveMerkle.emit c.p c.policy c.early c.ask z data rs x
      let s := spec P sel u o
    let ws := ProtectedWeights.early p P sel u rs o.1
    let t := EarlyView.read Goldilocks.encoding (GoldSample.bytes P 1) 2048 (z x.2.1) x.2.2.2.1
    o.2.2.2.1 = vector s ws t x.2.2.2.2.val := by
  obtain ⟨d,bs,N,draw,m⟩ := x
  intro c o s ws t
  let a := c.p.early (AdaptiveMerkle.choices c.p c.policy c.early) rs o.1
  have e : a = plan s ws := by rfl
  refine (emit c.p c.policy c.early c.ask z data rs d bs N draw m).trans ?_
  exact congrArg (fun q : EarlyMixedView.Plan F E GoldRate.Axis =>
    MaskedView.mix q.xs m.val (q.weighted t)) e

theorem actual (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)
    (z : List LateMask.Coin → ScalarView.Script.Data F)
    (data : PaddingMask.Schedule.Data (Field sel)) (rs : Roots) (x : (script lim ok).Input) :
    let c := (ProtectedPrivacy.run p lim ok).c
    let o := AdaptiveMerkle.emit c.p c.policy c.early c.ask z data rs x
    let s := spec P sel u o
    let w := GoldMix.width 2048 s
    let ws := ProtectedWeights.early p P sel u rs o.1
    let committed := c.p.committed z data c.codec x
    ∃ t : Trace, ∃ M : E → E, o.2.2.2.1 = vector s ws t M ∧
      (∀ i, committed (SaltedMerkle.Tree.bits.tag,i) = GoldMerkle.early.emit (bits w t i)) ∧
      (∀ i, committed (SaltedMerkle.Tree.helper.tag,i) = GoldMerkle.late.emit (helpers w t i)) ∧
      (∀ i, committed (SaltedMerkle.Tree.mask.tag,i) = GoldMerkle.cubic.emit (mask w M i)) := by
  obtain ⟨d,bs,N,draw,m⟩ := x
  intro c o s w ws committed
  let t := EarlyView.read Goldilocks.encoding (GoldSample.bytes P 1) 2048 (z bs) draw
  refine ⟨t,m.val,?_,?_,?_,?_⟩
  · exact release p lim ok z data rs (d,bs,N,draw,m)
  · intro i; rfl
  · intro i; rfl
  · intro i
    change GoldMerkle.cubic.emit (m.val (GoldCubic.embed (ProtectedBatch.goldPoint w i))) = _
    rw [ProtectedBatch.embedded]
    rfl

end
#print axioms actual
end No.GoldMixActual
