import ProtectedSamples
import GoldLateHonest
import GoldFriBuild

/- Reconstruct both lists of draw words from the same two public
   arithmetic vectors. An unsuccessful sampler can still be represented
   in the total simulation by a dummy path. Success lemmas below only
   identify the paths after the corresponding draws have succeeded. -/
namespace No.ProtectedDraws
open SaltedBatch.Schedule (Roots)
open AdaptiveScaled (Head)
open Encoding (Bytes)
open GoldCubic (E)
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedPrefix
noncomputable section

def goldDraw (hash : GoldFri.Hash) (g : Nat) (ctx : Bytes) (v : E → E) :
    Option (Stream E (g+1)) :=
  match hit : GoldFriBuild.build hash (2^g) ctx v with
  | none => none
  | some out =>
    let dims := GoldFriBuild.dimensions hit
    some ⟨HonestFri.betas out.t,out.ids,by simpa using dims.1,dims.2⟩

theorem gold_hit {hash : GoldFri.Hash} {g : Nat} {ctx : Bytes} {v : E → E}
    {out : GoldFriBuild.Output} (hit : GoldFriBuild.build hash (2^g) ctx v = some out) :
    let tape := Stream.ofOption (goldDraw hash g ctx v)
    tape.betas = HonestFri.betas out.t ∧ tape.ids = out.ids := by
  unfold goldDraw
  split
  · rename_i h; rw [hit] at h; contradiction
  · rename_i o h
    cases Option.some.inj (h.symm.trans hit)
    exact ⟨rfl,rfl⟩

variable (p : Prefix) (P : Record.Plan) (sel : Selection) (u : Field sel)

def start (roots : Roots) := pin p P (word (roots[0]?.getD 0))

def table (roots : Roots) (a : Head (Field sel)) : Option Bytes := do
  let base ← binding p P (start p P roots) (word (roots[1]?.getD 0)) (word (roots[2]?.getD 0))
  let rot := GoldRotatedLate.rotation sel (4*rows P) ((layout P).shift sel)
  let digest := p.hash.b3 (GoldRotatedLate.message base u rot a.1 a.2) 32
  guard (digest.length = 32)
  return digest

def nativeDraw (roots : Roots) (a : Head (Field sel)) (v : Field sel → Field sel) :
    Option (Stream (Field sel) (height P+1)) := do
  let digest ← table p P sel u roots a
  GoldLateHonest.draw p.hash p.fuel sel (start p P roots) digest (height P)
    (LinkedComplete.generator sel (GoldRequest.active P+2049)) ((layout P).shift sel) a.1 v

variable (ctx : Roots → ScalarView.Script.Late sel → Option Bytes)

def build : Draws sel (height P) (gold P) where
  native roots a V := Stream.ofOption (nativeDraw p P sel u roots a V)
  gold roots v V := Stream.ofOption ((ctx roots v).bind fun b => goldDraw p.hash.b3 (gold P) b V)

variable (roots : Roots)
    (o : ScalarView.Script.Observation sel Goldilocks.F E)

theorem native_hit {tape}
    (ok : nativeDraw p P sel u roots (AdaptiveScaled.head o.1.1) o.1.2.1 = some tape) :
    (build p P sel u ctx).late roots o = tape := Stream.present ok

theorem early_hit {b : Bytes} {out : GoldFriBuild.Output}
    (same : ctx roots o.1 = some b)
    (ok : GoldFriBuild.build p.hash.b3 (2^gold P) b o.2.2.2.1 = some out) :
    let t := (build p P sel u ctx).early roots o
    t.betas = HonestFri.betas out.t ∧ t.ids = out.ids := by
  simp only [Draws.early,build,same,Option.bind_some]
  exact gold_hit ok

-- Even when a root-dependent observer reads the whole list, the
-- native challenges never use either later protected commitment.
theorem first_three (bits trace aux : SaltedBatch.Word)
    (left right : Roots) (a : Head (Field sel)) (V : Field sel → Field sel) :
    nativeDraw p P sel u (bits::trace::aux::left) a V =
      nativeDraw p P sel u (bits::trace::aux::right) a V := rfl

end
#print axioms gold_hit
#print axioms native_hit
#print axioms early_hit
#print axioms first_three
end No.ProtectedDraws
