import ProtectedSamples

/- Make the draw-derived disclosure list a total public function.
   Arbitrary malformed views expose no rows. Both generated populations
   satisfy the point tests and therefore use the intended addresses. -/
namespace No.ProtectedDraws
open ProtectedBatch ProtectedPrefix AdaptiveMerkle
open NativeProjection (Selection)
open LinkedComplete (Field)
open SaltedBatch.Schedule (Roots)
open ScalarView
open Goldilocks (F)
open GoldCubic (E)
open Classical
noncomputable section
namespace Profile

variable {P : Record.Plan} {sel : Selection} {u : Field sel} {A : Type} {n : Nat}
  (a : ProtectedPrefix.Script P A n sel u) (cap : rows P ≤ 2^15)
  (d : Draws sel (height P) (gold P))
  (weights : Roots → AdaptiveScaled.Head (Field sel) → {ws : List (Field sel) // ws.length = 25})

def matchesPoints (roots : Roots) (o : Script.Observation sel F E) :=
  Samples a.c.p ((layout P).latePoint sel) (layout P).earlyPoint
    (policy a cap d weights) roots o (height P) (gold P) (d.ids roots o).1 (d.ids roots o).2

def pick (roots : Roots) (o : Script.Observation sel F E) : (schedule (height P) (gold P)).Choice :=
  if matchesPoints a cap d weights roots o then
    ProtectedBatch.choice (height P) (gold P) (d.ids roots o).1 (d.ids roots o).2
  else ProtectedBatch.choice (height P) (gold P) [] []

def openings :
    Openings a.c.p (policy a cap d weights) a.c.codec (schedule (height P) (gold P)) where
  pick := pick a cap d weights
  within := by
    intro roots o tag live i hit
    apply (indices_iff ..).mpr
    refine ⟨(pick a cap d weights roots o).bounded tag live i hit,?_⟩
    rw [a.codec]
    unfold pick at hit
    split at hit
    · rename_i points
      exact ProtectedBatch.reached _ _ _ _ _ _ _ points tag live hit
    · simp [ProtectedBatch.choice,requests,Merkle.Batch.paired,GoldMerkle.indices] at hit

theorem actual (steps : a.c.p.steps = 512)
    (z : List LateMask.Coin → Script.Data F) (data : PaddingMask.Schedule.Data (Field sel))
    (roots : Roots) (x : a.c.p.Input) :
    let o := emit a.c.p (policy a cap d weights) a.c.early (d.observer a.c.p) z data roots x
    (openings a cap d weights).pick roots o =
      ProtectedBatch.choice (height P) (gold P) (d.ids roots o).1 (d.ids roots o).2 :=
  if_pos (samples a cap d weights steps z data roots x)

theorem simulated (steps : a.c.p.steps = 512)
    (roots : Roots) (x : Reference a.c.p) :
    let o := simulate a.c.p (policy a cap d weights) a.c.early (d.observer a.c.p) roots x
    (openings a cap d weights).pick roots o =
      ProtectedBatch.choice (height P) (gold P) (d.ids roots o).1 (d.ids roots o).2 := by
  intro o
  apply if_pos
  constructor
  · exact (MaskedView.paired_eq (cert P sel cap) ((layout P).shift sel)
      (d.late roots o).ids).symm
  · rcases x with ⟨V,k,coins,m,draw⟩
    let ids := (d.early roots o).ids
    let p := a.c.p
    let oracle := EarlyView.read p.base (GoldSample.bytes P 1) p.reserve (fun _ _ => 0) draw
    change EarlyView.branch p.base (GoldSample.bytes P 1) p.reserve
      (ask p.base (GoldSample.bytes P 1) p.reserve ids) oracle p.steps =
        (group (gold P) ids).map (goldPoint (EarlyMasked.width (GoldRequest.scalarBytes P) 2048))
    have count : p.steps = ids.length := steps.trans (d.early roots o).count.symm
    have base : p.base = Goldilocks.encoding := a.base
    rw [count,depth a,← width a,base]
    exact gold_points _ _ _ _ ((EarlyGeometry.fits p.w).mpr p.room)

end Profile
end
#print axioms Profile.openings
#print axioms Profile.actual
#print axioms Profile.simulated
end No.ProtectedDraws
