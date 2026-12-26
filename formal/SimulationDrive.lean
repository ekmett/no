import SimulationVector

/- A simulated branch fixes the claim and both mixed vectors before
   running FRI. Its subsequent reads use the resulting streams, including
   their total fallback paths on a sampler refusal. -/
namespace No.SimulationDrive
open SimulationVector ProtectedPrefix ProtectedSetup
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open ScalarView.Script (Observation)
open Goldilocks (F)
open GoldCubic (E)
open SaltedBatch.Schedule (Roots)

variable {P : Record.Plan} (p : Prefix) (lim : Limits P)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u)
    (roots : Roots) (x : AdaptiveMerkle.Reference (script lim ok))

def inputs : FriEnvelope.Input sel :=
  let a := script lim ok
  let (V,k,d,m,_) := x
  let claims := a.late.observed (fun _ _ => 0) k d
  ⟨AdaptiveScaled.head claims,
    FriVector.tabulate (height P+1) (generator sel (GoldRequest.active P+2049))
      ((layout P).shift sel) V.val,
    FriVector.earlyTable (2^gold P) m.val⟩

theorem input_eq :
    inputs lim ok x = FriEnvelope.input P sel (SimulationStep.observation p lim ok roots x) := by
  rcases x with ⟨V,k,d,m,c⟩
  rfl

-- No scalar-claim premise or private assignment is required. Both
-- tables have the right degree because the tapes specify their masks.
theorem degrees :
    let o := SimulationStep.observation p lim ok roots x
    FriEnvelope.LateFits P sel o.1.2.1 ∧ FriEnvelope.EarlyFits P o.2.2.2.1 := by
  let a := ProtectedPrivacy.run p lim ok
  have domain : a.c.p.late.domain = CausalFri.extension (2^height P)
      (generator sel (GoldRequest.active P+2049)) ((layout P).shift sel) := by
    have cert := ProtectedDraws.Profile.cert P sel lim.native
    rw [ProtectedDraws.Profile.domain _ lim.native,
      show 2^(height P+2) = 2*2^(height P+1) by rw [Nat.pow_succ'],
      Coset.opposite _ cert,CausalFri.extension,Nat.pow_succ']
  rcases x with ⟨V,k,d,m,c⟩
  change FriEnvelope.LateFits P sel V.val ∧ FriEnvelope.EarlyFits P m.val
  constructor
  · have size : a.c.p.late.s.n = rows P := ProtectedSetup.count P sel
    rw [FriEnvelope.LateFits,← domain,Nat.pow_succ',GoldLateAccept.rows_eq lim.native,← size]
    exact V.property.1
  · rw [FriEnvelope.EarlyFits,ProtectedDraws.Profile.depth a,
      GoldEnvelope.gold_domain _ ((EarlyGeometry.fits _).mpr a.c.p.room)]
    exact m.property.1

def sample (pass : Pass P sel) : Observation sel F E :=
  let a := script lim ok
  let (V,k,d,m,c) := x
  let xs := MaskedView.samples (generator sel (GoldRequest.active P+2049))
    ((layout P).shift sel) (height P+1) pass.late.ids
  let v := ReserveView.observe a.late.s a.late.b a.late.u a.late.scale xs (fun _ _ => 0) k d
  let ws := pass.nativeWeights.getD ⟨List.replicate 25 0,List.length_replicate⟩
  let batch := {a.late with weights := ws.val, width := ws.property}
  let late := batch.release v V.val
  let early := {a.plan (a.recover late) with weights := pass.goldWeights.getD []}
  let ask := ProtectedDraws.ask a.base (GoldSample.bytes P 1) a.reserve pass.early.ids
  a.attach late (early.simulate (fun _ => ask) a.steps m c)

theorem sample_eq :
    sample lim ok x (drive p P sel u roots (inputs lim ok x)) =
      SimulationStep.observation p lim ok roots x := by
  have ⟨hl,he⟩ := degrees p lim ok roots x
  rw [input_eq p lim ok roots]
  rcases x with ⟨V,k,d,m,c⟩
  unfold sample
  dsimp only
  rw [late_eq p P sel u roots _ lim.native ok.nz hl,
    early_eq p P sel u roots _ lim.native ok.nz hl he,
    weights_eq p P sel u roots _ lim.native ok.nz hl]
  rfl

theorem ids_eq :
    (drive p P sel u roots (inputs lim ok x)).ids P sel =
      (ProtectedWeights.streams p P sel u).ids roots
        (SimulationStep.observation p lim ok roots x) := by
  have ⟨hl,he⟩ := degrees p lim ok roots x
  rw [input_eq p lim ok roots,Pass.ids,late_eq p P sel u roots _ lim.native ok.nz hl,
    early_eq p P sel u roots _ lim.native ok.nz hl he]
  rfl

theorem emit_eq (v : SaltedBatch.Schedule.View) :
    (drive p P sel u roots (inputs lim ok x)).emit p P sel roots v =
      ProtectedWeights.bytes p P sel u roots (SimulationStep.observation p lim ok roots x) v := by
  have ⟨hl,he⟩ := degrees p lim ok roots x
  rw [input_eq p lim ok roots,bytes_eq p P sel u roots _ lim.native ok.nz hl he]

#print axioms degrees
#print axioms sample_eq
#print axioms ids_eq
#print axioms emit_eq
end No.SimulationDrive
