import ProtectedTape
import ProtectedPrivacy

/- Decode one branch from independent uniform field elements. Only the
   distribution proof enumerates the tapes. The sampler never chooses a
   witness, solves an interpolation problem for observed values, or runs
   a rejection test against a population. -/
namespace No.SimulationTape
open NativeProjection (Selection)
open PrimeField (Residue)
open Goldilocks (F)
open GoldCubic (E)
open ProtectedPrefix
open ProtectedSetup (Limits Chosen script)
open GoldView.Script (groups)
noncomputable section

variable {P : Record.Plan} {sel : Selection} (a : ScalarView.Script P sel F E)

-- The simulator samples a mixed vector directly in each field. Native
-- reserves are values at the spare roots, not coefficients of R.
structure Tape where
  native : MaskSampler.Coeff (Residue sel.field) a.late.s.n
  keys : List (Residue sel.field)
  reserve : List (Residue sel.field)
  early : List F

def decode (t : Tape a) : AdaptiveMerkle.Reference a :=
  let (free,mixed) := ProtectedTape.read a t.early
  (MaskSampler.sample a.late.cosets.domain t.native, ReserveView.triple t.keys,
    FrameView.reserve a.late.s a.late.s.reserve.length t.reserve,mixed,free)

-- Independent uniform blocks in physical read order. The native field
-- and thus its alphabet are determined before sampling this suffix.
-- Keep the exhaustive Goldilocks alphabet out of compiled initializers.
noncomputable def population : List (Tape a) :=
  (MaskSampler.coefficients sel.field a.late.s.n).flatMap fun v =>
    (LateMask.ideal sel.field 3).flatMap fun k =>
      (LateMask.ideal sel.field (3*a.late.s.reserve.length)).flatMap fun d =>
        (Sampling.draws (List.finRange Goldilocks.p) (ProtectedTape.count a)).map fun g =>
          ⟨v,k,d,g⟩

theorem exact :
    ((population a).map (decode a)).Perm
      (AdaptiveMerkle.samples a (ProtectedRandom.draws a)) := by
  simp only [population,AdaptiveMerkle.samples,ScalarView.Script.vectors,
    MaskSampler.vectors,ReserveView.seeds,ScalarView.Script.draws,FrameView.reserves,
    List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply groups
  intro v _
  apply groups
  intro k _
  apply groups
  intro d _
  let f := fun (x : a.Draws × a.Masks) =>
    (MaskSampler.sample a.late.cosets.domain v,ReserveView.triple k,
      FrameView.reserve a.late.s a.late.s.reserve.length d,x.2,x.1)
  have first := (ProtectedTape.uniform a).map f
  simp only [List.map_map,List.map_flatMap,Function.comp_def] at first
  exact first.trans (MaskedView.swap _ _ (fun c m => f (c,m)))

theorem tape_lengths {t} (hit : t ∈ population a) :
    t.native.val.length = 2*a.late.s.n ∧ t.keys.length = 3 ∧
    t.reserve.length = 3*a.late.s.reserve.length ∧ t.early.length = ProtectedTape.count a := by
  obtain ⟨v,_,rest⟩ := List.mem_flatMap.mp hit
  obtain ⟨k,keys,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨d,spare,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨g,early,rfl⟩ := List.mem_map.mp rest
  exact ⟨v.property,(MaskSampler.mem_draws sel.field _ _).mp keys,
    (MaskSampler.mem_draws sel.field _ _).mp spare,(MaskSampler.mem_draws Goldilocks.modulus _ _).mp early⟩

end
#print axioms exact
#print axioms tape_lengths
end No.SimulationTape
