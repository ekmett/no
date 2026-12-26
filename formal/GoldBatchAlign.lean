import GoldBatchSource
import GoldWriterOrdinary

/- Project a policy writer to the exact inputs of the field-element
   writer on the common suite. This equality includes every refusal
   and keeps duplicate nonces in the population. -/
namespace No.GoldWriterBatch
open Encoding (Bytes)
open SingleRelease (Source Space nonces)
open GoldWriterSpace (Supply build)
open OrdinaryPrivacy (RecordInput prior)
open NativeWorld (Tape hashes)
open BatchSuite (oracleAt install)
open BatchPolicy (Writer)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {c : Source P} {s : Space P} {supply : Supply P} {r : Nat}

def writer (c : Source P) (x : Tape) (v : Slot) : Writer P :=
  let z := v.1
  let t := build c.limits z.keys z.bits z.tail z.f
  ⟨z.nonce,v.2,fun w => (prior (c.setup (x,z.nonce)) w t z.salt).ordinary,none⟩

theorem mapped (same : s.tapes = GoldWriterSpace.population c.limits supply)
    (x : Tape) (r : Nat) :
    (times r (slots s supply)).map (List.map (writer c x)) =
      BatchPolicy.rows r (BatchPolicy.actual c s x) := by
  unfold times BatchPolicy.rows
  rw [BatchHybrid.map_product]
  rw [slots,BatchAdaptive.map_mix]
  apply congrArg (fun ys => BatchHybrid.product ((List.range r).map fun _ => ys))
  apply congrArg (DependentMixture.mix nonces)
  funext b
  simp only [seeds,List.flatMap_assoc,List.flatMap_map,
    List.map_flatMap,List.map_map,Function.comp_def,BatchPolicy.actual,same,GoldWriterSpace.population]
  rfl

private theorem slot {v : Slot} (hit : v ∈ slots s supply) :
    v.1.nonce ∈ nonces ∧ v.1.bits ∈ GoldWriterSpace.bits P ∧ v.1.f ∈ supply.tables := by
  obtain ⟨b,mem,hit⟩ := BatchPolicy.origin hit
  obtain ⟨seed,shape,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,_,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,bits,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,_,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,table,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp shape
  exact ⟨mem,bits,table⟩

-- The first occurrence controls all slots with a repeated nonce.
-- Reinstalling that very table on the full suite changes no input.
theorem issue_eq (c : Source P) (x : Tape) {vs : List Slot}
    (hit : vs ∈ times r (slots s supply)) {v : Slot} (atV : v ∈ vs) (w : RecordInput P) :
    (writer c x v).emit w (oracleAt v.1.nonce (vs.map layer)) =
      issue c (install P (hashes x) (vs.map layer)) w v.1 := by
  obtain ⟨nonce,bits,table⟩ := slot ((BatchPolicy.picked hit).2 v atV)
  let os := vs.map layer
  let b := v.1.nonce
  let seed := v.1
  let d := c.setup (x,b)
  let o := oracleAt b os
  let full := install P (hashes x) os
  let z := build c.limits seed.keys seed.bits seed.tail seed.f
  let e := BatchSuite.setup d os
  let env : GoldWriterOrdinary.Input _ P :=
    ⟨e,w,o,seed.salt,seed.keys,seed.bits,seed.tail,seed.f⟩
  have good : env.Good := by
    unfold GoldWriterSpace.bits LateMask.ideal at bits
    refine ⟨LateMask.draw_length bits,?_⟩
    intro sel rel
    exact LateMask.draw_length (supply.present sel rel _ table)
  have eq := env.equality good
  have applied := SingleRelease.protected_eq d e (BatchSuite.agrees ..) w z seed.salt o
  have active : env.q.hash = full := by
    change ProtectedOverlay.install full (NativeMerkle.pin b).val _ _ o = _
    have size : b.length = 32 := LateMask.draw_length nonce
    rw [show (NativeMerkle.pin b).val = b by simp [NativeMerkle.pin,size]]
    exact BatchSuite.active P (hashes x) os b
      (List.mem_map.mpr ⟨layer v,List.mem_map_of_mem atV,rfl⟩)
  rw [active] at eq
  exact (eq.trans applied).symm

#print axioms mapped
#print axioms issue_eq
end
end No.GoldWriterBatch
