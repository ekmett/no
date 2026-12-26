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

private theorem slot {b : Bytes} {seed : Seed} (shape : seed ∈ seeds supply b) :
    seed.bits ∈ GoldWriterSpace.bits P ∧ seed.f ∈ supply.tables := by
  obtain ⟨_,_,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,bits,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,_,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,table,shape⟩ := List.mem_flatMap.mp shape
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp shape
  exact ⟨bits,table⟩

-- The other protected tables may come from different statements.
-- Fix the local table last, using this statement's exact geometry.
theorem issue_over (c : Source P) (x : Tape) {b : Bytes}
    (nonce : b ∈ nonces) {v : Slot} (shape : v.1 ∈ seeds supply b)
    {full : NativeFri.Suite} (law : NativeJoint.Xof full)
    (same : ProtectedSuite.Agrees (hashes x) full) (o : SaltedOracle.Oracle) (w : RecordInput P) :
    (writer c x v).emit w o =
      issue c (ProtectedOverlay.install full v.1.nonce (ProtectedPrefix.height P)
        (ProtectedPrefix.gold P) o) w v.1 := by
  obtain ⟨bits,table⟩ := slot shape
  let seed := v.1
  let d := c.setup (x,seed.nonce)
  let z := build c.limits seed.keys seed.bits seed.tail seed.f
  let e : OrdinaryPrivacy.Setup {c.start (x,seed.nonce) with hash := full} P :=
    ⟨⟨c.parsed,c.supported,c.zero,c.limits⟩,d.nonce,law⟩
  let env : GoldWriterOrdinary.Input _ P :=
    ⟨e,w,o,seed.salt,seed.keys,seed.bits,seed.tail,seed.f⟩
  have good : env.Good := by
    unfold GoldWriterSpace.bits LateMask.ideal at bits
    refine ⟨LateMask.draw_length bits,?_⟩
    intro sel rel
    exact LateMask.draw_length (supply.present sel rel _ table)
  have eq := env.equality good
  have applied := SingleRelease.protected_eq d e same w z seed.salt o
  have size : seed.nonce.length = 32 := by
    rw [show seed.nonce = b from seeds_nonce shape]
    exact LateMask.draw_length nonce
  change issue c (ProtectedOverlay.install full (NativeMerkle.pin seed.nonce).val
      (ProtectedPrefix.height P) (ProtectedPrefix.gold P) o) w v.1 = _ at eq
  rw [show (NativeMerkle.pin seed.nonce).val = seed.nonce by simp [NativeMerkle.pin,size]] at eq
  exact (eq.trans applied).symm

-- The first occurrence controls all slots with a repeated nonce.
-- Reinstalling that very table on the full suite changes no input.
theorem issue_eq (c : Source P) (x : Tape) {vs : List Slot}
    (hit : vs ∈ times r (slots s supply)) {v : Slot} (atV : v ∈ vs) (w : RecordInput P) :
    (writer c x v).emit w (oracleAt v.1.nonce (vs.map layer)) =
      issue c (install P (hashes x) (vs.map layer)) w v.1 := by
  obtain ⟨b,mem,row⟩ := BatchPolicy.origin ((BatchPolicy.picked hit).2 v atV)
  have shape : v.1 ∈ seeds supply b := by
    obtain ⟨seed,ok,row⟩ := List.mem_flatMap.mp row
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp row
    exact ok
  rw [issue_over (v:=v) c x mem shape (BatchSuite.xof P (hashes x) (vs.map layer)
    (NativeWorld.xof x)) (BatchSuite.agrees ..)]
  rw [BatchSuite.active P (hashes x) (vs.map layer) v.1.nonce
    (List.mem_map.mpr ⟨layer v,List.mem_map_of_mem atV,rfl⟩)]

#print axioms mapped
#print axioms issue_over
#print axioms issue_eq
end
end No.GoldWriterBatch
