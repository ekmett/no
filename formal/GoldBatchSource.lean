import GoldWriterRelease
import GoldPaddedStream
import BatchPolicyBound

/- The seed records the private inputs for one branch. Its nonce
   becomes public, and its auxiliary table supplies just the selected
   native coordinate. The observer cannot inspect the seed itself. -/
namespace No.GoldWriterBatch
open Encoding (Bytes)
open SingleRelease (Source Space nonces)
open OrdinaryPrivacy (RecordInput)
open GoldWriterSpace (Supply Keys Table)
open NativeFri (Suite)
open ProtectedCausal (base)
noncomputable section
set_option exponentiation.threshold 520

structure Seed where
  nonce : Bytes
  keys : Keys
  bits : List Goldilocks.F
  tail : List Goldilocks.F
  f : Table
  salt : SaltedBatch.Salts

abbrev Slot := Seed × SaltedOracle.Oracle

def layer (v : Slot) : BatchSuite.Overlay := (v.1.nonce,v.2)
def times {X : Type} (r : Nat) (xs : List X) :=
  BatchHybrid.product ((List.range r).map fun _ => xs)

variable {P : Record.Plan}

def seeds (supply : Supply P) (b : Bytes) : List Seed :=
  (LateMask.raw 3).attach.flatMap fun k =>
    (GoldWriterSpace.bits P).flatMap fun bits =>
      (GoldWriterSpace.tail P).flatMap fun tail =>
        supply.tables.flatMap fun f =>
          (base P).independent.map fun salt => ⟨b,k,bits,tail,f,salt⟩

def population (supply : Supply P) := nonces.flatMap (seeds supply)

def slots (s : Space P) (supply : Supply P) : List Slot :=
  DependentMixture.mix nonces fun b => (seeds supply b).flatMap fun seed =>
    (GoldWriterPool.tables s b).map fun t => (seed,t.2)

def issue (c : Source P) (h : Suite) (w : RecordInput P) (seed : Seed) :=
  GoldPaddedWriter.ideal h c w.r.words
    ⟨seed.keys.val,NativeMerkle.pin seed.nonce,seed.salt,seed.bits⟩ seed.f seed.tail

def release (c : Source P) (h : Suite) (xs : List Nat) (tape : Bytes) :=
  (GoldPaddedStream.replay (GoldPaddedStream.program h c xs) tape).map Prod.fst

def count (supply : Supply P) :=
  (LateMask.raw 3).attach.length * ((GoldWriterSpace.bits P).length *
    ((GoldWriterSpace.tail P).length * (supply.tables.length * (base P).independent.length)))

theorem seeds_length (supply : Supply P) (b : Bytes) : (seeds supply b).length = count supply := by
  simp only [seeds,count,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem count_pos (supply : Supply P) : 0 < count supply := by
  have live (n) : 0 < (LateMask.ideal Goldilocks.modulus n).length := by
    rw [LateMask.ideal,Sampling.total,List.length_finRange]
    exact Nat.pow_pos (by have := Goldilocks.modulus.prime.1; omega)
  rw [count,List.length_attach,LateMask.raw_size]
  exact Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.mul_pos (live _)
    (Nat.mul_pos (live _) (Nat.mul_pos supply.live (base P).live_salts)))

theorem population_pos (supply : Supply P) : 0 < (population supply).length := by
  apply SaltedBatch.Schedule.positive_flat
  · rw [nonces,ProverBytes.size]
    exact Nat.pow_pos (by decide)
  · intro b
    rw [seeds_length]
    exact count_pos _

theorem seeds_nonce {supply : Supply P} {b : Bytes} {seed : Seed}
    (hit : seed ∈ seeds supply b) : seed.nonce = b := by
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  rfl

#print axioms count_pos
#print axioms population_pos
#print axioms seeds_nonce
end
end No.GoldWriterBatch
