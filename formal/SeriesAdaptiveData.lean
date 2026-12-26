import SeriesPolicy
import SeriesRuns

namespace No.Series.Adaptive
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program)
open NativeWorld (hashes)
open BatchAdaptive (Strategy)
open BatchHybrid (product)
open GoldWriterBatch (seeds field execute)
noncomputable section
variable {A B : Type}

abbrev Position (B : Type) := Writer B × Bytes

def seeded (ps : List (Position B)) (h : Suite) :=
  product (ps.map fun p => (seeds p.1.supply p.2).map (field p.1.src p.1.assigned h))

def honest (pre : Program B) (k : Strategy B A) (rs : List (Writer B)) (z : BatchRelease.Index) :=
  (seeded (rs.zip z.2) (hashes z.1)).map (execute pre k (hashes z.1))

-- A public caller can read both before and after a private choice.
def error (n Q N prior : Nat) := BatchRelease.error n Q (2*N) prior + n*(3*2^256)

#print axioms honest
#print axioms error
end
end No.Series.Adaptive
