import SeriesCaller

/- The public links stay in order. Only the private input at each
   request is a function of the preceding public history. -/
namespace No.Series.Adaptive
set_option autoImplicit false
open BatchAdaptive (Strategy)
open BatchPolicy (History)
open Encoding (Bytes)
open GoldWriterBatch (byteTapes execute)
open LinkedBatch (Caller Link)
open NativeCalls (Program)
open NativeRaw (Support)
open NativeWorld (pool hashes)
open NativeFri (Suite)

variable {A B : Type}

abbrev Choice (B : Type) := History B → ByteArray

structure Writer (B : Type) extends Station where
  inputs : History B → List Nat
  assigned : History B → OrdinaryPrivacy.RecordInput P
  valid : ∀ h, Record.check P (inputs h) = true
  original : ∀ h, SingleRelease.Original (assigned h) (inputs h)

def Writer.Ready (support : Support) (h : Nat) (x : Writer B) :=
  x.space.support = support ∧ x.space.blocks = h ∧
  SingleRelease.Allocated x.src x.space [] 0 ∧
  x.space.tapes = GoldWriterSpace.population x.src.limits x.supply

noncomputable section

def runs (support : Support) (horizon : Nat) (pre : Program B)
    (k : Strategy B A) (rs : List (Writer B)) :=
  (pool support horizon).flatMap fun x =>
    (BatchHybrid.product (rs.map fun r => byteTapes r.P)).map fun ts =>
      execute pre k (hashes x) ((rs.zip ts).map fun p =>
        GoldWriterBatch.raw p.1.src p.1.inputs (hashes x) p.2)

def tapes (cs : List Link) :=
  BatchHybrid.product (cs.map fun c => byteTapes c.P)

def actions (cs : List Link) (choose : Choice B) (h : Suite) (ts : List Bytes) :=
  (cs.zip ts).map fun p => LinkedBatch.attempt p.1 choose h p.2

def publication (cs : List Link) (pre : Program B) (caller : Caller B A)
    (support : Support) (horizon : Nat) (choose : Choice B) :=
  (pool support horizon).flatMap fun x =>
    (tapes cs).map fun ts =>
      execute pre (strategy cs caller) (hashes x) (actions cs choose (hashes x) ts)

#print axioms Writer.Ready
#print axioms runs
#print axioms publication
end
end No.Series.Adaptive
