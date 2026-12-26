import SimulationFields
import SimulationWords
import SimulationIndexed

/- The public simulation consumes a nonce, a label table, the bounded
   background, the salt table and one field tape. The supplied suite
   serves public lookups. No oracle support or population is an input. -/
namespace No.SimulationBytes
open Encoding (Bytes)
open NativeCalls (Program Entry)
open NativeFri (Suite)
open SingleRelease (Source Observation)
open SimulationIndexed (Action)
open SimulationStep (sites)
open SimulationWords (labels stream)
open SaltedBatch (Salts)

variable {P : Record.Plan} {A B : Type} {c : Source P}

-- A shortage triggers the same post-release observer on refusal.
-- No field values are read when selection has already failed.
def finish (a : Action c A) (salt : Salts) (fields : Bytes) : A :=
  match a with
  | .done result => result
  | .draw s fail send =>
    match SimulationFields.run c.limits s.2.property fields with
    | none => fail ()
    | some t => send salt t

def run (c : Source P) (hash : Suite) (budget : Nat) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A)
    (nonce : Bytes) (prior bg salt : ByteArray) (fields : Bytes) : Observation B A :=
  let a := SimulationIndexed.run c hash nonce budget before after (labels P prior) (stream bg)
  finish a (labels P salt) fields

def size (P : Record.Plan) (budget L : Nat) :=
  32 + (32*sites P + (32*budget + (32*sites P + SimulationFields.need P L)))

-- The contiguous layout gives an equivalent way to sample the blocks.
def replay (c : Source P) (hash : Suite) (budget : Nat) (before : Program B)
    (after : List Entry × B → RawPrivacy.Observer A) (tape : Bytes) : Observation B A :=
  let width := 32*sites P
  let b := tape.take 32
  let xs := tape.drop 32
  let ls := xs.take width
  let ys := xs.drop width
  let bg := ys.take (32*budget)
  let zs := ys.drop (32*budget)
  run c hash budget before after b ⟨ls.toArray⟩ ⟨bg.toArray⟩
    ⟨(zs.take width).toArray⟩ (zs.drop width)

theorem allowance {P : Record.Plan} (lim : ProtectedSetup.Limits P) (budget : Nat) :
    size P budget 256 ≤ 491813184 + 32*budget := by
  obtain ⟨a,b,c⟩ := SimulationStep.limits lim
  unfold size SimulationFields.need GoldWriterScan.words
  omega

#print axioms allowance
end No.SimulationBytes
